#!/usr/bin/env python3
"""Check the simplicial model against HoTTLean PR #178 in a separate Lake project.

Nothing is downloaded. The pinned Git dependencies must already be in the packages directory at
the revisions of the manifest (see README.md).
"""
import argparse
import json
import os
import subprocess
import sys

from prepare import here, model_sources, prepare, root, target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="kernel replay of all audited modules")
    args = parser.parse_args()
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    env.setdefault("LEAN_NUM_THREADS", "3")

    def run(*cmd):
        subprocess.run(cmd, cwd=here, check=True, env=env)

    prepare()
    # Lake fetches a dependency that is missing or at another revision. Refuse instead.
    manifest = json.loads((here / "lake-manifest.json").read_text())
    for spec in manifest["packages"]:
        if spec["type"] != "git":
            continue
        repo = here / manifest["packagesDir"] / spec["name"]
        if not (repo / ".git").exists():
            raise SystemExit(f"Missing {repo.relative_to(here)} at {spec['rev']}; see README.md")
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
        if head != spec["rev"]:
            raise SystemExit(f"{spec['name']} must be at {spec['rev']}, found {head}")
        run("git", "-C", repo, "diff", "--quiet", "HEAD", "--")
        if spec["name"] in ("hottlean", "Poly"):
            print(spec["name"], head, flush=True)

    run("lake", "build", "Bridge", "HoTTLeanTest.hott0", "SimplicialHoTTTest.DefEq",
        "SimplicialHoTTTest.StandardAxioms")
    # Every HoTTLean module must come from the PR, not from the vendored copy.
    stray = sorted((here / ".lake/build/lib/lean").glob("HoTTLean*"))
    if stray:
        raise SystemExit(f"HoTTLean modules built in the bridge itself: {stray}")
    run("lake", "env", sys.executable, root / "scripts/prove.py")

    module_list = here / ".lake/audited-modules.txt"
    env["BRIDGE_MODULE_LIST"] = str(module_list)
    run("lake", "env", "lean", "tests/Audit.lean")
    audited = module_list.read_text().split()
    expected = {"Bridge"}
    for base, paths in [
        (here, (here / "Bridge").rglob("*.lean")),
        (root, model_sources()),
    ]:
        for source in paths:
            expected.add(".".join(source.relative_to(base).with_suffix("").parts))
    missing = expected.difference(audited)
    if missing:
        raise SystemExit(f"Missing from the bridge audit: {sorted(missing)}")
    # The results over towers of Kan levels, at the classifiers and at the closed tower. The tests
    # print nothing unless one fails.
    for test in ("tests/Tower.lean", "tests/FrontendSoundness.lean"):
        run("lake", "env", "lean", test)
    print("Tower and frontend tests passed.", flush=True)
    if args.replay:
        env["CHECK_MODULES"] = " ".join(audited)
        print(f"Replaying {len(audited)} modules.", flush=True)
        run("lake", "env", "lean", root / "tests/Replay.lean")

    # #178 moved the example. Keep the project's three independent tests unchanged
    # apart from the import, and keep its frontend record out of the proof.
    for name in ("ExactFrontend.lean", "ExactFunext.lean", "PinnedBridge.lean"):
        lines = (root / "tests/frontend" / name).read_text().splitlines(keepends=True)
        hits = [i for i, line in enumerate(lines) if line == "import test.hott0\n"]
        if len(hits) != 1:
            raise SystemExit(f"Unexpected frontend import in {name}")
        lines[hits[0]] = "import HoTTLeanTest.hott0\n"
        path = target / name
        path.write_text("".join(lines))
        run("lake", "env", "lean", path)
    print("PR #178 checks passed.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
