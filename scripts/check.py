#!/usr/bin/env python3
"""Build SimplicialHoTT and its tests, reproduce the generated certificates, and audit axioms.

The audit covers every Lean source in SimplicialHoTT, the test library SimplicialHoTTTest and
vendor, including the root modules, against the allowlist of
tests/SimplicialHoTTTest/StandardAxioms.lean. It fails if a root import drops a module.
Run scripts/check_frontend.py separately to test the pinned upstream release.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MATHLIB_IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?(Mathlib(?:\.\w+)*)\b", re.M)


def local_sources():
    for base, name in ((ROOT, "SimplicialHoTT"), (ROOT / "tests", "SimplicialHoTTTest")):
        yield base, base / f"{name}.lean"
        for path in sorted((base / name).rglob("*.lean")):
            yield base, path
    vendor = ROOT / "vendor"
    for path in sorted(vendor.rglob("*.lean")):
        yield vendor, path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="first fetch the Mathlib cache for the project's imports")
    parser.add_argument("--replay", action="store_true",
                        help="also replay each local module through the kernel with its imports")
    args = parser.parse_args()
    sources = list(local_sources())
    modules = [".".join(path.relative_to(base).with_suffix("").parts) for base, path in sources]
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    env["CHECK_MODULES"] = " ".join(modules)

    def lake(*command):
        subprocess.run(["lake", *command], cwd=ROOT, env=env, check=True)

    if args.cache:
        imports = {mod for _, path in sources for mod in MATHLIB_IMPORT.findall(path.read_text())}
        if imports:
            print(f"Getting the cache for {len(imports)} Mathlib imports.", flush=True)
            lake("exe", "cache", "get", *sorted(imports))
    print("Building SimplicialHoTT and SimplicialHoTTTest.", flush=True)
    lake("build", "SimplicialHoTT", "SimplicialHoTTTest")
    print("Reproducing the conversion certificate.", flush=True)
    lake("env", sys.executable, "scripts/prove.py")
    print("Reproducing the function extensionality certificates.", flush=True)
    lake("env", sys.executable, "scripts/funext/generate.py")
    print(f"Auditing axioms in {len(modules)} modules.", flush=True)
    lake("env", "lean", "tests/Audit.lean")
    if args.replay:
        print(f"Replaying {len(modules)} modules.", flush=True)
        lake("env", "lean", "tests/Replay.lean")
    print("Checks passed.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
    except FileNotFoundError as error:
        sys.exit(str(error))
