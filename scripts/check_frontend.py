#!/usr/bin/env python3
"""Check the exact frontend value, type and conversion on HoTTLean's Lean release.

Supply a checkout with its Mathlib dependencies built, or use --fetch to
prepare one in a temporary directory. We read only Git blobs for the pinned
HoTTLean source. Local modifications and upstream HoTTLean oleans are ignored.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests/frontend"
PIN = "31133dd5b25226ea897f8aa5e2e43b61392459eb"
INTERPRETER = "HoTTLean.Model.Unstructured.Interpretation"
UPSTREAM_OPTIONS = ("-Dpp.unicode.fun=true", "-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false", "-Dgrind.warning=false")


def git(path, *args):
    return subprocess.check_output(["git", *args], cwd=path)


def fetch(path):
    path.mkdir()
    git(path, "init", "-q")
    git(path, "fetch", "--depth=1", "https://github.com/sinhp/HoTTLean.git", PIN)
    git(path, "checkout", "-q", "--detach", PIN)


def dependency_paths(checkout, manifest):
    paths = []
    for package in manifest["packages"]:
        source = checkout / manifest["packagesDir"] / package["name"]
        lib = source / ".lake/build/lib/lean"
        if not lib.is_dir():
            if package["name"] in ("mathlib", "Qq"):
                raise SystemExit(f"Missing {lib}. Run lake exe cache get in the checkout.")
            continue
        rev = git(source, "rev-parse", "HEAD").decode().strip()
        if rev != package["rev"] or git(source, "diff", "--name-only", "HEAD", "--"):
            raise SystemExit(f"Dependency revision differs for {package['name']}")
        print(package["name"], rev, flush=True)
        paths.append(str(lib))
    return paths


def check(checkout, build, download, size):
    def original(path):
        return git(checkout, "show", f"{PIN}:{path}")

    print("HoTTLean", PIN, flush=True)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["ELAN_TOOLCHAIN"] = original("lean-toolchain").decode().strip()
    env.setdefault("LEAN_NUM_THREADS", "2")
    upstream = {}
    external = set()

    def visit(name):
        if name in upstream:
            return
        path = Path(*name.split(".")).with_suffix(".lean")
        content = original(path.as_posix())
        (build / path.parent).mkdir(parents=True, exist_ok=True)
        (build / path).write_bytes(content)
        for dep in re.findall(r"^import ([\w.]+)", content.decode(), re.M):
            if dep.startswith("HoTTLean."):
                visit(dep)
            elif dep.startswith("Mathlib."):
                external.add(dep)
        upstream[name] = path

    # declare_theory loads the prelude dynamically.
    visit("HoTTLean.Prelude")
    visit("test.hott0")
    if size:
        visit(INTERPRETER)
    if download:
        subprocess.run(["lake", "exe", "cache", "get", *sorted(external)],
                       cwd=checkout, env=env, check=True)
    deps = dependency_paths(checkout, json.loads(original("lake-manifest.json")))
    env["LEAN_PATH"] = os.pathsep.join([str(build), *deps])

    def lean(*args):
        subprocess.run(["lean", *args], cwd=build, env=env, check=True)

    def compile_file(path, *options):
        print(hashlib.sha256((build / path).read_bytes()).hexdigest(), path, flush=True)
        lean(*options, "-o", path.with_suffix(".olean"), path)

    lean("--version")
    for path in upstream.values():
        compile_file(path, *UPSTREAM_OPTIONS)

    def local(module, source=None):
        path = Path(*module.split(".")).with_suffix(".lean")
        if source is None:
            base = ROOT / "tests" if module.startswith("SimplicialHoTTTest.") else ROOT
            source = (base / path).read_text()
        (build / path.parent).mkdir(parents=True, exist_ok=True)
        (build / path).write_text(source)
        compile_file(path)

    local("SimplicialHoTT.Syntax.RawFrontend")
    lean(TESTS / "ExactFrontend.lean")
    print("Frontend terms, types and level agree by definitional equality.", flush=True)

    # The conversion uses only syntax. Reuse its empty signature without
    # importing the combined model or the frontend's typing derivations.
    syntax = ROOT / "SimplicialHoTT/Syntax"
    judgments = (syntax / "Judgments.lean").read_text()
    empty = next(line for line in judgments.splitlines() if line.startswith("def noAxioms "))
    local("SimplicialHoTT.Syntax.Judgments",
          "import HoTTLean.Syntax.InversionLemmas\nopen SynthLean\nnamespace SimplicialHoTT\n"
          f"universe w\n{empty}\nend SimplicialHoTT\n")
    predicate = (syntax / "PredicateSyntax.lean").read_text()
    local("SimplicialHoTT.Syntax.PredicateSyntax",
          predicate.replace("import HoTTLean.Model.Unstructured.Interpretation",
                            "import HoTTLean.Syntax.Inversion"))
    local("SimplicialHoTT.Syntax.LowerSyntax")
    local("SimplicialHoTT.Syntax.ReflSyntax")
    local("SimplicialHoTT.Syntax.NormalForm")
    source = (ROOT / "SimplicialHoTT/Syntax/FrontendAgreement.lean").read_text()
    print("Certificate source", hashlib.sha256(source.encode()).hexdigest(), flush=True)
    # These elaborator settings were introduced after the pinned Lean release.
    source = "".join(line for line in source.splitlines(keepends=True)
                     if not line.startswith("set_option backward.isDefEq."))
    local("SimplicialHoTT.Syntax.FrontendAgreement", source)
    local("SimplicialHoTTTest.StandardAxioms")
    lean(TESTS / "PinnedBridge.lean")

    # Function extensionality: the exact types of the example's happly and funext₀₀, and the derived
    # certificate in the signature with univalence as its only axiom, checked on the pinned release.
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(ROOT / "scripts/funext"))
    from extract import extract
    dump = subprocess.check_output(["lean", str(TESTS / "Dump.lean")],
                                   cwd=build, env=env, text=True)
    if extract(dump) != (ROOT / "SimplicialHoTT/Syntax/Funext/RawFunext.lean").read_text():
        raise SystemExit("Extracted expressions differ from RawFunext.lean")
    print("Reproduced the function extensionality expressions.", flush=True)
    for module in ("RawFunext", "Formation", "UnivalenceInput", "DerivedFunext"):
        local(f"SimplicialHoTT.Syntax.Funext.{module}")
    lean(TESTS / "ExactFunext.lean")
    lean(TESTS / "AuditCleanPinned.lean")
    print("Function extensionality types agree, and the certificate uses only the standard axioms.",
          flush=True)
    if size:
        lean(TESTS / "SizeAudit.lean")
        patch = TESTS / "size-only.patch"
        print("Applying", patch.name, hashlib.sha256(patch.read_bytes()).hexdigest(), flush=True)
        git(build, "apply", "--check", patch)
        git(build, "apply", patch)
        compile_file(upstream[INTERPRETER], *UPSTREAM_OPTIONS)
        lean(TESTS / "SizeAudit.lean")
        local("SimplicialHoTTTest.SameUniverse")
        lean(TESTS / "SameUniverseAxioms.lean")
        local("SimplicialHoTT.Syntax.Judgments")
    print("Pinned frontend checks passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("checkout", type=Path, nargs="?", help="HoTTLean checkout")
    source.add_argument("--fetch", action="store_true", help="fetch the pin and its Mathlib cache")
    parser.add_argument("--size", action="store_true", help="also test the interpreter size patch")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="simplicial-frontend-") as tmp:
        checkout = Path(tmp) / "source" if args.fetch else args.checkout.resolve()
        if args.fetch:
            fetch(checkout)
        build = Path(tmp) / "check"
        build.mkdir()
        check(checkout, build, args.fetch, args.size)


if __name__ == "__main__":
    main()
