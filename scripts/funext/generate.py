#!/usr/bin/env python3
"""Reproduce the function extensionality certificates, or regenerate them with --write.

Run from the package root under `lake env`, after building the package:

    lake env python3 scripts/funext/generate.py [--write]

1. `tests/funext/GetUA.lean` prints the model's univalence statement; it must equal `ua.tree`.
2. `formation.py` regenerates `SimplicialHoTT/Syntax/Funext/Formation.lean` with the deduction
   generator of `scripts/prove.py` (formation and typing of `happly`, conversions to normal forms).
3. `certificate.py` regenerates `UnivalenceInput.lean` and `DerivedFunext.lean` from the extracted
   derivation `dag.json` and `ua.tree`.

Without --write each output is compared with the checked-in file byte for byte. Lean checks every
deduction of the certificates independently of these scripts.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FUNEXT = ROOT / "SimplicialHoTT/Syntax/Funext"


def settle(path, value, write):
    if write:
        path.write_bytes(value)
        print("Wrote", path.relative_to(ROOT), flush=True)
    elif path.read_bytes() != value:
        raise SystemExit(f"{path.relative_to(ROOT)} differs. Run with --write to regenerate, then recheck in Lean.")
    else:
        print("Reproduced", path.relative_to(ROOT), flush=True)


def main():
    write = sys.argv[1:] == ["--write"]
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("Usage: python3 scripts/funext/generate.py [--write]")
    ua = subprocess.check_output(["lean", str(ROOT / "tests/funext/GetUA.lean")], cwd=ROOT)
    settle(HERE / "ua.tree", ua, write)
    sys.path.insert(0, str(HERE))
    from formation import formation
    raw = (FUNEXT / "RawFunext.lean").read_text()
    settle(FUNEXT / "Formation.lean", formation(ROOT, raw).encode(), write)
    with tempfile.TemporaryDirectory(prefix="funext-certificate-") as tmp:
        gen = Path(tmp)
        for f in ("certificate.py", "formation.py", "extract.py", "leanwrap.py", "dag.json",
                  "ua.tree"):
            shutil.copyfile(HERE / f, gen / f)
        shutil.copyfile(FUNEXT / "RawFunext.lean", gen / "RawFunext.lean")
        subprocess.run([sys.executable, "-B", "certificate.py", str(ROOT), "dag.json"], cwd=gen, check=True)
        for module in ("UnivalenceInput", "DerivedFunext"):
            settle(FUNEXT / f"{module}.lean", (gen / f"{module}.lean").read_bytes(), write)


if __name__ == "__main__":
    main()
