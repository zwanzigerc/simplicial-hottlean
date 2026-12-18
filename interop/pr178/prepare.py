"""Stage the simplicial model against HoTTLean's native PR #178 APIs."""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
root = here.parents[1]
target = here / ".lake/model"
upstream = here / ".lake/packages/hottlean"

# The PR provides the Hurewicz interface that the standalone model ports. The other upstream
# interfaces are vendored under the PR's module names, so their imports resolve to the PR here.
stubs = {
    "NaturalModel/Hurewicz.lean": "HoTTLean.Model.Unstructured.Hurewicz",
}
RENAME = re.compile(r"\bStructuredUniverse\b(?!\.lean)")
IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?(HoTTLean(?:\.\w+)*)\b", re.M)


def model_sources():
    yield root / "SimplicialHoTT.lean"
    yield from sorted((root / "SimplicialHoTT").rglob("*.lean"))


def adapt(original):
    if original.parent == root:
        return original.read_text()
    key = original.relative_to(root / "SimplicialHoTT").as_posix()
    if key in stubs:
        return f"import {stubs[key]}\n"
    # Reserve Model.StructuredUniverse for the PR's intrinsic construction.
    return RENAME.sub("SimplicialUniverse", original.read_text())


def check_sources():
    """The renaming must be injective and every stub must replace an existing port."""
    for key in stubs:
        if not (root / "SimplicialHoTT" / key).is_file():
            raise SystemExit(f"The stubbed port SimplicialHoTT/{key} does not exist")
    for path in [*model_sources(), *sorted((root / "vendor").rglob("*.lean"))]:
        if "SimplicialUniverse" in path.read_text():
            raise SystemExit(f"{path.relative_to(root)} already mentions SimplicialUniverse")


def check_imports(dest, text):
    """Every HoTTLean module imported by the staged model must come from the PR."""
    for module in IMPORT.findall(text):
        if not (upstream / Path(*module.split("."))).with_suffix(".lean").is_file():
            raise SystemExit(f"{dest.relative_to(target)} imports {module}, which #178 lacks")


def prepare():
    check_sources()
    staged = set()
    for original in model_sources():
        text = adapt(original)
        dest = target / original.relative_to(root)
        check_imports(dest, text)
        staged.add(dest)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() or dest.read_text() != text:
            dest.write_text(text)
    # Remove the staged copies of modules that the standalone model no longer has.
    for path in sorted((target / "SimplicialHoTT").rglob("*"), reverse=True):
        if path.is_file() and path not in staged:
            path.unlink()
            print("Removed stale", path.relative_to(here), flush=True)
        elif path.is_dir() and not any(path.iterdir()):
            path.rmdir()


if __name__ == "__main__":
    prepare()
