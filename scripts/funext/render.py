"""Render three expressions from DumpFunext.lean for a kernel equality check."""

from pathlib import Path
import json
import sys


def render(data):
    src = ['''import HoTTLean.Syntax.Basic

/-!
Shared constructor expressions from the pinned frontend.
The original axiom name is retained for exact comparison.
-/
open SynthLean
namespace SimplicialHoTT.Funext.Extracted
''']
    nodes = data["nodes"]
    roots = ["univalenceType", "funextType", "funextValue"]
    marked = set()

    def mark(i):
        if i not in marked:
            marked.add(i)
            for x in nodes[i]:
                if isinstance(x, int):
                    assert 0 <= x < i
                    mark(x)

    for name in roots:
        mark(data[name])
    for i in sorted(marked):
        args = " ".join(f"d{a}" if isinstance(a, int) else a for a in nodes[i])
        src.append(f"def d{i} : Expr Lean.Name := {args}")
    for name in roots:
        src.append(f"def {name} : Expr Lean.Name := d{data[name]}")
    src.append("\nend SimplicialHoTT.Funext.Extracted\n")
    return "\n".join(src)


if __name__ == "__main__":
    print(render(json.loads(Path(sys.argv[1]).read_text())), end="")
