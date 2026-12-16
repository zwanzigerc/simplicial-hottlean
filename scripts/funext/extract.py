"""Render the four constructor trees printed by Dump.lean."""

import re
import sys


def parse(text):
    tokens = iter(re.findall(r"\(|\)|[^()\s]+", text.replace("Expr.", ".")))

    def read():
        result = []
        for token in tokens:
            if token == ")":
                return tuple(result)
            result.append(read() if token == "(" else token)
        return tuple(result)

    return read()


def extract(output):
    parts = re.split(r"\n(?=\S)", output.strip())
    if parts[4:] != ["1", "1", chr(96) + "HoTT0.funext₀₀"]:
        raise ValueError(f"Unexpected output from Dump.lean, got {len(parts)} fields")
    trees = list(map(parse, parts[:4]))
    if trees[3] != (".ax", parts[6], trees[2]):
        raise ValueError("Unexpected checked axiom value")
    src = ["""import HoTTLean.Syntax.Basic

/-!
# Frontend expansions for function extensionality

The four expressions are checked against HoTTLean's original frontend by
definitional equality in ExactFunext.lean. The checked axiom's value records
the axiom reference. Its type is the target of an independent construction.
-/

open SynthLean

namespace SimplicialHoTT.Funext
"""]
    defs = {}

    def emit(t, top=None):
        if isinstance(t, str):
            return t
        if t in defs:
            return defs[t]
        expr = " ".join(emit(arg) for arg in t)
        if top is None and len(expr) < 70:
            return f"({expr})"
        name = top or f"piece{len(defs)}"
        defs[t] = name
        src.append(f"def {name} : Expr Lean.Name :=\n  {expr}\n")
        return name

    names = ["happlyType", "happlyTerm", "funextType", "funextTerm"]
    for name, tree in zip(names, trees):
        emit(tree, name)
    src.append("end SimplicialHoTT.Funext\n")
    return "\n".join(src)


if __name__ == "__main__":
    sys.stdout.write(extract(sys.stdin.read()))
