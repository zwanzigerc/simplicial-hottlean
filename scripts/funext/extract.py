"""Render the four constructor trees printed by Dump.lean, with docstrings."""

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


def wrap_doc(text, width=100):
    """A docstring `/-- text -/` in lines of at most `width` characters."""
    words, lines, cur = text.split(), [], "/--"
    for w in words:
        if len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = w
        else:
            cur += " " + w
    if len(cur) + 3 > width:
        lines.append(cur)
        cur = "-/"
    else:
        cur += " -/"
    return "\n".join(lines + [cur])


def document(src, roots, shared="piece"):
    """Put a docstring before each `def name : Expr Lean.Name :=` of `src`: the description in
    `roots` for a named expression, and for a shared subexpression the named expressions that use it."""
    body = dict(re.findall(r"^def (\w+) : Expr Lean.Name :=\n  (.+)$", src, re.M))
    refs = {n: set(re.findall(r"\b" + shared + r"\d+\b", b)) for n, b in body.items()}
    users = {}

    def visit(root, n):
        for m in sorted(refs.get(n, ())):
            if root not in users.setdefault(m, []):
                users[m].append(root)
                visit(root, m)

    for r in roots:
        visit(r, r)

    def doc(n):
        if n in roots:
            return roots[n]
        us = [f"`{r}`" for r in roots if r in users.get(n, [])]
        assert us, n
        names = us[0] if len(us) == 1 else ", ".join(us[:-1]) + " and " + us[-1]
        return f"A subexpression of {names}, shared to keep the trees small."

    return re.sub(r"^def (\w+) : Expr Lean.Name :=$",
                  lambda m: wrap_doc(doc(m.group(1))) + "\n" + m.group(0), src, flags=re.M)


RAW_FUNEXT = {
    "happlyType": "The elaborated type of HoTTLean's `HoTT0.happly` (`test/hott0.lean`): a path "
                  "between two functions gives a path between their values at each argument.",
    "happlyTerm": "The elaborated value of `HoTT0.happly`, defined by path induction.",
    "funextType": "The elaborated type of HoTTLean's axiom `HoTT0.funext₀₀`: `happly` is an "
                  "equivalence.",
    "funextTerm": "The elaborated value of `HoTT0.funext₀₀`, the reference to the axiom.",
}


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
    return document("\n".join(src), RAW_FUNEXT)


if __name__ == "__main__":
    sys.stdout.write(extract(sys.stdin.read()))
