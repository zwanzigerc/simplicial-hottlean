"""Wrap the long lines of generated Lean source at 100 characters.

A line longer than the limit is split at spaces. Each break is placed at the space of least bracket
depth that keeps the line within the limit (the last such space among equals), so that whole
subterms stay together; continuation lines are indented four spaces more than the line they
continue, and `:=` stays at the end of the text before it. Lines with comments or string literals,
and block comments and docstrings, are left alone (the generators keep those short). The long lines
of the generated files are term-mode Lean (statements and proof terms of deductions), where a term
may continue on any more deeply indented line. Lines with a tactic block, `have`, `fun` or another
construct that fixes a column are left alone too (none of the generated long lines has one).
"""

import re

WIDTH = 100
# Constructs that fix a column; lines containing one are left alone.
COLUMN = re.compile(r"\b(by|have|fun|let|show|match|do|calc)\b|=>|;|\|")


def _units(text):
    """The space-separated words of `text` with the bracket depth before each; `:=` joins the word
    before it."""
    units, depth = [], 0
    for w in text.split(" "):
        if w == ":=" and units:
            units[-1] = (units[-1][0] + " :=", units[-1][1])
        else:
            units.append((w, depth))
        depth += sum(w.count(c) for c in "([{") - sum(w.count(c) for c in ")]}")
    return units


def wrap_line(line, width=WIDTH):
    if (len(line) <= width or "--" in line or '"' in line or "/-" in line or "-/" in line
            or COLUMN.search(line)):
        return [line]
    indent = len(line) - len(line.lstrip(" "))
    units = _units(line.strip())
    lines, prefix, i = [], " " * indent, 0
    while i < len(units):
        # the longest run of units from i that fits, then the best break inside it
        length, j = len(prefix) + len(units[i][0]), i + 1
        fits = [i + 1]
        while j < len(units) and length + 1 + len(units[j][0]) <= width:
            length += 1 + len(units[j][0])
            j += 1
            fits.append(j)
        if j == len(units):
            end = j
        else:
            end = min(fits, key=lambda k: (units[k][1] if k < len(units) else 0, -k))
        lines.append(prefix + " ".join(u for u, _ in units[i:end]))
        prefix, i = " " * (indent + 4), end
    return lines


def wrap(text, width=WIDTH):
    """Wrap every long line of `text` outside block comments and docstrings."""
    out, depth = [], 0
    for line in text.split("\n"):
        if depth or line.lstrip().startswith("/-"):
            out.append(line)
            depth += line.count("/-") - line.count("-/")
            continue
        out.extend(wrap_line(line, width))
    return "\n".join(out)
