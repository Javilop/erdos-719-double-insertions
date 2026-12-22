#!/usr/bin/env python3
"""Check all seven compiled conclusions, their axioms and targeted negative controls."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess as sp

decls = [
    ("glue", "R.card = M.card + 1", "R.card = M.card + 2"),
    ("lastFace", "H.card = 3", "H.card = 4"),
    ("oneMore", "H.card = 3", "H.card = 4"),
    ("BookData.atMostTwo", ".card ≤ 2", ".card ≤ 1"),
    ("BookData.livePage", "∃ e ∈ Z", "∀ e ∈ Z"),
    ("BookData.largeBook", "∃ e ∈ Z", "∀ e ∈ Z"),
    ("BookData.menuExists", "L aux ∧", "L (¬ aux) ∧"),
]
preamble = """import Books
namespace TwoInsertions
open Finset
variable {α : Type*} [DecidableEq α]
"""
tail = "\nend TwoInsertions\n"
rows = []
for name, old, new in decls:
    is_book = name.startswith("BookData.")
    file = "Books.lean" if is_book else "Glue.lean"
    text = Path(file).read_text().split("theorem " + name.split(".")[-1] + " ", 1)[1]
    sig = text.split(" := by", 1)[0].strip()
    if sig.count(old) != 1:
        raise SystemExit(f"ambiguous signature: {name}")
    args = re.findall(r"\((\w+) : ", sig)
    if is_book:
        sig = "{U V H T S Z : Row α} " + sig
    line = "example " + sig + " := by\n  exact " + name + " " + " ".join(args)
    rows.append((name, line, line.replace(old, new)))

def check(text):
    with TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(preamble + text + tail)
        return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                      text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)

result = check("\n".join(f"#print axioms {n}\n{line}" for n, line, _ in rows))
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
axioms = re.findall(r"'TwoInsertions\.([\w.]+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if sorted(a for a, _ in axioms) != sorted(name for name, _, _ in rows):
    raise SystemExit("incomplete axiom reports")
if any(set(s.split(", ")) - {"propext", "Classical.choice", "Quot.sound"} for _, s in axioms):
    raise SystemExit("unexpected axioms")
for name, _, line in rows:
    bad = check(line)
    msg = bad.stdout.lower()
    if bad.returncode != 1 or "type mismatch" not in msg or "unknown" in msg:
        print(bad.stdout)
        raise SystemExit(f"unexpected response to negative control: {name}")
    print(f"Rejected altered conclusion of {name}.")
