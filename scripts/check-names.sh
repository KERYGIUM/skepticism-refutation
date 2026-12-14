#!/usr/bin/env bash
# Check that every backquoted Lean-style name in the documentation (README.md, docs/*.md)
# is a declaration of the project: a theorem listed in docs/axiom-audit.txt, or a
# definition/structure/inductive in Skepticism/*.lean. File names, paths, commands and
# axiom names are ignored.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I - README.md docs/summary.md docs/translation-table.md docs/research.md docs/open-items.md docs/building-blocks.md <<'PY'
import re, sys, glob
aud = open("docs/axiom-audit.txt").read()
thms = set(re.findall(r"^'Skepticism\.(.+?)' ", aud, re.M))
defs = set()
for f in glob.glob("Skepticism/*.lean"):
    t = open(f).read()
    defs |= set(re.findall(r"^(?:noncomputable )?(?:def|abbrev|structure|inductive) ([^ \n]+)", t, re.M))
defs |= {"LP.Accepted", "LP.neg", "LP"}
ignore = {"sorry", "propext", "Classical.choice", "Quot.sound", "warningAsError", "lake build",
          "HumesLaw.Barrier.master", "repair_needs_bridge", "classification"}
modules = {f.split("/")[-1][:-5] for f in glob.glob("Skepticism/*.lean")}
fields = {"Sit", "Mind", "mind", "bel"}
bad = 0
for d in sys.argv[1:]:
    for n in re.findall(r"`([^`\n]+)`", open(d).read()):
        n = n.strip()
        if n in ignore or "/" in n or " " in n or n.endswith((".lean", ".md", ".txt", ".sh")):
            continue
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", n):
            continue
        if n.startswith("_"):  # suffix shorthand such as `_infallible`
            continue
        if len(n) == 1 or n in modules or n in fields:  # variables, module and field names
            continue
        if n in thms or n in defs:
            continue
        print(f"{d}: unknown name `{n}`"); bad += 1
print("names: OK" if not bad else f"names: {bad} unknown")
sys.exit(1 if bad else 0)
PY
