#!/usr/bin/env python3
"""Check the output of `lake env lean scripts/AxiomsAudit.lean`.

usage: check_axioms.py LOG AUDIT_SOURCE
Every declaration named by a `#print axioms` line of AUDIT_SOURCE must be reported exactly once,
the log must contain no Lean errors, and each declaration may depend only on propext,
Classical.choice, and Quot.sound.
"""
import re
import sys

log = open(sys.argv[1], encoding="utf-8").read()
source = open(sys.argv[2], encoding="utf-8").read()
expected = re.findall(r"^#print axioms\s+(\S+)", source, re.MULTILINE)
allowed = {"propext", "Classical.choice", "Quot.sound"}

failed = not expected
if re.search(r":\d+:\d+: error:", log):
    print("FAIL: Lean reported an error in the axiom audit log")
    failed = True

found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
    name = m.group(1)
    if name in found:
        print(f"FAIL {name}: duplicate axiom report")
        failed = True
    found[name] = {a.strip() for a in m.group(2).split(",") if a.strip()}
for m in re.finditer(r"'([^']+)' does not depend on any axioms", log):
    name = m.group(1)
    if name in found:
        print(f"FAIL {name}: duplicate axiom report")
        failed = True
    found[name] = set()

for name in expected:
    if name not in found:
        print(f"FAIL {name}: no axiom report")
        failed = True
    elif not found[name] <= allowed:
        print(f"FAIL {name}: unexpected axioms {sorted(found[name] - allowed)}")
        failed = True
    else:
        print(f"ok   {name}: {sorted(found[name])}")

print(f"{len(expected)} declarations audited")
sys.exit(1 if failed else 0)
