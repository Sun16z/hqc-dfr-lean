#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Static check: forbidding sorry, native_decide, axiom, admit in code ==="
if grep -rnE '^[[:space:]]*[^-/].*\b(sorry|native_decide|axiom|admit)\b' HqcDfr/ HqcDfr.lean; then
  echo "ERROR: Forbidden keyword found in Lean code!"
  exit 1
fi
echo "PASS: Zero sorry / native_decide / axiom / admit in Lean code."

echo "=== 2. Building Lean 4.37.0-rc1 project ==="
lake build

echo "=== 3. Running CheckAxioms pure-kernel audit with strict allowlist ==="
AXIOM_OUT="$(lake env lean HqcDfr/CheckAxioms.lean)"
printf '%s\n' "$AXIOM_OUT"

python3 - "$AXIOM_OUT" << 'PY'
import re, sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
checked = 0
for ln in lines:
    if "does not depend on any axioms" in ln:
        checked += 1
        continue
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
    if not m:
        print(f"ERROR: Unexpected CheckAxioms line: {ln}", file=sys.stderr)
        sys.exit(1)
    name = m.group(1)
    axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
    bad = axioms - allowed
    if bad:
        print(f"ERROR: Theorem {name} uses disallowed axioms: {sorted(bad)}", file=sys.stderr)
        sys.exit(1)
    checked += 1

if checked == 0:
    print("ERROR: No axiom declarations checked!", file=sys.stderr)
    sys.exit(1)
print(f"PASS: Strict axiom allowlist verified across {checked} declarations.")
PY

echo "=== ALL AUDITS PASSED ==="
