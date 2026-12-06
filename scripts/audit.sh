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

echo "=== 3. Running CheckAxioms pure-kernel audit with strict allowlist & completeness check ==="
AXIOM_OUT="$(lake env lean HqcDfr/CheckAxioms.lean)"
printf '%s\n' "$AXIOM_OUT"

python3 - "$AXIOM_OUT" << 'PY'
import glob, re, sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}

# Collect all public `theorem <name>` declarations across HqcDfr/*.lean (excluding CheckAxioms.lean)
expected = set()
for path in sorted(glob.glob("HqcDfr/*.lean")):
    if path.endswith("CheckAxioms.lean"):
        continue
    with open(path, "r", encoding="utf-8") as f:
        for ln in f:
            m = re.match(r"^theorem\s+([A-Za-z0-9_']+)", ln)
            if m:
                expected.add(f"HqcDfr.{m.group(1)}")

if not expected:
    print("ERROR: Failed to discover public theorems in HqcDfr/*.lean!", file=sys.stderr)
    sys.exit(1)

lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
checked_names = []
for ln in lines:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
    if m_none:
        checked_names.append(m_none.group(1))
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
    checked_names.append(name)

if len(checked_names) != len(set(checked_names)):
    print("ERROR: Duplicate theorem detected in CheckAxioms output!", file=sys.stderr)
    sys.exit(1)

checked_set = set(checked_names)
missing = sorted(expected - checked_set)
extra = sorted(checked_set - expected)
if missing or extra:
    if missing:
        print(f"ERROR: Missing theorems from CheckAxioms audit ({len(missing)}): {missing}", file=sys.stderr)
    if extra:
        print(f"ERROR: Unexpected theorems in CheckAxioms audit ({len(extra)}): {extra}", file=sys.stderr)
    sys.exit(1)

print(f"PASS: Strict axiom allowlist & completeness verified across all {len(checked_set)} unique declarations.")
PY

echo "=== ALL AUDITS PASSED ===
"
