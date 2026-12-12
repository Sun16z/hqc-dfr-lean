# AGENTS.md

Guidelines for autonomous coding agents (including Google Jules) working on `hqc-dfr-lean`.

## Hard Boundaries (Do Not Modify Unless Explicitly Requested)
- **Never edit `paper/`**: The manuscript is under external review and frozen.
- **Never edit `HqcDfr/*.lean` or `HqcDfr.lean`**, unless the task explicitly asks for Lean changes. All 46 public declarations are pure-kernel verified with zero `sorry`, zero `native_decide`, and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).
- **Never commit `.DS_Store` or build artifacts** (`*.o`, `a.out`, `.lake/`).

## Fast Verification Commands (No Heavy Lean Rebuild Required)
- C differential verifier (fast, runs in seconds on Ubuntu with `gcc -O2 -lm`):
  ```bash
  gcc -O2 scripts/verify_walsh_q.c -lm -o /tmp/verify_walsh_q && /tmp/verify_walsh_q
  ```
- Partial outward-rounded MDS estimator (fast):
  ```bash
  gcc -O2 scripts/certify_mds_outward.c -lm -o /tmp/certify_mds_outward && /tmp/certify_mds_outward
  ```
- Full Lean 4 audit (only when `elan`/`lake` and Mathlib cache are available):
  ```bash
  ./scripts/audit.sh
  ```

## Style & PR Conventions
- Keep PRs small, focused, and easy to review.
- Do not fabricate benchmark numbers, citation DOIs, or theorem claims.
- Every new script or GitHub Actions workflow must be tested and pass cleanly before opening the PR.
