# Contributing to `hqc-dfr-lean`

Contributions that improve verification coverage, reproducibility, documentation, or CI tooling are welcome.

## Verification Requirements
1. **Lean 4 Pure-Kernel Audit**: Any change touching `HqcDfr/` must pass `./scripts/audit.sh` with zero `sorry`, zero `native_decide`, zero `admit`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`.
2. **Fast C Verifiers**: Run `make check-c` to verify `scripts/verify_walsh_q.c` (0 mismatches across 21,000 blocks) and `scripts/certify_mds_outward.c`.
3. **Scope**: Keep pull requests focused and reproducible, and avoid committing build artifacts (`build/`, `.lake/`, `*.o`, `.DS_Store`).
