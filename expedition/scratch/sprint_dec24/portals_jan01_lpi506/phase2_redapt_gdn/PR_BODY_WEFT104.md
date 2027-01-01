Adds a standalone exact-arithmetic and pure-`Init` Lean 4.37.1 study under `studies/loopres-gdn-invariants/` formalizing masked depth readers (`LoopRes` / `Block AttnRes`), Pass-1 Schur projection limits, delta-rule recurrent precision bounds (`GatedDeltaNet` / `FlashKDA`), and three static PTX compiler checks (`ftlc`).

Refs #104, Moissanite-Labs/kernels#103, Moissanite-Labs/kernels#128.

## Changes

- `studies/loopres-gdn-invariants/RedaptGdnInvariants.lean`: 31 standalone `import Init` Lean 4.37.1 theorems (zero Mathlib, zero `sorry`/`admit`/`native_decide`/`maxHeartbeats`) covering centered-score equivalence, `Eq. 13`/`Eq. 14`, Pass-1 zero-edge and curved loop cubes, `101x` Schur variance, BF16 non-commutativity, `Eq. T`/`Eq. E` bounds, 1-ULP stall, and all three `ftlc` PTX invariants (`K_max = 32767`).

- `studies/loopres-gdn-invariants/verify_redapt_gdn.py`: stdlib-only exact rational (`fractions.Fraction`) and integer oracle covering 7 suites with zero bare `assert` statements and zero floating-point rounding.

- `studies/loopres-gdn-invariants/README.md`: study specification, exact replay commands, test contracts, and evidence boundary.

- `studies/loopres-gdn-invariants/SHA256SUMS.txt`: SHA-256 manifest for the three study files.

## Verification

| Check | Command / Scope | Result |
|---|---|---|
| Python exact oracle (3 modes) | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_redapt_gdn.py` | PASS (`7/7` suites, `0` bare asserts, byte-identical stdout SHA `47fb4389573c`, payload SHA `a762760214d2`) |
| Standalone Lean 4.37.1 build | `lean -o /tmp/RedaptGdnInvariants.olean RedaptGdnInvariants.lean` | PASS (`RC=0`, `0` warnings, `31` theorems) |
| Fresh kernel verification | `leanchecker --fresh RedaptGdnInvariants` | PASS (`RC=0`, empty or standard axioms only) |
| Manifest & repo CI tests | `sha256sum -c SHA256SUMS.txt`, `scripts/check_index.py`, `unittest` suites | PASS (`3/3 OK`, `14/14` repo tests OK) |

## Limits

This pull request covers exact algebraic identities, finite counterexamples, and operational-semantics proofs. Live checkpoint Jacobians, paired teacher-forced serving traces, GPU quantization throughput runs, and locked-clock SASS benchmarks remain separate experimental follow-ups.

> Automated posting by agentic team with human oversight.
