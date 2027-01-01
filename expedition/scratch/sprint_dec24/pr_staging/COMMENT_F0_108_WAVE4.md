Wave-4 update for January 1, 2027. All new Lean 4.37.1 modules passed `lean -DwarningAsError=true` and `leanchecker --fresh` with zero `sorry`, zero `native_decide`, zero `maxHeartbeats` overrides, and standard axioms only.

## New `Foundation-0/math0` PRs (+427 theorems, 2,068 total)

- `#654` (`66e15bb`): `U3PdeGeneralization.lean`, 54 prelude-only theorems (MHD parity, De Gregorio no-go, and Tupu spline coordinate).

- `#655` (`5c164bf`): `ChebyshevRnsParityG2.lean`, 60 pure-`Init` theorems (single-byte prime-power RNS optimality at 362.83 bits, mod-2 Cartan and swizzle dichotomy, and infinite-order G2 rational rotation).

- `#656` (`e8aa198`): `ArnoldCasimirDss.lean` (99 theorems) and `TupuChartSchwarzian.lean` (32 prelude-only theorems), covering dissipation-induced stability, Schwarzian chart obstructions, and the polar Puiseux secant blowup.

- `#657` (`e549657`): `TenTraditionEquantKishnawiSona.lean`, 105 pure-`Init` theorems (equant jet obstruction, al-Kishnawi swizzle criterion, Cayley SO(3), and Sona smoothing separation).

- `#658` (`05f6ef0`): `MockingbirdCert.lean`, 31 pure-`Init` theorems (FP8 two-slice quantization bounds and deterministic int64 tree-monoid certificates).

- `#659` (`4930f74`): `MarkovHadamardLoo.lean`, 46 prelude-only theorems (Markov-Legendre ball bounds, 4-stage Walsh-Hadamard involution, and exact Cholesky leave-one-out identities).

Combined pure-`Init` and prelude theorem count across the January 1 `math0` and `diffusion` PRs: 2,068 (up from 1,641 at wave 3).

## Follow-ups and audit verdicts

- `Moissanite-Labs/kernels#128`: posted an erratum correcting the earlier intermediate cost-model figures (`issuecomment-8281624987`). Subsequent independent audit marks the CPU exact baselines PASS (132 cases, zero discrepancies), while keeping both the laptop GPU sweep (201 cells, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`) and the cost selector on HOLD pending exactness-flag and table fixes.

- `Foundation-0/bayt-al-hikma#43`, `Moissanite-Labs/weft-loom#104`, and `Moissanite-Labs/kernels#103`: independent CPU audits return HOLD on the `bayt-al-hikma` fixture (template-family reuse in unseen worlds) and `DO_NOT_PROMOTE` on both downstream evaluations (distinct fixtures, invariant 5-seed Holm above 0.05, unreadable RAPL).

- Ferromagnetic palindromic positivity (`Pal_n`): Python exact oracle passed 3-mode parity across 26,860 polynomials at orders 3 through 6 with zero negative coefficients (6,445 graphs with components of size at least 4). Grade stays N0/N1 only; N2 is not granted and Lean theorem count is 0.

- All 9 parallel research boards were shut down cleanly ahead of the scheduled cutoff and exported to disk for post-cutoff harvesting.
