# Vector 4 · Wilkinson cliffs in binary64 stability signs

**Verdict.** The universal cliff hypothesis, that every near-singular stability operator loses its critical sign at a gap of order $u\kappa$, is **FALSIFIED/PARTIAL**. It fails outright on the AC power-flow benchmarks and holds, in a weaker and non-universal form, on signed swing Hessians and conjunction covariances. Every count below is a fraction of deterministic grid points concentrated near singularities, not a field failure rate. Full derivations: [FINDINGS.md](FINDINGS.md). Comparison plan fixed before inspection: [DESIGN.md](DESIGN.md).

## Novelty tags

| Item | Tag | Why |
|---|---|---|
| Exp 1 AC universal cliff | **FALSIFIED** · N0 | Fold geometry gives a quadratic load scale; known from continuation theory |
| Exp 1 Cholesky / symmetric-part traps | N0 | Known misuse, measured here |
| Exp 1 Newton acceptance above the fold | N0 | Residual tolerance does not certify a root; known |
| Exp 2 swing sign loss counts, assembly vs solve split | **N1** local | New measurements on these grids, exact stored-matrix inertia |
| Exp 2 abstaining Weyl/Frobenius certificate, 0 incorrect decisive verdicts | **N1** local | Classical bound (N0); its record on these families is new |
| Exp 2 "shift cannot recover sign" | N0 argument, **N1** measurement | One binary64 Cholesky rejection after a sufficient shift |
| Exp 3 storage boundaries $\kappa=2^{54}$ and $7.5791225147744018\cdot10^{-17}$ rad | **N1** local | Exact rational brackets |
| Exp 3 retained-factor repair | **N1** local | Max relative error $<6.854\cdot10^{-16}$, enclosure width $<1.069\cdot10^{-22}$ |
| Exp 3 velocity subtraction loses direction | N0 | Catastrophic cancellation |

No N2 claim. No Lean. Not peeled.

## Exp 1 · IEEE 14/30-bus AC power flow (FALSIFIED/PARTIAL)

- **0/22** requested states per system lost the critical sign (LU or eigenvalues), gaps $10^{-6}$ to $10^{-16}$ below the first local maximum (load factors 4.004502008320617 and 2.952491605289819).
- Across all 52 states per system, solvers erred on **5** (IEEE 14) and **6** (IEEE 30), only at sampled gaps $\le10^{-31}$, far below the requested range.
- Lower-triangle Cholesky and explicit symmetrization each disagreed with the critical mode on **11/22** requested states per system while agreeing with their own exact inertia: different operators, not rounding.
- $u\kappa_2(J_R)\ge1$ caught all errors with 7 and 12 false alarms; no threshold pinpointed onset.

## Exp 2 · Kuramoto swing Hessians (N1 local)

- False PD on **456** indefinite Hessians: trigonometric route `dsyevd` **160**, `dpotrf` **159**, `slogdet` **211**; exact-cast route **109 / 136 / 113**. Positive-weight controls **0/936** wrong per method.
- Abstaining certificate: trig 69 positive + 60 nonpositive, cast 76 + 74, rest unresolved and escalated to exact inertia. **0 incorrect decisive certificates** over 1,248 probes.
- A mathematically sufficient shift still left **1** binary64 Cholesky rejection (cast diamond, $+2^{-56}$). A shift changes the target; it cannot recover the original sign.

## Exp 3 · Orbital conjunction ellipsoids (N1 local)

- **5/240** randomly rotated anisotropic covariances lost PD on storage; Cholesky rejected 11, eigensolver 26, disagreeing on 29.
- `dgesv` returned **106/2,796** negative squared Mahalanobis distances (first at $\kappa=2.25\cdot10^{16}$).
- Strict >10% collision-probability errors: direct direction 447/2,614 (Cholesky), 427/2,653 (spectral), 500/2,657 (LU); subtracted velocities **1,236/2,705**, 1,220/2,715, 1,261/2,725. Aligned and isotropic controls: zero.
- Exact storage boundaries: $\kappa=2^{54}$ (45-degree block) and angle $7.5791225147744018\cdot10^{-17}$ rad (velocity subtraction).
- Retained-factor repair: max relative probability error **< 6.854e-16**, rational enclosures narrower than 1.069e-22.

## Reproducibility

Three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical for the self-test and all three experiments; payload SHA-256 `5fbc4f4b…`, `cb1dfefe…`, `20a7afb9…`. Certificate [`VECTOR4_WILKINSON_CERT.json`](VECTOR4_WILKINSON_CERT.json), SHA-256 `f5708c93ce3cd9970830388ab39355e710828b2f7aec96869ea83e0f5b414ec9`, is rebuilt byte for byte by stdlib-only `check_cert.py` from the recorded results (SHA-256 `302b5032…`), with 3/3 mutations rejected under all three modes from a fresh clone. Public: [Foundation-0/f0#95](https://github.com/Foundation-0/f0/pull/95) at `75c4725c421a282ec6c56ea13d22fc8361eb2455`, `studies/vector4-wilkinson-cliffs/`; tracker note on [#82](https://github.com/Foundation-0/f0/issues/82#issuecomment-7770421829). NumPy 2.5.5, SciPy 1.18.1, mpmath 1.3.0, CPython 3.12.16, CPU only. Byte identity is established for this software stack; another BLAS may differ.

## Not shipped

`study/`, `src/`, `results/` hold a later, unfinished atlas (IEEE 57, N-1 outages, exact-oracle verifier) with no certificate or write-up. They are not part of this report or the public pull request.
