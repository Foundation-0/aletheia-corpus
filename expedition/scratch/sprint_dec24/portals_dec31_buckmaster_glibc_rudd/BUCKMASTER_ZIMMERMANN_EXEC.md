# BUCKMASTER × ZIMMERMANN — T0 EXECUTIVE SUMMARY

**SOP-9/10/18/19/27 | Read-only (SOP-23) | 31 Dec 2026**

## What exists
- **Buckmaster/Alpöge**: unforced NSE finite-time blow-up. Paper + Lean (2,271 files) + Python/CUDA certificate program (153 files) + independent numerical audit (807 Lean files) + Julia re-verification (328/866 = 38%).
- **Certified run**: 8× H200, PASS 30 Dec 2026. Program SHA `975a6c1b...`, data SHA `3f7a335b...`. Data: 1.4 TB on HF (7 tar parts, NOT downloaded).
- **Zimmermann et al. Aug 2026**: adversarial ULP measurements across 13 math libraries × 4 precisions (fp32/64/80/128).

## Buckmaster's floating-point assumptions (the audit gap)
- **CUDA math functions**: NVIDIA self-reported table (exp/log ≤3.1u, sin/cos/pow ≤5.1u) — **measured, not guaranteed**. Mitigated for certified run only: 23.13T values re-tested value-by-value against Lean-proved references (`theoremE`/`theoremSC`).
- **cuBLAS matmul (P4)**: NO published error bound. "No Strassen-like method" rests on **trials only** — weakest link in entire audit. If false, 3 stages + all downstream collapse.
- **glibc 2.39** (certified run): function errors from manual (measured, not guaranteed). **Version drift risk**: Zimmermann tested 2.44, which introduced a `sinh`=Inf bug via CORE-MATH integration.
- **SVML functions** (NumPy AVX512): no document, no source bound, only 2 trials.
- **Lean strategy**: nothing is an axiom. `ArithModel` variable + `Prog` (set of doc-allowed results) + `exists_*` lemmas. `cholesky`/`solve_triangular` modelled as completely unconstrained.
- **Not yet in Lean**: integer exactness, atomics, streams, Triton, C lib errors, NumPy errors, Arb balls, cuBLAS structure, glue (N27: 65,536-row elimination limit not program-guaranteed).

## Zimmermann's worst-case ULP anomalies
- **fp64 Bessel `j0/j1/y0/y1`**: up to **2.42e33 ulp** (CUDA). Only Intel IML (~0.5 ulp) and LLVM reasonable.
- **glibc 2.44 `sinh` = Inf**: CORE-MATH integration bug.
- **LLVM `pow` = −∞ instead of +∞** for specific inputs.
- **fp80 `expm1l` differs Intel-vs-AMD** for same binary (`fx2m1` instruction).
- **fp32 Bessel**: CUDA up to 4.96e10 ulp; AMD up to 1.69e7.
- **fp128 Bessel**: glibc up to 3.47e33 ulp; IML up to 4.79e27.
- **Good news**: glibc fp64 has 10 correctly-rounded functions; LLVM fp64 all-CR except atan/atan2/pow; fp32 many functions at 0.500 (CR) via CORE-MATH.
- **CUDA fp64 common functions all within Buckmaster's allowed bounds** (exp=0.523, log=0.521, sin=0.521, pow=0.514 vs allowed 3.1u/5.1u).

## Julia re-verification blockers (STATUS.md)
- Stages 1–5 complete (290 conditions). Stage 6: 38/52. Stages 7–14: **0 proved**.
- **Stage 13 (elimination/negative directions): method not settled** — sample matrices failed bound establishment, cause unknown. This is the mathematical heart (coercivity constant 3/50).
- 33 of 328 proved conditions don't count until carry-over comparison repeated for final program version.

## Cross-pollination seams (NO_FORCED_LINK enforced)
- **(a) CUDA/libm gap ↔ Zimmermann ULP**: Zimmermann's adversarial data can replace NVIDIA/glibc marketing tables with independently-measured bounds. Version drift (2.39→2.44) is a live risk.
- **(b) Unforced DSS ↔ forced NS-388**: NO mathematical link. Different PDE, different symmetry, different certificate. Only the *verification methodology template* (Appendix B pattern) transfers. Buckmaster's "forcing fields" are certificate artifacts, not physical forcing.
- **(c) ULP drift ↔ SM_89 bit-exact inference**: shared IEEE 754 substrate + shared hardware-dispatch non-determinism (runtime dispatchers, `rsqrt`/`fx2m1` Intel/AMD differences). Buckmaster's bit-for-bit array comparison is a transferable verification pattern.

## TOP-3 Post-Reset Codex Ultra Strikes
1. **Close cuBLAS P4**: Lean-proved probe-based algorithmic classifier (planted 2⁶⁰ entries detect Strassen mixing). Upgrades weakest assumption from "trials only" to machine-checked.
2. **Zimmermann→Lean ULP bridge**: encode Table 3 fp64 bounds as exact rationals in `Audit/Common/ZimmermannBounds.lean`; prove ulp→relative-error conversion; parameterize over library version. Replaces NVIDIA self-reported bounds with adversarially-measured ones.
3. **Diagnose stage-13 elimination gap**: formalize Schur complement error propagation; identify condition-number threshold separating FP-resolvable from mathematically-failing matrices; produce falsifiable prediction for the failing sample matrices.

Full report: `BUCKMASTER_ZIMMERMANN_T0_DEEP_MAP.md` (54 KB, all file:line/URL citations).
