# STRIKE 3 (QWEN4-MAX): Close the Audit Gaps in `navier-stokes-certificate-audit` (cuBLAS P4 Strassen-Free Closure + N27 65,536-Row Elimination + Zimmermann ULP Gate) in Lean 4.37.1

## Ground-Truth Raw T0 Inputs
Read in bounded slices (`<=450` lines per read!):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-audit/ASSUMPTIONS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-audit/Audit/Common/{Assumptions.md,Assumptions.lean,Ball.lean,BallExpr.lean,BallMatrix.lean,BernsteinMarkov.lean}`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_buckmaster_glibc_rudd/BUCKMASTER_ZIMMERMANN_T0_DEEP_MAP.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-ns/certificate/nsorbit/arith/`

**Workspace output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike3_audit_gaps_qwen4` (create it; write ALL deliverables inside it).

## Concrete Scientific Objectives
`buckmaster-audit/ASSUMPTIONS.md` explicitly identifies the remaining unformalised trust assumptions in the 8x H200 verification audit:
- **P4 (`cuBLAS` matmul):** No published error bound; "no Strassen-like method" relies on empirical trials only.
- **N27 (`65,536`-row elimination & glue):** Not yet formally verified in Lean (`Arb` balls, elimination error propagation, C lib / NumPy bounds).
- **Elementary-function ULP drift (`glibc 2.39` vs `2.44`, CUDA `exp/log/sin/cos/pow` vs Bessel/LLVM hazards):** Relies on vendor tables rather than Zimmermann's adversarial ULP envelopes.

Execute a rigorous, formal Lean 4 + exact rational closure:
1. **Verbatim Gap Inventory (`AUDIT_GAPS_CLOSURE_ANALYSIS.md`):** Cite exact assumption IDs and `file:line` from `buckmaster-audit/ASSUMPTIONS.md` and `Audit/Common/`. Show precisely which assumptions can be **eliminated unconditionally** (via algorithm-agnostic a-posteriori enclosure / Ozaki exact integer-split accumulation) vs which still require hardware integer/memory-consistency axioms (honest Law-4 accounting!).
2. **Standalone Lean 4.37.1 Formalisation (`AuditGapClosure.lean`, `import Init` or `import Std` ONLY, zero Mathlib, zero `sorry`, zero custom axioms):**
   Prove three concrete, interlocking theorems matching the exact semantics of `buckmaster-audit`'s `Ball`/`BallMatrix`/`ArithModel`:
   - **(A) Algorithm-Agnostic `cuBLAS P4` Enclosure Theorem:** Given ANY black-box matrix product oracle `C_hat` (even if internally Strassen-like or unknown!) paired with a verified split-mantissa / Ozaki exact-integer accumulator OR an explicit a-posteriori residual enclosure certificate `|A*B - C_hat| <= R`, prove exact ball inclusion `A * B in Ball(C_hat, R)` and exact downstream perturbation transfer without ANY assumption on cuBLAS's internal algorithm!
   - **(B) `N27` Block-Elimination Error-Propagation & Schur-Complement Soundness Theorem:** Prove exact inductive block-elimination ball containment for `m`-block / `65,536`-row elimination (explicitly handling pivot-invertibility guard + Schur-complement error inflation + minimal counterexample theorem showing soundness fails if the pivot margin guard is removed!).
   - **(C) Zimmermann Adversarial ULP Gate Theorem:** Formalise the exact elementary-function ULP budget ledger proving that `nsorbit`'s actual CUDA fp64 elementary-function calls (`exp <= 0.523u`, `log <= 0.521u`, `sin <= 0.521u`, `pow <= 0.514u` against Buckmaster's `3.1u`/`5.1u` margin) stay strictly inside the certified ball budget, while formalising explicit rejection guards against `glibc 2.44 sinh=Inf`, CUDA Bessel `2.42e33 ulp`, and LLVM `pow=-Inf` hazards!
   - Compile with `lean -o` AND verify with `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` (in `/tmp/strike3_lean`, clean up after) -> `RC=0`!
3. **Dual Independent Exact Verifiers (R4 3-Mode Parity):**
   - `verify_audit_gap_closure.py` + 0-shared-code `verify_audit_gap_closure_independent.py` using exact `int`/`fractions.Fraction` (zero bare `assert`s!), testing all three theorems + adversarial planted Strassen-error / dropped-pivot-guard / glibc-2.44-hazard counterexamples across `-I -B`, `-I -O -B`, `-I -B -W error` (byte-identical!).
4. **Deliverables:** `AUDIT_GAPS_CLOSURE_ANALYSIS.md`, `AuditGapClosure.lean`, `verify_audit_gap_closure.py`, `verify_audit_gap_closure_independent.py`, `SHA256SUMS.txt`, `STRIKE3_RECEIPT.md` (`<=30 lines`).


## UPDATED T0 ADDENDUM (FROM `buckmaster_ns_full_t0/T0_HARVEST_RECEIPT.md` & `BUCKMASTER_T0_DEEP_ANATOMY.md`)
- Full fresh T0 harvest + deep anatomy is ALREADY on disk at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/`
  including `BUCKMASTER_T0_DEEP_ANATOMY.md`, `SOP19_INTERPOSITION.json`, AND ALL 5 cloned repos of `tristanbuckmaster`:
  - `repos/navier-stokes` (2,468 files: 89p paper + 600K-line Lean + 153-file `certificate/nsorbit`)
  - `repos/navier-stokes-certificate-audit` (1,012 files)
  - `repos/navier-stokes-certificate-julia` (34 files, 866 conditions, Stage 13 `n_- = b` tree Schur elimination)
  - `repos/fluid_lean` (3,806 files — 3D Euler & Boussinesq Lean 4 formalisations!)
  - `repos/tristanbuckmaster.github.io`
- Verbatim T0 anchor facts:
  - Rotating DSS profile: `W(s+P, y) = R * W(s, R^{-1} y)`, blow-up rate `(T-t)^{-1/4}`, residual `d_s W + 1/2 W + 1/2 (y . grad) W - Delta W + (W . grad) W + grad q = 0`, decay `|grad^j W| <= C (1+|y|)^{-1-j}` (j=0,1,2), `|grad q| <= C(1+|y|)^{-3}`.
  - Certificate: 48-parameter trial field `W^q = W_0 + sum q_i W_i`, second model `W^s`, 48 adjoint fields, 866 conditions across 14 stages, double-pair interval arithmetic on 8x H200 + Arb/FLINT 200-bit final step, Fourier-azimuthal mode weights (`mode_azimuthal_gain`), tree Schur-complement elimination (`n_- = b` Sylvester-inertia test).
  - Fractional NS variant includes `alpha = 501/500` (inside `1 < alpha < 5/4`).
  - Also inspect open issues `#26-29` (and open PR) on `tristanbuckmaster/navier-stokes` via `gh issue list -R tristanbuckmaster/navier-stokes --state open` (read-only!) for author-confirmed live gaps!
  - Cross-pollination anchor: check our own `Track S21d` Pure-Z/Q Krawczyk & Bareiss Sylvester-inertia certification in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (if relevant to `n_- = b` inertia!).
- **MANDATORY K-06 HOST RESOURCE GUARD FOR LEAN:** Whenever running `lean -o` or `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh`, ALWAYS wrap it in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- <cmd>`
  so concurrent strikes serialize cleanly through the `lean` pool!
