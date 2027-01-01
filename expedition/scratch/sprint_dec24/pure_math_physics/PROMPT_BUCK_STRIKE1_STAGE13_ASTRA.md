# STRIKE 1 (GPT-6.3-ASTRA ULTRA): Crack the Open Stage 13 Blocker (Elimination / Negative Directions) in Buckmaster-Alpoge 3D Navier-Stokes Verification

## Mission & Ground-Truth T0 Inputs
You have DIRECT access to the complete raw ground-truth repositories of Levent Alpoge & Tristan Buckmaster's unforced 3D Navier-Stokes finite-time blow-up computer-assisted proof (31 Dec 2026):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-julia/` (`STATUS.md`, `status/stages.toml`, `README.md`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-ns/certificate/nsorbit/` (all 153 Python/CUDA files — especially `driver/`, `checks/`, `assembly/`, `adjoint/`, `bounds/`, `count/`, `defect/`, `arith/`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-audit/` (`ASSUMPTIONS.md`, `Audit/Common/`)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-ns/lean/` (`CoerciveChallenge.lean`, `ExtendedCoerciveChallenge.lean`, `CellLayerChallenge.lean`, `NOTICE`, `README.md`)

**Workspace output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike1_stage13_astra` (create it; write ALL deliverables inside it).

## Concrete Scientific Objective
In `buckmaster-julia/STATUS.md`, independent GPU-free CPU verification stands at 328/866 conditions (Stages 1-5 done, Stage 6 38/52, Stages 7-14 0/524), with **Stage 13 (elimination / negative directions)** explicitly flagged as the unsolved mathematical/numerical bottleneck:
> "method not settled — sample matrices failed bound establishment, cause unknown."

Execute a ruthless, zero-handwaving mathematical and algorithmic solve:
1. **Verbatim Stage 13 & Stages 7-14 T0 Anatomy:** Read `buckmaster-julia/STATUS.md`, `status/stages.toml`, and the EXACT Stage 13 Python/CUDA code inside `buckmaster-ns/certificate/nsorbit/` (cite exact `file:line`, exact matrix dimensions e.g. 65,536-row block structure, exact inequalities, exact finite-rank negative-direction count, exact tolerance/margin!).
2. **Exact Root-Cause Diagnosis of Interval Failure:** Prove WHY naive interval/ball elimination fails on sample Stage 13 matrices (e.g., interval wrapping / dependency growth in unpreconditioned Schur complement / Cholesky, near-null/unstable finite-rank coupling, precision amplification, row-scaling conditioning). Give an explicit minimal exact-rational counterexample matrix demonstrating failure of naive interval elimination vs success of our method!
3. **Construct & Prove a Rigorous GPU-Free CPU Certification Algorithm for Stage 13:**
   - Design the strongest provably sound CPU-only Stage 13 certification protocol (e.g., approximate floating-point factorization + Rump-Ogita-Oishi preconditioned Neumann/Weyl residual enclosure + deflated Sylvester inertia / shifted LDL^T / exact-rational or multi-precision ball refinement on the small finite-rank Schur complement, with exact flop/RAM/error-margin analysis).
   - Map out the concrete verification pipeline for Stages 6-14 so the entire GPU-free CPU verification gap is closed in principle.
4. **Standalone Lean 4.37.1 Formalisation (`lean -o` + `leanchecker --fresh` RC=0):**
   - Write `Stage13EliminationCert.lean` (`import Init` or `import Std` ONLY — zero Mathlib, zero `sorry`, zero custom axioms!) formalising the exact core mathematical theorem of our Stage 13 elimination / negative-direction deflation & certified inertia / Schur-complement coercivity bound!
   - Compile with `lean -o` and verify with `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` (under `/tmp/strike1_lean`, clean up `/tmp/strike1_lean` after) and record exact exit codes & timings!
5. **Dual Independent Exact Verifiers (R4 3-Mode Parity):**
   - Write `verify_stage13_cert.py` AND an independent 0-shared-code `verify_stage13_independent.py` using exact `int`/`fractions.Fraction` (zero bare `assert`s! Use explicit `if not ...: raise SystemExit(1)`).
   - Include: (a) synthetic Stage-13-like ill-conditioned indefinite block matrices mimicking the real `nsorbit` structure where naive interval elimination FAILS while our preconditioned/deflated certified method PASSES, (b) adversarial planted-sign-flip / rank-violation negative controls (must REJECT 100%), and (c) exact parameter consistency checks against the actual Stage 13 constants extracted from `nsorbit`!
   - Verify BOTH scripts produce byte-identical outputs across `-I -B`, `-I -O -B`, and `-I -B -W error`.
6. **Write Deliverables:**
   - `STAGE13_DEEP_SOLVE.md` (full verbatim T0 anatomy, root cause, algorithm, complexity, Stages 6-14 blueprint, honest Law-4 novelty/scope accounting — clearly stating we did NOT download the 1.4 TB HF binary data, so numerical tests run on T0-faithful synthetic stress matrices matching `nsorbit` structure!)
   - `Stage13EliminationCert.lean`
   - `verify_stage13_cert.py` & `verify_stage13_independent.py`
   - `SHA256SUMS.txt`
   - `STRIKE1_RECEIPT.md` (`<=30 lines`: exact claims, exact `nsorbit` file:line citations, Lean + `leanchecker --fresh` RC=0, dual verifier SHAs, verdict).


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
