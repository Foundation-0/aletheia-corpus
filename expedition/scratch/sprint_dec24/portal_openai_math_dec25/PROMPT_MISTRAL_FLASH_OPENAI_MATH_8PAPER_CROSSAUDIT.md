# Independent Cross-Family Math Audit & 8-Paper Braiding Synthesis — OpenAI Math Dec 25, 2026

## Mission
You are an independent cross-family mathematical auditor (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Another independent team completed two exhaustive Recursive Why-Peel + 7-Pillar Convergence sweeps covering ALL 8 papers of the December 25, 2026 `openai/math` release:
- **Batch 1 (Papers 1-4):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_1_4/deliverable/WHY_PEEL_PAPERS_1_4.md` (71 KB)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_1_4/deliverable/verify_convergences_1_4.py` (40 KB, 6,308 checks)
- **Batch 2 (Papers 5-8):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/WHY_PEEL_PAPERS_5_8.md` (96 KB)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/verify_convergences_5_8.py` (32 KB, 27,634 checks)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/FINDINGS.md`
- **Raw T0 `.tex` sources (use targeted `rg`/line-slice reads <=300 lines, do NOT read multi-MB files whole):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/dec25_tex/`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/lean_387/`

## Required Cross-Family Audit & Braiding Tasks
1. **Audit the 4 Headline Findings Directly Against Raw T0 `.tex`:**
   - **Check A (Paper 2 $K_3$ Triangle Obstruction):** Verify directly against `Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026.tex` whether Batch 1's deduction ($\chi - \det M = -2$ on a guarded acyclic three-cut triangle vs `chi_minus_det = C(seams) - 2abc`) is 100% faithful to Paper 2's exact frame rules, or if any axiom/normalization modifies it.
   - **Check B (Paper 7 Prime-Graph Energy-Gap Seam & $W=t^2 \to t$ Falsifier):** Inspect `The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026.tex` around lines `2458-2514`, `4552-4639`, `5127-5215`, `5503-5589` to determine whether the flagged audit priority ("uniform erasure for adaptively selected edges") is a genuine proof seam or cleanly resolved inside Paper 7.
   - **Check C (Papers 1, 3, 5, 6, 8 Exact Line Spot-Checks):** Verify key cited TeX lines in Papers 1, 3, 5 (`5:14042-14062`), 6 (`389A1` Gram corner `593303/4000000` -> `#Sha = 1`), and 8 (`8:8754-8779`, `32/64` sign-lift $p=2$ Kato prime obstruction).
   - **Check D (Zero-Shared-Code Re-Verification of Concrete Transfers):** Independently verify in `deliverable/cross_audit_verify.py` (exact `int`/`fractions.Fraction`, ZERO bare `assert`s, ZERO imports from Batch 1/2):
     1. Banked SRAM gather transfer: $W(F_h) = k + \mathbf{1}_{d+t<h}$ for $t = \gcd(B,p) \mid h$ (`122/178` eligible tiles optimal, `56` miss by `1`, e.g. `(32,35,16) -> 4 vs 3`);
     2. FWHT sign-spectrum lift (`2N` spectra lift through unnormalized $H_N$) & squared-norm `2,105,353` ties-to-even vs ties-away `128`-output split;
     3. Cyclic qLDPC cochain dimensions (`P14=[0,28,0]`, `P17=[0,34,0]`, `P24=[0,48,0]`, `Q20=[2,44,2]`), `P17` single-circulant breakage `102/7,225`, and `g_24 = 144` consecutive-level tower match;
     4. Quotient-flow balance & residual-drop safety (`143` -> `13` unsafe vs `33` -> `0` unsafe).
2. **Cross-Paper Braiding (Papers 1-4 x Papers 5-8 x 7 Pillars):**
   - Test emergent braids combining bare operators across both batches (e.g., Paper 2 $K_3$ sign-cut obstruction x Paper 3 consecutive-level lift x Paper 7 modular-shift gather $W(F_h)$ x Paper 8 pre-germ idempotent $V_b = \ker(1-b)$).
   - Ruthlessly kill any braid that fails exact bare-operator transfer (zero vocabulary smuggling!). Include at least 2 concrete executable braid checks (and tampered/negative controls) in `cross_audit_verify.py`.
3. **Deliverables (Write into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/unified_8paper_synthesis/deliverable/`):**
   - `CROSS_FAMILY_AUDIT_AND_BRAIDING.md` (verdict per paper 1-8, exact TeX line verifications, surviving vs killed braids, top 3 PR-ready research studies ranked by impact)
   - `cross_audit_verify.py` (3-flag clean under `python3 -I -B`, `-I -O -B`, `-I -B -W error`, byte-identical JSON receipt, zero bare `assert`s)
   - `cross_audit_receipt.json`
   - `FINDINGS.md` (`<=35` lines executive summary covering all 8 papers, audit verdicts, verified transfers & braids)
   - `SHA256SUMS` (`sha256sum -c SHA256SUMS` `RC=0`).
Keep CPU `<= 4` workers and zero GPU (`CUDA_VISIBLE_DEVICES=""`).
