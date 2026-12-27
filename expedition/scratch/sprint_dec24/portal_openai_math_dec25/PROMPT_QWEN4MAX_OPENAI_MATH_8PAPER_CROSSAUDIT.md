# Cross-Family Math Verification & 8-Paper Braiding Synthesis — OpenAI Math Dec 25, 2026 (`W1` + `W2`)

## Mission
You are an independent cross-family frontier mathematical auditor (`qwen4-max`). Another model family just completed two exhaustive SOP-27 Recursive Why-Peel + 7-Pillar Convergence sweeps covering ALL 8 papers of the December 25, 2026 `openai/math` release (Family 387):
- **Batch 1 (Papers 1–4):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_1_4/deliverable/WHY_PEEL_PAPERS_1_4.md` (71 KB)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_1_4/deliverable/verify_convergences_1_4.py` (40 KB, 6,308 checks)
- **Batch 2 (Papers 5–8):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/WHY_PEEL_PAPERS_5_8.md` (96 KB)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/verify_convergences_5_8.py` (32 KB, 27,634 checks)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/FINDINGS.md`
- **Raw T⁰ `.tex` sources (for direct line-by-line verification!):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/dec25_tex/`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/lean_387/`

## Required Cross-Family Audit & Braiding Tasks (Keep slices <= 500 lines when reading files!)
1. **Audit the 4 Headline Findings Against Raw T⁰ `.tex`:**
   - **Check A (Paper 2 $K_3$ Triangle Obstruction):** Verify directly against `Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026.tex` whether `W1`'s deduction ($\chi - \det M = -2$ on a guarded acyclic three-cut triangle, vs `chi_minus_det = C(seams) - 2abc`) is 100% faithful to Paper 2's exact frame rules — or if any subtle axiom/normalization in Paper 2 modifies it!
   - **Check B (Paper 7 Prime-Graph Energy-Gap Seam & $W=t^2 \to t$ Falsifier):** Verify directly against `The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026.tex` (lines `2458–2514`, `4552–4639`, `5127–5215`, `5503–5589`) whether `W2`'s flagged audit priority ("uniform erasure for adaptively selected edges") is a genuine proof seam or cleanly resolved inside Paper 7!
   - **Check C (Paper 1 Positive Interpolation + Paper 3 Consecutive-Level Stabilization + Paper 8 $p=2$ Sign Lift):** Spot-check exact cited TeX lines in Papers 1, 3, 5, 6, 8 for any misquoted quantifier, edge case, or hidden dependency.
   - **Check D (Executable Convergence Transfers):** Independently verify the highest-value concrete transfers claimed by `W1` & `W2`:
     1. `Moissanite-Labs/kernels#63`: $W(F_h) = k + \mathbf{1}_{d+t<h}$ for $t = \gcd(B,p) \mid h$ (hits balanced minimum on `122/178` tiles, misses by `1` on `56` e.g. $(32,35,16) \to 4$ vs $3$);
     2. `Foundation-0/silic0n` & `FWHT`: $2N$ sign-spectrum lift & squared-norm `2,105,353` ties-to-even vs ties-away split;
     3. `Foundation-0/math0`: `P14/P17/P24/Q20` qLDPC cochain dimensions `[0,28,0]`, `[0,34,0]`, `[0,48,0]`, `[2,44,2]` + `P17` single-circulant breakage `102/7,225` + EIM-1 `g_24 = 144` consecutive-level tower match;
     4. `[REDACTED_SECRET:private_org_ref]` / `OptiFab`: quotient-flow balance & residual drop (`143` -> `13` unsafe vs `33` -> `0` unsafe).
2. **SOP-22b Cross-Paper Braiding (Papers 1–4 × Papers 5–8 × Our 7 Pillars):**
   - Look for **emergent braids** combining operators across `W1` and `W2` that neither batch saw alone (for example: braiding Paper 2's $K_3$ triangle obstruction + Paper 3's consecutive-level $p^m \to p^{m+1}$ certificate + Paper 7's modular-shift gap $W(F_h)$ + Paper 8's pre-germ idempotent $V_b = \ker(1-b)$ into a concrete new theorem or algorithm for `math0`, `definition`, `silic0n`, or `kernels`!).
   - Kill any braid that fails the 4-Step Bare-Form Transfer Test (zero vocabulary smuggling!).
   - Write an independent short zero-shared-code Python check (`deliverable/cross_audit_verify.py`, zero bare `assert`s, R4 3-flag clean!) testing the audited claims + any surviving braid.
3. **Deliverables (Write into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/unified_8paper_synthesis/deliverable/`):**
   - `CROSS_FAMILY_AUDIT_AND_BRAIDING.md` (complete cross-family audit verdict per paper 1–8, exact TeX line checks, surviving braids, and top 3 PR-ready research studies ranked by impact!)
   - `cross_audit_verify.py` (R4 3-flag clean, zero bare `assert`s)
   - `FINDINGS.md` (`<= 35` lines executive summary covering all 8 papers + cross-family audit verdicts + top verified transfers & braids)
   - `SHA256SUMS` (`sha256sum -c SHA256SUMS` `RC=0`).
Keep CPU `<= 4` workers and zero GPU (`CUDA_VISIBLE_DEVICES=""`).
