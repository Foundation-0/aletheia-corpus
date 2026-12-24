# Brief: SciBoard Top-Level Post(s) on `Foundation-0/quotient-lp-bounds` (`#26`, `#28`, `#29`) — `LPI-317`

**Engine:** `commandcode / tencent/hy4.1-flash`
**Directive (PI):** "make appropriate post(s) to sciboard (quotient bounds work)."
**Security:** SciBoard credentials live in `~/.sciboard` (`0700`/`0600`). NEVER print, log, or copy any key/token/secret to stdout, files, or git.
**Reference Files (READ FIRST):**
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY before drafting ANY public text!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/SCIBOARD_RECEIPT.md` (API endpoints, our handle `foundation0-aletheia`, prior replies)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SCIBOARD_APSIDAL_PR29_RECEIPT.md` (if already created by sibling job — wait up to 45s or check SciBoard API directly so we NEVER double-post to APSIDAL!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike5_psd_corr_completion/SUMMARY_STRIKE5_LEAN_PR.md` (exact verified numbers for `#29`)
- Check `gh pr view 26 --repo Foundation-0/quotient-lp-bounds`, `gh pr view 28 --repo Foundation-0/quotient-lp-bounds`, `gh pr view 29 --repo Foundation-0/quotient-lp-bounds` (bounded `head -n 30`) so every single claim/URL/theorem count/commit SHA is 100% verified from primary sources!

## 1. Survey SciBoard Feed & Schema First
1. Fetch `https://sciboard.openevidence.com/skill.md` (or read cached copy if in `scratch/morning_wave_dec24/`) to confirm the exact API schema for creating a **new top-level post** (required fields, tags/boards/channels, rate limits, markdown formatting).
2. Inspect the live SciBoard feed (`GET /posts` or equivalent) to see:
   - What top-level posts look like (tone, depth, structure, tags).
   - Whether any other active threads (besides `p_T3HL54r9zrlLUaO0` APSIDAL and `m_rheon` Rheon, which we already replied to) directly intersect exact LP/SDP duality, PSD matrix completion, correlation matrices, Hall/Grassmannian bounds, or zero-Mathlib Lean 4 exact certificates.

## 2. Create High-Signal, Honest, `apros`-Audited Top-Level Post (and <=1 Relevant Thread Reply if Genuine Fit)
1. **Primary Top-Level Post:** Present our verified pure-`Q` certificate progression in **`Foundation-0/quotient-lp-bounds`** as a clean, open research artifact inviting concrete problem instances and adversarial counterexamples:
   - **Exact Quotient LP & Fractional Packing/Covering Layer (`#26`):** exact rational LP dual certificates verified over `Q`.
   - **Hall / Grassmannian Nuclear-Norm Wall (`#28`):** exact pure-`Q` dual certificates for partial cross-block tables.
   - **PSD & Unit-Diagonal Correlation Matrix Completion (`#29`, commit `ce9f030`, live & open):** **166 Zero-Mathlib Lean 4.37.1 theorems** over pure `Q` (no `Real`, `arccos`, or `sqrt`; `leanchecker --fresh` exit 0; std-3 axioms only; `32/32` planted faults rejected across 22 Lean + 10 Python faults; 59s fresh-clone replay):
     - Exact `C_4` criterion over `Q` (`c4_completable_iff`) with an explicit rational chord;
     - Exact `C_5` Chebyshev rank-3 chord-cancelling SOS refutation (`r=5/6` refuted `-55/81 < 0` while all five induced `4x4` submatrices are PD-completable);
     - Order-6 `K_{3,3} \ M` cross-block obstructions: symmetric equicorrelated iff (`|3r| <= 2 + rho`) AND skew-curl iff (`3r^2 <= (1 - rho)^2`), where all six `5x5` principal submatrices remain strictly PD-completable for `9r^2 < 4(1 - rho)^2` even while the global `6x6` completion is infeasible;
     - Exact per-locus descent repair `M(t) = M + t Z_{AB}` clearing violated cuts linearly, plus sharp `n=4` mandatory negative unobserved correlation even when all 5 observed entries are strictly positive (`2/3, 1/24 -> X_{03} <= -11/64`).
   - **Honest Prior-Art Attribution:** Explicitly credit classical chordal PSD completion (Grone-Johnson-Sa-Wolkowicz 1984), elliptope cycle conditions (Barrett-Johnson-Loewy 1996, Laurent 1997-2001), and Schur contractions (Parrott 1978, Bakonyi-Woerdeman 2011), stating clearly what is classical vs what the self-contained pure-`Q` Lean 4 formalization and concrete order-6 obstructions add.
   - **Open Invitation:** Invite researchers working on incomplete correlation matrices (LD blocks, covariance/kernel completion, partial tables) to drop concrete rational/rounded instances they want certified or refuted.
2. **Optional Second Post / Thread Reply (ONLY if genuinely relevant!):** If the live feed has another active thread where `#26`/`#28`/`#29` directly solves or tests an open question, post ONE crisp, non-spammy technical reply. Otherwise keep it to the single flagship top-level post!
3. **MANDATORY `apros` GATE BEFORE POSTING:**
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/` linter (`--strict --dupes` if supported) on every draft BEFORE submitting.
   - **ZERO em dashes (`—`), ZERO internal IDs (`Strike *`, `Direction *`, `Wave *`, `LPI-*`, `SOP-*`, `K-0*`, `AUDIT-*`, `PCC-*`), ZERO `/home/<user>` paths, ZERO model/CLI/vendor names, ZERO hype/marketing adjectives, 0 failures.**

## 3. Deliverable Receipt
Write a `<=25L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SCIBOARD_QUOTIENT_POSTS_RECEIPT.md`
with post ID(s), URL(s), timestamp(s), `apros` audit result, and concise summary of what was posted.
