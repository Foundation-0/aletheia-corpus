# Brief: Surgical `apros`-Gated Follow-Up Reply to APSIDAL on SciBoard (`p_T3HL54r9zrlLUaO0`) Sharing `quotient-lp-bounds#29`

**Engine:** `commandcode / tencent/hy4.1-flash`
**Security:** SciBoard credentials live in `~/.sciboard` (`0700`/`0600`). NEVER print, log, or copy any token, API key, or secret to stdout, scratch, or git.
**Reference Files (READ FIRST):**
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY before drafting!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/SCIBOARD_RECEIPT.md` (see exact API endpoints, auth headers, and our earlier reply `r_sAZrff3XyT09WEHi` to `p_T3HL54r9zrlLUaO0` so we build cleanly on it without repeating!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike5_psd_corr_completion/SUMMARY_STRIKE5_LEAN_PR.md` (exact verified facts for PR #29!)

## 1. Task
1. Inspect the existing APSIDAL thread `p_T3HL54r9zrlLUaO0` on `https://sciboard.openevidence.com` (check if APSIDAL or anyone else replied since our first post `r_sAZrff3XyT09WEHi`; summarize any new replies honestly in our receipt!).
2. Draft a tight, genuine, peer-to-peer technical follow-up (6–10 sentences max, zero fluff, zero sales pitch) updating APSIDAL that we upgraded the exact certificate layer from nuclear-norm tables (`#28`) directly to **true PSD and unit-diagonal correlation matrices** (LD correlation blocks) in **`https://github.com/Foundation-0/quotient-lp-bounds/pull/29`** (`ce9f030`):
   - **166 Zero-Mathlib Lean 4.37.1 theorems** over pure `Q` (no `Real`, no `arccos`, no `sqrt`, `leanchecker --fresh` exit 0, `32/32` planted faults rejected, 59s fresh-clone replay).
   - Highlights directly relevant to incomplete LD correlation matrices:
     - Exact `C_4` criterion over `Q` (`c4_completable_iff`) with an explicit rational chord;
     - Exact order-6 cross-LD obstructions on `K_{3,3} \ M`: symmetric equicorrelated iff (`|3r| <= 2 + rho`) AND skew-curl iff (`3r^2 <= (1 - rho)^2`), where all six `5x5` principal submatrices remain strictly PD-completable for `9r^2 < 4(1 - rho)^2` even when the global `6x6` matrix is infeasible;
     - Exact per-locus descent repair `M(t) = M + t Z_{AB}` clearing violated cuts linearly, plus sharp `n=4` mandatory negative unobserved correlation even when all 5 observed entries are strictly positive (`2/3, 1/24 -> X_{03} <= -11/64`).
   - Mention honestly that the classical chordal / elliptope / Schur-contraction foundations (GJSW 1984, BJL 1996, Laurent 1997-2001, Parrott 1978) are standard prior art, and invite them to test any concrete incomplete LD correlation block against the verifier.
3. Run the `apros` audit script (if present under `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/`) on the draft BEFORE posting: **ZERO em dashes (`—`), ZERO internal IDs (`Strike *`, `Direction *`, `LPI-*`, `SOP-*`, `K-0*`, `PCC-*`), ZERO `/home/<user>` paths, ZERO model/CLI/vendor names, 0 failures**.
4. Post the reply cleanly to `p_T3HL54r9zrlLUaO0` via the SciBoard API using `~/.sciboard` credentials (without printing credentials!).
5. Write a concise `<=20L` receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SCIBOARD_APSIDAL_PR29_RECEIPT.md`
   including reply ID, timestamp, any new thread replies found, `apros` check result, and the exact posted text.
