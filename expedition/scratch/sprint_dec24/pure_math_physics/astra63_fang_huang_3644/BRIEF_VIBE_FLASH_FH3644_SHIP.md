# Brief: VIBE-FLASH-FH3644-SHIP — Ship Audited Fang–Huang `#3644` Study to `Foundation-0/math0` + `math0#54` + `1337isnot1337/solved-conjectures#3644`

## Mission
Package and ship the blinded-referee-verified (`PASS_WITH_FIXES`, 0 blocking issues) Fang–Huang Question 7.1 disproof & extensions study from:
- Source bundle: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra63_fang_huang_3644/`
- Blinded audit verdict (with required minor fixes `M1..M3` and optional nits `N1..N5`): `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/fh3644_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`

Target outputs:
1. **Pull Request to `Foundation-0/math0`** on branch `feat/fang-huang-3644-vt-graph-intersecting` (first inspect the existing directory layout in `Foundation-0/math0` — e.g. check where recent studies like PR `#514`, `#515`, `#516` were placed — and follow that exact repo convention cleanly, e.g., `studies/fang-huang-3644/` or `problems/fang-huang-3644/`!).
2. **Tracker comment on `Foundation-0/math0#54`** summarizing the verified PR (linking the live `Foundation-0/math0` PR URL).
3. **External comment on `1337isnot1337/solved-conjectures#3644`** (pre-approved by user) reporting the independent verification of the issue's prism-complement disproof (`N0` priority explicitly credited to the existing issue!) plus our verified extensions (square-of-cycle odd-order family $s \ge 32$ / least orders `14` even and `33` odd in the matching construction, `38`-regular connected vertex-transitive exponential gap `(149405/131072)^a`, exact spanning optima at `n = h`, four-extra-coordinate junta upper bound for regular targets, Fourier spectral obstruction, and `47,132`-decision bounded census), linking the live `Foundation-0/math0` PR URL!

## Mandatory Audit Fixes (`M1..M3` + `N1..N5`) & Packaging Rules
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!** Every public Markdown file (`README.md`, `REPORT.md`, `CLAIMS_SPEC.md`, `PRIOR_ART.md`), PR body, `math0#54` comment, and `solved-conjectures#3644` comment MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` with **0 failures, 0 warnings** (staged AND live via `gh`!).
2. **Stage ONLY in `$HOME/.cache/pr_stage/math0_fh3644`** (NEVER `/tmp`). Verify in a fresh clone `$HOME/.cache/pr_stage/math0_fh3644_verify`. Delete BOTH staging directories after full verification and BEFORE writing the receipt.
3. **Apply ALL `M1..M3` AND `N1..N5` from `BLINDED_AUDIT_VERDICT.md`:**
   - **M1 (Self-contained package & manifest):** Ship ONLY self-contained files (`README.md`, `REPORT.md`, `CLAIMS_SPEC.md`, `PRIOR_ART.md`, `verify_fh3644.py`, `independent_recheck.py`, `mutate_fh3644.py`, `explore_fh3644.py`, `run_r4.py`, `survey.json`, `witnesses.json`, `R4.json`, `SHA256SUMS.txt`). Do **NOT** ship `BRIEF_*.md`, `*.log`, `prior_art_sources/`, `R4_logs/`, or `scratch/`. Remove every broken relative link to `prior_art_sources/...` or `R4_logs/` (cite public arXiv/DOI/GitHub URLs cleanly instead!), and ensure every reproduction command references `SHA256SUMS.txt` (matching the exact shipped manifest!). Check whether `verify_fh3644.py` / `run_r4.py` reference `R4_logs/` or `ASTRA63_*` — refactor cleanly if needed so all scripts run 100% self-contained in a fresh clone with zero internal IDs and `R4.json` matches fresh execution!
   - **M2 (Clean priority record):** In `PRIOR_ART.md`, remove the unexplained internal claimant label copied from the issue body and the opaque planned-directory sentence; replace with plain, accurate wording crediting the public issue `1337isnot1337/solved-conjectures#3644` (opened 27 Dec 2026) with **`N0` priority** for the prism-complement disproof ($H_m = \overline{C_m \square K_2}$, $m \ge 7$, $I_{14} = 2,390,480 > 2^{21}$), while marking all extensions **`N1_provisional`** with an honest non-exhaustive prior-art disclaimer.
   - **M3 (Fix terminology conflation):** Replace `"the four-extra-edge obstruction"` with `"the four-extra-coordinate upper bound for regular targets and the spectral obstruction"`.
   - **N1..N5 (Polish):**
     - `N1`: Note that the complement of $C_s^2$ is connected for every $s \ge 9$ (not just $s \ge 32$).
     - `N2`: Either explain why prime orders rule out lexicographic block products or drop the unused primitivity remark.
     - `N3`: Note that $a \ge 3$ (starting at the triangle base) already gives a connected `38`-regular vertex-transitive target with gap $(149405/131072)^a$.
     - `N4`: Add explicit sentence noting exposed lows are singleton low components, hence pairwise non-adjacent, and every two are touched by distinct members.
     - `N5`: Clarify explicitly that a borrowed slot's original vertex has $\deg_M = 0$ in that completion.
4. **Strict Verification Gates (BOTH in Staging AND in Fresh Clone Post-Push):**
   - `sha256sum -c SHA256SUMS.txt` -> `RC=0`
   - `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_fh3644.py`, `independent_recheck.py`, and `mutate_fh3644.py`: `0` stderr, byte-identical stdout across all 3 runs, `100%` mutations killed!
   - `0` bare `assert`s across all `.py` files via Python `ast.walk`!
   - `0` floats in verification/certificate code (`int`/`Fraction` exact arithmetic only).
   - Full recursive leak scan across the entire shipped directory AND all PR/comment bodies: ZERO `/home/`, `shahid`, `ASTRA-`, `OPUS-`, `LPI-`, `SOP-`, `EXP-`, `K-0`, `CS-`, `AUDIT-`, `codex`, `claude`, `vibe`, `mistral`, `gemini`, `anthropic`, `openai`, em-dash `—`, en-dash `–`, `@`-mentions -> **0 hits**!
   - `verify_apros_gate.py --dupes --strict` -> **0 failures, 0 warnings** on ALL markdown files, staged & live PR body, staged & live `math0#54` comment, and staged & live `solved-conjectures#3644` comment!
   - End EVERY GitHub PR body and issue comment with the exact final line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
   - Clean commit message with zero CLI/vendor co-author trailer.
5. **Deliverable:**
   Write concise ship receipt to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra63_fang_huang_3644/FH3644_SHIP_RECEIPT.md`
   containing: live `Foundation-0/math0` PR URL & commit SHA, live `math0#54` comment URL, live `1337isnot1337/solved-conjectures#3644` comment URL, shipped file table + SHA-256s, confirmation that `M1..M3` + `N1..N5` were applied, staging + fresh-clone `3x R4` & mutation counts, leak scan `0`, staged + live `apros 0/0`, and confirmation both staging dirs were deleted.
