# Ship Verified Study to `Foundation-0/math0` (`studies/equiangular-3pt-sdp-separation-d30/`) + Canon Sync

You are shipping an independently cross-family audited (`PASS | P0:0 | P1:0 | P2:5`) pure-mathematics study proving:
1. Exact all-degree 3-point Bachoc-Vallentin / Terwilliger SDP optimum `(a^2 - 1)d / (a^2 - d)` for all real `a >= 5` and integer `a <= d <= a^2 - 2` (`48d/(49-d)` for `a = 7`, `14 <= d <= 40`), with integer floor strictly exceeding proved discrete bounds in 16 dimensions.
2. Infinite parity separation for every odd integer `a >= 5` at `d = a^2 - 2^{v_2(a^2 - 1)}`.
3. New fixed-angle upper bound `N_{1/7}(30) <= 74` (improving Barg-Yu Table 3 / relative-bound floor `75` and sibling PR `Foundation-0/math0#524` by 1) via a vertex-subset cubic-diagonal Seidel PSD + parity obstruction excluding all 32 candidate spectra.
4. Honest comparison note on `d = 32` (`90 -> 89` certified, `88` open, feasible 3-point moments at `90`).

## Source Artifacts (DO NOT modify source directory files except writing final receipt `SHIP_ASTRA80_RECEIPT.md`)
- Source dir: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra80_c5_equiangular_3pt_sdp/`
  - `ASTRA80_C5_EQUIANGULAR_3PT_SDP_REPORT.md` (`7dd9eb2e5834`)
  - `verify_c5_3pt_sdp.py` (`b799920c2b2b`)
  - `mutate_c5_3pt_sdp.py` (`3892ae674692`)
  - `run_r4.py` (`60dbe83eee3a`)
  - `AUDIT_ASTRA80_VERDICT.md` (`ba5ffe7d760a` — read this first for all 5 P2 polish items!)

## Mandatory Skills & Gates
1. **READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before drafting ANY public prose (`README.md`, `REPORT.md`, PR body, `#54` comment).
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` on EVERY staged AND live public file/PR body/comment (`README.md`, PR body, `#54` comment must pass `0/0` errors/warnings; `REPORT.md` must have `0` hard failures and `0` forbidden patterns).
   - End the PR body and `#54` comment with exactly one line: `Posted via an automated research workflow on behalf of ahrazzle.`
   - ZERO internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `EXP-*`, `KG-*`, `AUDIT-*`, `T1..T4` internal tags, `CS-*`, `#45xx`).
   - ZERO model/vendor/CLI/tier names (`astra`, `opus`, `claude`, `codex`, `gemini`, `mistral`, `vibe`, `qwen`, `gpt-6`, `openai`).
   - ZERO host paths (`[REDACTED_SECRET:unix_home_path]`, `scratch/`), ZERO em/en dashes (`—`, `–` -> ASCII `-` or `--` or clean punctuation), ZERO `@`-mentions.

## Step-by-Step Execution Plan

### Step 1: Clone & Stage Clean Study Tree
- Stage in `$HOME/.cache/pr_stage/math0_equiangular_3pt_d30/` (`rm -rf` first if exists).
- `git clone --depth=1 https://github.com/Foundation-0/math0.git "$STAGE"` (check `git log -n 3` for author convention: `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By` trailers).
- Create branch: `git checkout -b study/equiangular-3pt-sdp-separation-d30`.
- Create target folder: `studies/equiangular-3pt-sdp-separation-d30/`.
- Copy `verify_c5_3pt_sdp.py`, `mutate_c5_3pt_sdp.py`, `run_r4.py`, and `ASTRA80_C5_EQUIANGULAR_3PT_SDP_REPORT.md` -> `REPORT.md`.

### Step 2: Apply ALL 5 Audit P2 Polish Fixes + Complete Sanitization (ZERO math logic changes!)
1. **In `verify_c5_3pt_sdp.py` (comments ONLY — zero logic change):**
   - Replace `OPUS ceiling,` -> `sibling study ceiling,` and `finite OPUS comparison.` -> `finite sibling study comparison.` (verify `rg -in "opus|astra|claude|codex|gemini|mistral|vibe|qwen|gpt-6|openai|sop-|lpi-|exp-"` returns 0 hits!).
2. **In `run_r4.py`:**
   - Update `REPORT = "REPORT.md"` (matching the renamed `REPORT.md`).
3. **In `REPORT.md` (apply ALL P2 fixes from `AUDIT_ASTRA80_VERDICT.md` while keeping EVERY mathematical theorem, formula, and table 100% verbatim!):**
   - **P2-1:** Fix the De Laat-Machado-de Oliveira Filho-Vallentin citation section from `§6` to `§§5.1.2 and 5.2` (arXiv `1812.06045v2` numbering, noting publisher numbering was not inspected).
   - **P2-2:** Add to `N0` and scope notes:
     - De Laat-Machado-de Muinck Keizer (`https://arxiv.org/abs/2211.16471`, §6, reporting bounds for `N_{1/7}(d)` and `las3` improving the LP bound at `a=7, d=13` from 17 to 16).
     - `arXiv:1812.06045v2` §5.2 numerical report that `\Delta_6 = \Delta_3` for `d <= 3a^2 - 16` (`d <= 131` at `a=7`), qualifying the 4-point remark cleanly.
     - Barg-Yu (`https://arxiv.org/abs/1311.3219`) Table 3 (`1/7, d=30: 75`) as the public baseline improved from `75` to `74`.
   - **P2-3:** Make `REPORT.md` 100% self-contained: replace every reference to `"OPUS-65"`, `"comparison manuscript"`, `"the brief"`, `"SOP-22b"`, `"SOP-27"`, and `../opus65_equiangular_2dist/MANUSCRIPT.md` with clean public references to sibling PR `Foundation-0/math0#524` (commit `a32c8bca46ae`) and Barg-Yu Table 3 (`75 -> 74`). Replace the `SOP-27 peel` heading / `T1..T4` table with a clean public `"Boundary and falsification checks"` section (preserving the exact mathematical content!). Remove all em/en dashes (`—`, `–`) and internal labels.
   - **P2-4:** In the Reproduction section, honestly break down the `83/83` mutation suite into `72` structural-guard mutants and `11` pin/constant sanity mutants (so mutation strength is never overstated).
   - **P2-5:** Note honestly in Reproduction that `seidel.label` checks an algebraic identity and `run_r4.py` pins the main 27-row summary table.
4. **Write a crisp, clean, `apros 0/0` `README.md`** in `studies/equiangular-3pt-sdp-separation-d30/README.md` summarizing:
   - The main theorems (`48d/(49-d)` all-degree 3-point SDP optimum for `a >= 5, a <= d <= a^2 - 2`; 16 separated dimensions in `14 <= d <= 40`; infinite odd-`a` parity separation; new provisional bound `N_{1/7}(30) <= 74` improving Barg-Yu Table 3 / `math0#524` from `75` to `74`; `d=32` certified at `89` with `88` open).
   - Honest `N0 / N1 / N2_provisional` novelty accounting and strict fixed-angle scope (`N_{1/7}(d)`, no unrestricted `N(d)` or optimality claim at `74`).
   - Exact reproduction commands (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, `verify_c5_3pt_sdp.py`, `mutate_c5_3pt_sdp.py`, `run_r4.py --check`, `sha256sum -c SHA256SUMS.txt`).
5. **Regenerate & Verify R4 Receipt + SHA256SUMS:**
   - Inside `studies/equiangular-3pt-sdp-separation-d30/`, run:
     `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write`
     `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check`
   - Ensure `SHA256SUMS.txt` covers ALL shipped files (including `README.md` if appropriate, or verify `run_r4.py --check` and `sha256sum -c SHA256SUMS.txt` both pass with `0` errors and `0` `__pycache__`!).
   - Run leak scan across the entire study directory:
     `rg -in "astra|opus|claude|codex|gemini|mistral|vibe|qwen|gpt-6|openai|lpi-|sop-|exp-|kg-|audit-|[REDACTED_SECRET:unix_home_path]|scratch/|—|–" studies/equiangular-3pt-sdp-separation-d30/` -> MUST return `0` hits!
   - Run `apros` gate on `README.md` (`0/0`) and `REPORT.md` (`0` failures).

### Step 3: Commit, Push, Open PR & Update `#54`
- Commit with clean author `shahid arifuddin <shahid@askaconsult.com>` and zero trailers.
- Push branch `study/equiangular-3pt-sdp-separation-d30` to `origin` (`Foundation-0/math0`).
- Draft PR body in `/tmp/pr_astra80_body.md`, pass `verify_apros_gate.py --dupes --strict` (`0/0`) and zero-leak scan, and open PR with `gh pr create --repo Foundation-0/math0`.
- Read back the LIVE PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0`) + leak scan.
- Fresh-clone verify in `$HOME/.cache/pr_stage/math0_equiangular_3pt_d30_verify/`: checkout PR branch, verify commit SHA matches, `sha256sum -c SHA256SUMS.txt`, `python3 -I -B run_r4.py --check`, `0` `__pycache__`.
- Wait briefly and check PR CI status (`gh pr checks`).
- Post concise `apros 0/0` breakthrough update comment on `Foundation-0/math0#54` linking the new PR (and sibling `#524`), then verify live comment with `verify_apros_gate.py --dupes --strict` (`0/0`).

### Step 4: Consolidated Canon Sync (BOTH `ASTRA-80` and `ASTRA-81`)
Update the canon files in `$HOME/Projects/expedition/` cleanly (append/update rows, preserve valid formatting and `<= 25` open WIP cap):
1. `cartography/UPSTREAM_PR_QUEUE.md`: log BOTH live PRs (`Moissanite-Labs/weft-loom#98` @ `db7cc114b20b` + `evaccorp/spinorflow#1#issuecomment-8245616430`, AND the new `Foundation-0/math0` PR + `#54` comment).
2. `cartography/PI_IDEAS_LEDGER.md`: update `LPI-438` (`weft-loom#98` + `evaccorp/spinorflow#1#issuecomment-8245616430` LIVE) and add/update the `ASTRA-80` equiangular `N_{1/7}(30) <= 74` + all-degree 3-pt SDP breakthrough row with PR URL, SHA, and `claude-opus-5-6` blinded `PASS | P0:0 | P1:0 | P2:5` verdict (`ba5ffe7d760a`).
3. `verification/AUDIT_LOG.md`: append concise audit entries for `ASTRA-80` (`PASS | P0:0 | P1:0 | P2:5`, all 5 P2 fixed pre-ship) and `ASTRA-81` (`weft-loom#98` shipped, CI 8/8 GREEN, `evaccorp/spinorflow#1` comment live).
4. Check `cartography/EXPERIMENTATION_QUEUE.md` stays `<= 25` open rows, and run `$HOME/.local/bin/aletheia diagnose` to confirm `HEALTHY`.

### Step 5: Cleanup & Receipt
- Delete `$HOME/.cache/pr_stage/math0_equiangular_3pt_d30` and `$HOME/.cache/pr_stage/math0_equiangular_3pt_d30_verify` and any `/tmp/pr_astra80*` files. Verify `STAGING_ASTRA80_DELETED_OK`.
- Write a compact receipt (`<= 35L`) to:
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra80_c5_equiangular_3pt_sdp/SHIP_ASTRA80_RECEIPT.md`
  containing: live PR URL, commit SHA, `#54` comment URL, fresh-clone `R4`/`SHA256SUMS` pass + receipt hash, CI status, P2-1..P2-5 confirmation, `apros 0/0` staged & live, leak count `0`, canon SHAs, `aletheia diagnose` status, and `STAGING_ASTRA80_DELETED_OK`.
