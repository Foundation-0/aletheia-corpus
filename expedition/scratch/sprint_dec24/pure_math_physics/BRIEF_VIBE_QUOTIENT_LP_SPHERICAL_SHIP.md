# PR Shipping Brief: Exact-Rational 3-Point SDP Spherical Code Bounds & Infinite-Degree LP Obstructions (`Foundation-0/quotient-lp-bounds`)

Ship the audited, hardened, zero-float exact-rational spherical-code 3-point Bachoc-Vallentin SDP + Putinar/Schmudgen SOS + infinite-degree Delsarte LP obstruction study to **`Foundation-0/quotient-lp-bounds`** as a clean, branch-protected PR.

## 1. Source & Target Paths
- **Source study directory (read-only reference):**
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra41_spherical_codes_sdp`
- **Blinded audit verdict & hardening patch (read-only reference — DO NOT copy model/audit internal metadata into repo!):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/spherical_codes_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/spherical_codes_blinded_audit_r1/candidate_hardening.patch`
- **Target GitHub repository:** `Foundation-0/quotient-lp-bounds`
- **Target branch:** `feat/spherical-codes-exact-3pt-sdp`
- **Target directory in repo:** `studies/spherical-codes-exact-3pt-sdp/` (first inspect `Foundation-0/quotient-lp-bounds` `main` layout to match any existing `studies/` convention cleanly!)
- **Staging clone path (NEVER `/tmp`):** `$HOME/.cache/pr_stage/quotient-lp-spherical-3pt/`
- **Fresh-clone verification path:** `$HOME/.cache/pr_stage/quotient-lp-spherical-3pt-verify/`
- **Receipt output file:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QUOTIENT_LP_SPHERICAL_SHIP_RECEIPT.md`

## 2. Mandatory Audit Fixes (`B1`-`B4` + Nits) Before Sealing
Apply ALL FOUR required fixes from `BLINDED_AUDIT_VERDICT.md` / `candidate_hardening.patch` PLUS the non-blocking nits cleanly:
1. **B1 (Packaging & Reproducibility):**
   - **INCLUDE `seeds/*.json`** (`16` seed files, `3.1M`) alongside `certificates/*.json` (`18` certificate files, `15M`), `portfolio.json`, `lp_obstructions.json`, `charts.json`, `verify_spherical_codes.py`, `mutate_spherical_codes.py`, `check_known_codes.py`, `generate_spherical_codes.py`, `reproduce.py`, `REPORT.md` (renamed from `ASTRA41_SPHERICAL_CODES_REPORT.md`), `PRIOR_ART_SPHERICAL_CODES.md`, `README.md`, and transcripts (`verification.txt`, `mutation_audit.txt`, `point_checks.txt`, `parity.txt`) — **EXCLUDE** `BRIEF_*.md`, `*.log`, `__pycache__/`, `*.pyc`, and any binary weights (`WEIGHTS=0`).
   - Also apply the `B1` hardening in `verify_spherical_codes.py` so `--seal` cleanly validates all shipped files including `seeds/*.json` and passes `SHA256SUMS OK` (`exit 0`), and verify `generate_spherical_codes.py replay` finds `seeds/` cleanly without `FileNotFoundError`.
2. **B2 (Diagnostics):**
   - In `verify_spherical_codes.py`'s `manifest()` function, re-raise `Invalid` unchanged instead of swallowing it into a bare `"manifest"` message.
3. **B3 (Honest Novelty Calibration — CRITICAL):**
   - Calibrate ALL 11 non-control rows (`s13`, `s16`, `s19`, `s21`, `b4`, `b5`, `b52`, `b6`, `b62`, `b7`, `b72`) strictly as **`N2_provisional`** (NOT bare `N2`) across `README.md`, `REPORT.md`, `PRIOR_ART_SPHERICAL_CODES.md`, `portfolio.json` (if tagged there — keep certificate verification invariant!), and the PR description!
   - Keep the 7 control rows (`ico`, `cell24`, `e8`, `t15`, `t16`, `t17`, `t28`) strictly **`N0`**.
   - Exact portfolio tally: **`18` exact-rational certificates (`11x N2_provisional`, `7x N0`, `0x N1`) + `11/11` infinite-degree Delsarte LP obstructions**.
4. **B4 (Prior-Art Completeness & Nits):**
   - Cite BOTH nearest prior-art bounds in `PRIOR_ART_SPHERICAL_CODES.md` and `REPORT.md`:
     - For `s13` ($A(4, 27/100) \le 12$): Boyvalenkov-Kazakov 1995 Ex. 2b ($A(4, 1/4) \le 12$) and Cohn-de Laat-Leijenhorst 2403.16874 v2 Table 1 (`(4, 12, 1/4)` optimal via four-point bound).
     - For `s21` ($A(4, 89/200) \le 20$): Boyvalenkov-Dragnev-Hardin-Saff-Stoyanova 1906.03062 LP ($A(4, 0.44767) \le 22$).
   - Fix the 3 non-blocking nits:
     - Add duplicate-key rejection to `check_known_codes.py`'s JSON loader (without breaking `3x R4` or zero-float/zero-assert purity!).
     - Fix Cohn-de Laat-Leijenhorst table numbering to match arXiv source (`Tables 1-5`, not `"1.2, 6.1"`).
     - Clarify in `REPORT.md` that the verifier checks LP obstruction tails at multiples of 8 (`16, 24, 32, 32, 32, 24, 24, 16, 16, 16, 16`) while the earliest degree per row is `14, 24, 28, 25, 27, 17, 18, 14, 15, 13, 15`.

## 3. Mandatory Skills, Voice (`apros`), & Zero-Leak Hygiene
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting/editing `README.md`, `REPORT.md`, `PRIOR_ART_SPHERICAL_CODES.md`, or the PR body.**
   - Match Raz's concise, precise mathematical prose; **ZERO em dashes (`—`) or en dashes (`–`)**, **ZERO `@`-mentions**, **ZERO host paths (`[REDACTED_SECRET:unix_home_path]`)**, **ZERO internal IDs** (`ASTRA41`, `ASTRA-41`, `LPI-*`, `SOP-*`, `CS-[0-9]`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `KG-*`), **ZERO model/vendor/CLI names** (`Codex`, `Astra`, `Claude`, `Opus`, `Gemini`, `Mistral`, `Vibe`, `OpenAI`, `Anthropic`, `DeepMind`).
   - Note: check `verify_spherical_codes.py`, `reproduce.py`, `REPORT.md`, `PRIOR_ART_SPHERICAL_CODES.md`, and transcripts for any lingering `ASTRA41` / `astra41` references (rename cleanly to `REPORT.md` / `spherical_codes`!).
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` and require **`0/0` findings** on `README.md`, `REPORT.md`, `PRIOR_ART_SPHERICAL_CODES.md`, staged PR body, and re-fetched live PR body!
   - End the GitHub PR body with the exact footer:
     `Posted via an automated research workflow on behalf of ahrazzle.`
2. **Exact-Rational Verification, `3x R4` Parity, & Mutation Audit:**
   - Verify AST purity on `verify_spherical_codes.py`, `mutate_spherical_codes.py`, `check_known_codes.py`: pure Python stdlib only, `0` floats, `0` bare `assert`s (`0` `/` in proof path `verify_spherical_codes.py`).
   - Regenerate `SHA256SUMS` (`LC_ALL=C sort`, covering all other files in `studies/spherical-codes-exact-3pt-sdp/` including `seeds/*.json` and `certificates/*.json`), then run `sha256sum -c SHA256SUMS` (`100% OK`).
   - Run **3x R4 parity** (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on:
     - `verify_spherical_codes.py` (and `verify_spherical_codes.py --seal` -> `SHA256SUMS OK`, exit `0`!)
     - `mutate_spherical_codes.py` (`75/75` families killed, `0` survivors!)
     - `check_known_codes.py` (`0` violations!)
     All 3 modes MUST exit `0`, emit `0` bytes stderr, and produce byte-identical stdout! Update `verification.txt`, `mutation_audit.txt`, `point_checks.txt`, `parity.txt` (then re-seal `SHA256SUMS` and re-run `--seal` so transcripts match exact post-patch outputs!).
3. **Zero-Leak Scan, Push, PR, Fresh-Clone Audit, & Cleanup:**
   - Run leak scan across the entire target study directory (`0` hits for `/home/`, `ASTRA`/`astra`, `LPI-`, `SOP-`, `EXP-Q`, `CS-[0-9]`, `AUDIT-`, `KG-`, `Codex`, `Claude`, `Opus`, `Gemini`, `Mistral`, `Vibe`, `OpenAI`, `Anthropic`, `DeepMind`, `aletheia`, em/en dashes, `@`-mentions in prose, secret patterns). Confirm `WEIGHTS=0`.
   - Check `gh api repos/Foundation-0/quotient-lp-bounds/code-scanning/default-setup --jq .state 2>/dev/null` only if touching workflows (do NOT touch workflows!).
   - Commit cleanly on `feat/spherical-codes-exact-3pt-sdp`, push to `origin`, open PR via `gh pr create`.
   - **Fresh-clone verification:** clone `https://github.com/Foundation-0/quotient-lp-bounds.git` branch `feat/spherical-codes-exact-3pt-sdp` into `$HOME/.cache/pr_stage/quotient-lp-spherical-3pt-verify/`, run:
     - `sha256sum -c SHA256SUMS` (`100% OK`)
     - `verify_spherical_codes.py --seal` (`SHA256SUMS OK`, exit `0`)
     - `3x R4` parity on `verify_spherical_codes.py`, `mutate_spherical_codes.py` (`75/75` killed), and `check_known_codes.py`
     - `apros --dupes --strict` `0/0` on fresh-clone `README.md`, `REPORT.md`, `PRIOR_ART_SPHERICAL_CODES.md`, AND re-fetched live PR body (`gh pr view <num> --repo Foundation-0/quotient-lp-bounds --json body -q .body`).
     - Leak scan `0` hits, `WEIGHTS=0`.
   - Delete BOTH `$HOME/.cache/pr_stage/quotient-lp-spherical-3pt/` and `$HOME/.cache/pr_stage/quotient-lp-spherical-3pt-verify/` after fresh-clone verification passes!
4. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QUOTIENT_LP_SPHERICAL_SHIP_RECEIPT.md` (<= 60 lines) containing: PR URL, PR number, commit SHA, branch, target dir, file count, total size, `WEIGHTS=0`, `B1`-`B4` + nits status, `SHA256SUMS` + `--seal` pass count, `3x R4` digests & `75/75` mutation result, `apros 0/0` staged + live, `0` leaks, fresh-clone confirmation, and staging cleanup confirmation.
