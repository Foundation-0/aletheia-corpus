# Task: Ship Door 44 Exact Upper Bounds for Binary, Quaternary & Quinary Linear Codes (`3,103` Strict Reductions, `157 N1`, `14` Exact Values) PR to `Foundation-0/quotient-lp-bounds`

You are a meticulous PR packaging and verification worker. Ship the verified exact-rational linear-code upper-bound certificates (`3,103` strict Grassl reductions across `GF(2)`, `GF(4)`, `GF(5)` removing `4,055` dimension steps, `157` `N1` strict improvements beyond all located prior work, `14` exact optimal dimensions including `6` brand-new `N1` optima `k_2(124,5)=110`, `k_2(125,6)=110`, `k_4(59,5)=51`, `k_4(81,58)=5`, `k_4(119,5)=110`, `k_5(59,44)=5` with enumerated code witnesses) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door44_gfq_residue_lp_duals/` as a clean, self-contained PR to `Foundation-0/quotient-lp-bounds`.

## Mandatory Constraints (Zero Exceptions)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/quotient-lp-door44/`** — NEVER clone or stage in `/tmp`! Clean up (`rm -rf "$HOME/.cache/pr_stage/quotient-lp-door44"`) AFTER the PR is open and verified live.
2. **Read `STAGING.md` first** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door44_gfq_residue_lp_duals/` to follow the study's exact file manifest.
   - **EXCLUDE** `door44-gfq-residue-lp-duals.tar.gz` (`8.6 MB` duplicate tarball!), `astra_ultra_door44.log`, `__pycache__`, and any raw third-party downloaded PDFs/HTML inside `prior_art/` (inspect `prior_art/` first — keep compact CSV/JSON/SHA-256 metadata/comparison scripts needed by the verifier, zero copyrighted binaries/PDFs!).
   - Confirm total staged size is compact (~10–12 MB, zero files `> 15 MB`).
3. **Target repo, branch & path:**
   - Clone `Foundation-0/quotient-lp-bounds` (`origin/main`) into `$HOME/.cache/pr_stage/quotient-lp-door44/`.
   - Match the `studies/` convention of PRs #32, #33, #34!
   - Branch: `feat/gf2-gf4-gf5-residue-lp-bounds`
   - Staged directory: `studies/gf2-gf4-gf5-residue-lp-bounds/`
4. **Hygiene & External Writing Gate (SOP-24 `apros` + Law 4):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and follow Raz's voice for `README.md`, `REPORT.md`, and the PR title/body:
     - **ZERO internal IDs** anywhere in committed files, filenames, commit message, or PR body: scrub `Door 44`, `door44`, `Door 39`, `door39`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`. (Rename `verify_door44_gfq_duals.py` -> `verify_gfq_duals.py` and `DOOR44_GFQ_RESIDUE_LP_DUALS_REPORT.md` -> `REPORT.md`, updating internal script/doc references & `SHA256SUMS` cleanly!)
     - **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`).
     - **ZERO em dashes (`—`) or double hyphens (`--`) used as prose dashes**, ZERO hype, honest `N0`/`N1` accounting (`3,103` strict Grassl reductions: `2,946 N0` + `157 N1`; `14` exact values: `8 N0` + `6 N1`, exact-rational oracle with zero floats).
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the PR title, PR body, `README.md`, and `REPORT.md` — require **0/0** errors!
5. **Independent Verification on the Final Staged Tree (R4 `3/3` Byte-Identical PASS):**
   - Run the renamed `verify_gfq_duals.py` in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) inside the staged directory in the git clone, confirming exit `0`, byte-identical stdout, all adversarial mutations rejected, and `sha256sum -c SHA256SUMS` exit `0`.
   - Hygiene grep across the entire staged tree confirming **0 hits** for internal IDs, model/CLI names, `/home/`, `.tar.gz`, and `__pycache__`.
6. **Push, Open PR & Cleanup:**
   - Commit cleanly, push to `origin`, open PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`.
   - Verify live PR via `gh pr view`, then `rm -rf "$HOME/.cache/pr_stage/quotient-lp-door44"`.
7. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door44_gfq_residue_lp_duals/QUOTIENT_LP_DOOR44_PR_RECEIPT.md` with PR URL, branch, commit SHA, staged file count & size, R4 `3/3` receipt, `apros 0/0`, hygiene grep `0`, and cleanup confirmation.
