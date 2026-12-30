# Vibe Flash PR Shipper Brief: Ship Door 49 (7-Field Classical `codetables.de` Grand Slam: `GF(2)` `129..256`, `GF(7)`, `GF(8)`, `GF(9)` — 10,637 Strict Reductions, 3,261 Provisional N1, 97 Exact Dimensions Including 10 N1 Equalities) to `Foundation-0/quotient-lp-bounds`

**Model:** `vibe mistral-5-0-flash`. **Zero Gemini tokens.** Follow `apros` (`~/.agents/skills/apros/SKILL.md`, `verify_apros_gate.py --dupes --strict` MUST exit `0` with `0` failures and `0` warnings on PR title, staged PR body, live re-fetched PR body, `README.md`, and `REPORT.md`!).

## Source Directory & Manifest
Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door49_gfq_grand_slam`
- Read `STAGING.md` and `SHA256SUMS` first.
- **Stage into:** `studies/gf2-gf7-gf8-gf9-grand-slam/` in a fresh clone of `Foundation-0/quotient-lp-bounds` at **`$HOME/.cache/pr_stage/quotient-lp-door49`** (NEVER `/tmp`!).
- **EXCLUDE:** `astra_ultra_door49.log`, `vibe_*.log`, `__pycache__`, `.pyc`, any raw HTML/PDF dumps (verify `data/` and `prior_art/` contain only clean CSV/JSON/Markdown/Python/receipts; check `find . -size +25M` is empty — note `certificates/` is ~27M total across compressed `.jsonl.gz` files, ensure every single file is safely under GitHub's limits!).
- **Renames for public cleanliness (ZERO internal IDs!):**
  - `DOOR49_GRAND_SLAM_REPORT.md` -> `REPORT.md`
  - `verify_door49_grand_slam_duals.py` -> `verify_grand_slam_duals.py`
  - Add clean `README.md` (passing `apros --dupes --strict 0/0`).
  - Update internal references across `REPORT.md`, `STAGING.md`, `verification/check.sh`, and regenerate `SHA256SUMS` cleanly so `sha256sum -c SHA256SUMS` exits `0` with `100% OK`!
  - Scrub any occurrence of `Door 49`, `door49`, `Door 44`, `door44`, `Door 39`, `door39`, `LPI-`, `SOP-`, `CS-[0-9]`, `Track S`, `KG-`, `[REDACTED_SECRET:unix_home_path]`, or model/vendor/CLI names across `README.md`, `REPORT.md`, `STAGING.md`, `PR_BODY.md`, and script headers (reference `PR #33` and `PR #35` instead of `Door 39` and `Door 44`!).

## Verification Required INSIDE the Final Staged Git Clone (`studies/gf2-gf7-gf8-gf9-grand-slam/`)
1. Run `python3 -I -B verify_grand_slam_duals.py`, `python3 -I -O -B verify_grand_slam_duals.py`, and `python3 -I -B -W error verify_grand_slam_duals.py` — confirm ALL 3 exit `0` with byte-identical stdout!
2. Run `sh verification/check.sh` -> MUST exit `0` (confirming all 10,637 reductions, 97 equalities, 27 adversarial rejection tests, and `sha256sum -c SHA256SUMS` `100% OK`!).
3. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, staged PR body, `README.md`, and `REPORT.md` — MUST exit `0` with **`0` failures, `0` warnings**!
   - Key verified facts to include crisply (zero em dashes, zero `@`-mentions, Raz voice, honest Law-4 framing):
     - **10,637 strict Grassl dimension reductions (`28,045` dimension steps removed)** across `GF(2)` (`n = 129..256`: `5,362` strict, `3,233` provisional N1), `GF(7)` (`1..100`: `492` strict, `8` N1), `GF(8)` (`1..130`: `2,430` strict, `16` N1), and `GF(9)` (`1..130`: `2,353` strict, `4` N1) — **`3,261` provisional N1 reductions** and **`97` verified exact optimal dimensions (`10` N1 equalities with explicit generator witnesses!)**.
     - Headline exact theorems: $k_2(178,5) = k_2(179,6) = 163$ (implying every Sidon set in $\mathbb{F}_2^{14}$ has at most `178` elements), plus exact N1 values $k_7(66,54)=4$, $k_7(73,60)=4$, $k_7(80,66)=4$, $k_8(74,62)=4$, $k_8(82,69)=4$, $k_8(122,104)=4$, $k_8(130,111)=4$, and $k_9(91,78)=4$.
     - Combined across all 7 classical fields of `codetables.de` with `PR #33` (`GF(3)`) and `PR #35` (`GF(2)` `1..128`, `GF(4)`, `GF(5)`): **`14,225` strict reductions (`32,638` dimension steps removed), `3,518` provisional N1, and `116` verified exact optimal dimensions (`20` N1)**.

## Open PR & Cleanup
1. Branch: `feat/gf2-gf7-gf8-gf9-grand-slam-bounds` (base `main`).
2. Push branch and open PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`.
3. Re-fetch live PR title & body via `gh pr view <num> --json title,body` and re-run `verify_apros_gate.py --dupes --strict` on the live body -> `0/0`!
4. Delete `$HOME/.cache/pr_stage/quotient-lp-door49` cleanly after live verification.
5. Write `QUOTIENT_LP_DOOR49_PR_RECEIPT.md` in the current working directory (`door49_gfq_grand_slam/`) with PR URL, branch, commit SHA, file count & size, R4 3-mode verification summary, `sha256sum -c` result, `apros 0/0` confirmation, and staging cleanup confirmation.
