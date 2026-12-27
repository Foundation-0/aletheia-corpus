# Task: Ship Sealed Taletskii `{4,5,6}` Unrestricted `V_5–V_6` Seam Theorem to `Foundation-0/math0`

You are an execution & packaging engineer (`vibe/mistral-5-0-flash`). Ship the exact-rational Taletskii `{4,5,6}` seam-closure package cleanly to `Foundation-0/math0` per `SOP-11b`, `SOP-24` (`apros 0/0`), Law-4 scope honesty, and `R4` parity.

## Source Deliverables (already verified `18/18 SHA256SUMS OK`, `9,397,504` exact Bernstein coefficients, ZERO floats, `38/38` faults killed, `3x R4` `7dbf4a24067e211397d0a23f1928efaed231cecba09f7bade25f143a6e7c5c21`)
Source dir: `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_taletskii_v5v6_seam/`
Keep files cleanly organized (`verify_taletskii_456_full.py`, `cert_456_full.json`, `PROOF_V5V6_CLOSURE.md`, `FINDINGS.md`, `prior_45_seal/PROOF.md`, `search_provenance/`, `r4_normal.out`, `r4_optimized.out`, `r4_warnings.out`, `SHA256SUMS`).

## CRITICAL LAW-4 HONESTY REQUIREMENT (DO NOT OVERCLAIM!)
State plainly and prominently in BOTH `README.md` AND the PR title/body:
- **What IS proved (exact, zero floats):** Every finite simple graph with all vertex degrees in `{4, 5, 6}`, no `K_6` component, and `S = n_5 + 2 n_6 > 0` satisfies `D_4^4 < 2^S i^4`, with `5-6` edges unrestricted (`log(D_4/i)/S < 17319194/10^8 < (ln 2)/4`; `9,397,504` nonnegative exact Bernstein coefficients; `38/38` fault injections rejected). Every connected `{4, 5, 6}` graph except `K_6` satisfies `Phi <= 1`.
- **What is STILL OPEN (honest scope):** The full connected `k = 4` Taletskii conjecture is **NOT** proved by this PR. A `{4, 5, 6}` graph with average degree `<= 4` is 4-regular (trivial), and an earlier informal claim that the full conjecture reduces to `{4, 5, 6}` cores via negative vertex weights is not proved; vertices of degree `<= 3` and `>= 7` remain open. No Lean formalization or external peer review yet.

## Steps
1. Check PR `#354` on `Foundation-0/math0` (`gh pr view 354 --repo Foundation-0/math0 --json state,headRefName,title,url`).
   - If `#354` is STILL OPEN and we should open a clean companion PR (preferred so we never clobber `#354`'s history or make PR `#354` huge; cross-link `#354` in the body!), create a fresh git worktree from `$HOME/Projects/expedition/repos/math0` (or `$HOME/Projects/math0` — check which exists, else clone into scratch) on a brand-new branch `feat/taletskii-456-v5v6-seam-closure` from `origin/main` under `$HOME/Projects/expedition/scratch/sprint_dec24/taletskii_456_math0_pr/wt_math0`.
2. Place the study under `studies/taletskii-456-v5v6-seam/` (matching existing `studies/` layout in `Foundation-0/math0`). Copy all 18 files from `SHA256SUMS` preserving subdirectories (`prior_45_seal/PROOF.md`, `search_provenance/*`).
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first. Write a crisp, direct `README.md` in Raz's voice (plain direct prose, zero em-dashes, zero internal IDs like `Track S*`/`SOP-*`/`LPI-*`/`EXP-*`/`CS-*`, zero `/home/` paths, zero model/vendor/CLI names). Check if `FINDINGS.md` or `PROOF_V5V6_CLOSURE.md` has any `/home/` paths or internal IDs or em-dashes (ONLY touch `README.md` unless a hygiene issue exists; if you touch anything covered by `SHA256SUMS`, regenerate `SHA256SUMS` cleanly and re-verify `sha256sum -c SHA256SUMS`). Add `README.md` to `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
4. Re-verify inside the study directory:
   - Run `python3 -I -B verify_taletskii_456_full.py` (at least `-I -B` and `-I -O -B` and `-I -B -W error` — note each takes ~35s; run all 3 `R4` checks and confirm all 3 stdout SHA-256 hashes equal `7dbf4a24067e211397d0a23f1928efaed231cecba09f7bade25f143a6e7c5c21`!).
   - Confirm zero `/home/`, zero secrets, zero internal IDs, zero `__pycache__`.
5. Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `README.md` and your PR body markdown (include `> Automated posting by agentic team with human oversight.` once at the bottom of the PR body) until `0/0` PASS.
6. Commit, push `feat/taletskii-456-v5v6-seam-closure` to `origin`, open PR on `Foundation-0/math0` (referencing `#354`), read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body`, and verify `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
7. Remove the temporary worktree after pushing. Write a compact `<=20L` receipt at `$HOME/Projects/expedition/scratch/sprint_dec24/taletskii_456_math0_pr/SHIP_RECEIPT.md`.
