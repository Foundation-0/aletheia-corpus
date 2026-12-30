# Ship Brief: Kneser-Poulsen Wall-Local Criteria (#599) -> Foundation-0/math0 PR + math0#54 + 1337isnot1337/solved-conjectures#599

You are shipping our cross-family-audited (`PASS_WITH_FIXES`, `N1_provisional`, both Theorem A and Theorem B verified, all 5 publication blockers `B1-B5` patched and verified `9/9` R4 in `review/patched/`, plus the two referee-constructed exact examples proving Theorem B strictly extends Theorem A in dimension 6 and exhibiting a strictly negative growing wall on an actual 3D expanding lift) Kneser-Poulsen `#599` study to `Foundation-0/math0` (`studies/kp599-wall-local-criteria/`), `Foundation-0/math0#54`, and `1337isnot1337/solved-conjectures#599`.

PI ALREADY PRE-APPROVED PUBLIC ORG PRs AND THIRD-PARTY CONTRIBUTIONS (strictly post cross-family blinded audit, which PASSED WITH TESTED PATCH) — EXECUTE AUTONOMOUSLY.

## Source Artifacts (Read-Only Reference — Copy to Staging)
- Audited, patched candidate tree (`B1-B5` fixed, verified `9/9` R4):
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/kp599_blinded_audit_r1/review/patched/`
- Independent referee report (read for exact `B1-B5` repairs, `NB1-NB5` polish, and the two new exact constructions: complete dim-6 rank-10 separation of Theorem B from Theorem A + dim-3 actual negative growing wall on an expanding lift):
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/kp599_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`
- Referee's independent exact scripts (`exact.py`, `witness.py`, `events.py` if needed to double-check exact coordinates of the dim-6 rank-10 separation and dim-3 negative wall — do NOT dump audit metadata or vendor names; integrate cleanly or include the exact verified witness data cleanly if helpful, keeping 100% R4/mutation parity!).

## Mandatory Requirements
1. **Stage ONLY in `$HOME/.cache/pr_stage/kp599-wall-local/`** (NEVER `/tmp`), fresh clone of `Foundation-0/math0` from `origin/main` onto branch `feat/kp599-wall-local-criteria`.
2. **Target study directory:** `studies/kp599-wall-local-criteria/` containing:
   - `README.md` (new, concise, passes `apros --dupes --strict` `0/0`, clearly stating honest scope: unrestricted Kneser-Poulsen for `d >= 3` remains open; both wall-local criteria Theorem A and Theorem B are proved; Theorem B strictly extends Theorem A via the dim-6 rank-10 construction; `N1_provisional`)
   - `KNESER_POULSEN_599_REPORT.md` (from `review/patched/`, applying clean `NB1-NB5` polish, noting the dim-6 separation of B from A and dim-3 negative growing wall cleanly in the text, AND removing any internal workflow labels such as `Law 4` / `SOP-*` / `LPI-*` / `OPUS*` / `ASTRA*` / em or en dashes / vendor or model names)
   - `CLAIMS_SPEC.md`, `PRIOR_ART_KP599.md`, `verify_kp599.py`, `independent_recheck.py`, `mutate_kp599.py`, `run_r4.py`, `R4.json`, `SHA256SUMS` (regenerated AFTER all final edits; exclude any large external copyright PDFs from `prior_art_sources/` — cite Bezdek-Connelly arXiv:math/0108098 and Gorbovickis CDM 9(1) 2014 by bibliographic citation & URL instead of committing third-party PDFs to git!).
3. **Full Verification on Staged Tree (BEFORE push) AND Separate Fresh Clone (AFTER push):**
   - Run `python3 -I -B run_r4.py` (9/9 runs: `verify_kp599.py`, `independent_recheck.py`, `mutate_kp599.py` across `-I -B`, `-I -O -B`, `-I -B -W error`: exit 0, empty stderr, byte-identical stdout across modes, `100%` mutation kill rate, `0` survivors, `0` crashes, `0` bare `assert`s).
   - Also verify read-only execution (`chmod -R a-w` throwaway copy or no writes inside read-only dir if `run_r4.py` supports it; note exact behavior).
   - Generate and verify `sha256sum -c SHA256SUMS` (`100% OK`).
   - Strict leak scan across all staged files: `WEIGHTS=0`, `0` third-party PDFs, `0` `/home/<user>` paths, `0` secrets, `0` internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-*`/`KG-*`/`AUDIT-*`), `0` model/vendor/CLI names, `0` `__pycache__`.
4. **Mandatory `apros` Writing Gate (SOP-24):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, PR body, `math0#54` tracker comment, and `1337isnot1337/solved-conjectures#599` comment (`0 fail / 0 warn` required; `0 fail` on `KNESER_POULSEN_599_REPORT.md`, `CLAIMS_SPEC.md`, `PRIOR_ART_KP599.md`!).
   - Zero em/en dashes (`—`, `–`), zero `@`-mentions, zero internal IDs, zero model/vendor/CLI names.
   - End EVERY GitHub PR body and issue comment with exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
5. **Ship Actions:**
   - **Ship 1 (`Foundation-0/math0`):** Single clean commit (no co-author trailers), push `feat/kp599-wall-local-criteria`, open PR; re-fetch live PR body via `gh pr view` and re-gate `apros --dupes --strict` (`0/0` live!). Fresh-clone verify in `$HOME/.cache/pr_stage/kp599-wall-local-fresh/` (`sha256sum -c SHA256SUMS` + 9/9 R4 parity + `0` leaks), then DELETE both staging directories under `$HOME/.cache/pr_stage/`.
   - **Ship 2 (`Foundation-0/math0#54`):** Post concise `apros 0/0`-verified tracker comment linking the live PR; re-fetch live comment and confirm `0/0`.
   - **Ship 3 (`1337isnot1337/solved-conjectures#599`):** Check `gh issue view 599 -R 1337isnot1337/solved-conjectures --comments` and `AGENTS.md` policy (same pattern as `#3519`: announce cleanly on the open issue thread rather than opening an unsolicited `main` PR, unless `#599` is closed or already answered identically). Post a crisp, honest, `apros 0/0`-verified comment summarizing Theorem A (joint affine rank <= d+2, strictly generalizing Gorbovickis without perturbation, sharp at d+2), Theorem B (radial convexity lifting rank to d+4 + strict separation from A via the dim-6 rank-10 construction + triangle identity), the Gram-difference inertia sufficient test, honest scope (unrestricted KP for `d >= 3` remains open, `N1_provisional`), and link to the live `Foundation-0/math0` PR. Re-fetch live comment via `gh api` and confirm `apros 0/0`!
6. **Receipt:** Write a concise receipt (`<= 90` lines) to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/KP599_SHIP_AND_UPSTREAM_RECEIPT.md`
   including live `math0` PR URL, HEAD SHA, `math0#54` comment URL, `solved-conjectures#599` comment URL, `SHA256SUMS` count, R4 9/9 & mutation counts, `apros 0/0` staged+live receipts, and staging cleanup confirmation.
