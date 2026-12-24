ALETHEIA-SCOPE: systems

# Three-Part Clean Sync & Build-in-Public Shipping (Option A v2 + Kintali/Besevic v2 Citations + Černý/Trifference Study PR)

Execute these three bounded pure-math / systems engineering tasks cleanly, following all public-hygiene rules (**ZERO** internal IDs like `LPI-*`/`SOP-*`/`K-*`/`EXP-*`/`Track S*`/`CS-*` in public repos/PRs/emails, **ZERO** `[REDACTED_SECRET:unix_home_path]` host paths, **ZERO** AI vendor names, **ZERO** `Co-Authored-By` trailers; load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `source-examples.md` before writing public prose; use HTTPS clones under `$HOME/.cache/aletheia-work/` and `rm -rf` all clones when done; **ZERO** `lake build`s).

## Part 1 — Fast-Forward Sync Option A v2 to `Foundation-0/aletheia#165` + Local Ledger Updates
1. Inspect the installed Option A v2 files:
   - `$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py`
   - `$HOME/.gemini/config/plugins/aletheia-research/tests/test_breakthrough_autopeel.py`
2. Clone `https://github.com/Foundation-0/aletheia.git` into `$HOME/.cache/aletheia-work/aletheia_pr165_v2` and check out the PR `#165` branch (`git fetch origin` + pull fast-forward on top of `c1c1766a`).
3. Mirror BOTH files identically into the repo (wherever PR `#165` placed them in `c1c1766a`), verify `sha256sum` matches installed copies byte-for-byte.
4. Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_breakthrough_autopeel.py` (confirm `14/14 PASS` x3), run `tests/run_all.py` (confirm all pass, `PYCACHE=0`), and run `$HOME/.local/bin/aletheia audit-check` on both files.
5. Commit (author `Ahraz Arifuddin <shahid@askaconsult.com>`, no `Co-Authored-By`), push fast-forward to PR `#165`'s branch, post a concise `apros` update comment on `Foundation-0/aletheia#165` (`--body-file - <<'EOF'`), and `rm -rf "$HOME/.cache/aletheia-work/aletheia_pr165_v2"`.
6. Locally in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/`:
   - Append concise `LPI-112` entries to `PI_IDEAS_LEDGER.md` and `KAIZEN_CHANGELOG.md` documenting Option A v2 (same-pass `mtime` gate + `SECOND_ORDER_N1_EMERGENCE` recursion + stale-mark invalidation, `14/14` `3× -I PASS`, synced to `aletheia#165`) and Options B & C.
   - Log the Cordella `FrankTheRopeOrg/lonelyrunner-spectrum` mislabelled counter from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sjmoran/PRIOR_ART_AND_CORDELLA_LONELYRUNNER.md` in `cartography/UPSTREAM_PR_QUEUE.md` (status: `LOGGED_AWAITING_PI_SIGNOFF`).

## Part 2 — Apply Kintali (1 Aug 2026) & Besevic v2 Law-4 Citations to `Foundation-0/math0#134` and Outreach Draft
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sjmoran/PRIOR_ART_AND_CORDELLA_LONELYRUNNER.md` (specifically the exact drafted citations & honest Law-4 scoping distinguishing Coulomb `\alpha = 1` prior art from our all-`\alpha > 0` cusp count, closed-form orientation identity, incentre zero, T1 convex-quad `M_2^{convex}(4) >= 3`, and T3 regular `D`-simplex face-ray classification).
2. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_pr134_citations`, check out PR `#134`'s branch, apply the exact Kintali + Besevic v2 citations and honest scoping cleanly to the study README/report, update `SHA256SUMS` if modified, verify `sha256sum -c SHA256SUMS` and `$HOME/.local/bin/aletheia audit-check`, push fast-forward to PR `#134`'s branch, post a concise `apros` note on `Foundation-0/math0#134` (`--body-file - <<'EOF'`), and `rm -rf "$HOME/.cache/aletheia-work/math0_pr134_citations"`.
3. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/OUTREACH_MORAN_CORDELLA_APROS.md` in `apros` voice to include the honest Kintali + Besevic v2 `\alpha = 1` prior-art citations alongside our verified all-`\alpha > 0` / T1 / T3 advances (keeping it crisp, natural, and ready for Ahraz to send; verify `aletheia audit-check PASS`).

## Part 3 — Ship Verified Černý Connected-Swap (`Thm A` & `Thm B` for all `n`) + Trifference Pair-LP Study to `Foundation-0/math0`
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave/` (`SOP27_WHY_PEEL_1337_DEC16_WAVE.md`, `verify_sop27_1337_wave.py`, `SOP27_1337_WAVE_CERT.json`, and the base verifier from `portal_1337_dec16_wave_receipt.txt`).
2. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_cerny_triff_pr`, branch `study/cerny-connected-swap-and-trifference-lp` off `main`.
3. Package a crisp, self-contained study directory `studies/cerny-connected-swap-and-trifference-lp/` containing:
   - `README.md` (`apros` voice, clearly crediting `1337isnot1337/solved-conjectures` as motivating context and stating exact Law-4 novelty: `Thm A` exact potential `\Phi(S) = |S| - 2 + \sum(S)` giving reset `n(n+1)/2 - 2` for all `n`; `Thm B` transposition graph + edge idempotent `reset = n - 2 + transmission(u) <= n(n+1)/2 - 2`, equality iff path end; exhaustive `n = 7` across all `210` orbits = `26`; trifference 4th-moment sharpenings `9 -> 10/3`, `5 -> 219/50`, optimal in `[55/18, 10/3 + o(1)]`, pair-LP Delsarte uniform-slack wall `M = 1 + (3^n-1)/(2^n-1)` for `n <= 16`).
   - `verify_cerny_trifference.py` (cleanly adapted from `verify_sop27_1337_wave.py` with `0` bare `assert`s, `0` host paths, `0` internal IDs), plus `CERT.json` and `SHA256SUMS`.
4. Verify `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), `sha256sum -c SHA256SUMS`, and `$HOME/.local/bin/aletheia audit-check` on the entire study directory.
5. Push branch `study/cerny-connected-swap-and-trifference-lp` to `Foundation-0/math0`, open a PR (`gh pr create --body-file - <<'EOF'`), post a crisp Breakthrough Tracker `#54` comment, and `rm -rf "$HOME/.cache/aletheia-work/math0_cerny_triff_pr"`.

## Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sync_v2_priorart_1337pr_receipt.txt` (`<=30` lines) with: Part 1 commit SHA + test counts + ledger updates, Part 2 `math0#134` commit SHA + updated outreach path + `READY_TO_SEND=YES`, Part 3 new `math0` PR URL + commit SHA + `VERIFY_3X_I=PASS` + `AUDIT_CHECK=PASS`, and `CLEANUP_OK`.
