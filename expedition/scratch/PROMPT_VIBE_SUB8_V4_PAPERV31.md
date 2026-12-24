# Fast Finish Pass: Palomar #8 CI Check, Vector 4 Draft PR (`Foundation-0/continuum`), Paper v3.1 Sync (`math0#114`) & Audit Log

Do NOT touch `publish/aletheia-corpus/` (a dedicated run will handle `SOP-8` separately). Keep every action fast, verified, and clean within `420s`.

## Step 0 — Read `apros` Skill First
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting any GitHub PR description or README so all external prose matches Raz's direct, causally dense register (British spelling where natural, zero stock intros/cliches, zero internal IDs like `Vector 4`/`Track S*`/`SOP-*`/`EXP-*`, zero absolute `[REDACTED_SECRET:unix_home_path]` paths).

## Step 1 — Verify GitHub Actions CI for Palomar #8 & `aletheia#156`
1. Check live GitHub Actions status for `Foundation-0/math0` branch `palomar/bala-supercongruence` (HEAD `f55fbf8...` in `/var/tmp/math0_bala_palomar`). Get the full 40-char commit SHA.
   - Verify `Challenge.lean`, `Bala`, `formalization.yaml`, and `README.md` are intact at `f55fbf8`.
   - If `palomar-preflight / verify` is **GREEN**, update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/08_bala_supercongruence.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/INDEX.md` with the exact full 40-char SHA and status `READY_TO_SUBMIT (CI GREEN + PE-01..04 PASS)`.
   - If `palomar-preflight / verify` failed, inspect the exact error lines and fix cleanly if a 1-minute fix suffices; otherwise report the exact error line in the receipt.
2. Check live GitHub Actions status for `Foundation-0/aletheia` PR `#156` (`verify-r4-r5` and all workflow checks). Record exact pass/fail status.

## Step 2 — Open Clean Draft PR for Wilkinson Sign-Flip Cliffs on `Foundation-0/continuum`
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs/` (`FINDINGS.md`, Python scripts, `verification.log`, `RESULTS.json`).
2. Clone `Foundation-0/continuum` cleanly into `/var/tmp/continuum_wilkinson_pr` on branch `feat/wilkinson-sign-flip-cliffs-kuramoto-orbital`.
3. Create a clean subdirectory (matching existing repo layout, e.g. `wilkinson_sign_flip_cliffs/` or `projects/wilkinson_sign_flip_cliffs/` — check repo structure first) containing:
   - `README.md` (concise `apros` overview with honest scope: falsified on IEEE 14/30-bus AC power flow, positive silent false-PD cliffs on Kuramoto swing-equation Hessians and orbital conjunction ellipsoids / LAPACK `dsyevd`/`dpotrf`/`dgesv`, plus the shift-vs-verification boundary).
   - `FINDINGS.md` (cleaned of any `[REDACTED_SECRET:unix_home_path]` host paths or internal IDs if present).
   - All exact experiment Python scripts (`run_all.py` and `exp*.py`), `verification.log`, and a compact `SUMMARY.json` (< 100 KB) extracting headline metrics from `RESULTS.json`. **DO NOT commit the 12.6 MB raw `RESULTS.json`** (`WEIGHTS=0`, no large blobs).
4. Run `$HOME/.local/bin/aletheia audit-check` on the new directory (`0` host paths, `0` secrets, `0` internal IDs).
5. Commit, push branch, and open a **Draft PR** (`gh pr create --draft`) on `Foundation-0/continuum` using `apros` prose. Record the PR URL and commit SHA.

## Step 3 — Sync Blinded-PASS AlphaXiv Paper v3.1 into `Foundation-0/math0#114`
1. Clone/checkout `Foundation-0/math0` branch `feat/bala-cm-asd-genus1` (PR `#114`) into `/var/tmp/math0_pr114_v31`.
2. Copy the blinded-`PASS` Paper v3.1 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/{paper.tex,paper.md,references.bib,METADATA.json}` into the paper folder of PR `#114` (check existing PR `#114` directory layout first so you update in-place cleanly without duplicating!).
3. Verify strict hygiene (`0` host paths, `0` internal IDs, `0` AI/vendor/CLI names) and run `$HOME/.local/bin/aletheia audit-check` on the updated folder.
4. Commit and push to `feat/bala-cm-asd-genus1` (`Foundation-0/math0#114`). Record the commit SHA.

## Step 4 — Update `AUDIT_LOG.md` & Write Receipt
1. Append concise, accurate entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` logging:
   - AlphaXiv Paper v3.1 blinded Asian-family sign-off `PASS` (`0` blocking, `0` minor, `BLIND_AUDIT_ALPHAXIV_BALA_ATY_V3_1.md`, live-verified `arXiv:1201.6195` & `1312.2195`).
   - Wilkinson Sign-Flip Cliffs (`3x -I` byte-identical, falsified on IEEE 14/30-bus AC power flow, positive on Kuramoto swing Hessians & orbital conjunction ellipsoids, Draft PR URL on `Foundation-0/continuum`).
   - Palomar `#8` (`palomar/bala-supercongruence`) CI result & full 40-char SHA.
2. Write a compact `<= 25`-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sub8_v4_paperv31_sync_receipt.txt` with all URLs, full SHAs, CI verdicts, and `audit-check` results.
