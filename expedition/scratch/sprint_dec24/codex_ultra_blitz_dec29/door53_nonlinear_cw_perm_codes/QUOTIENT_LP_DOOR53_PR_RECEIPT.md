# PR Receipt: quotient-lp-bounds constant-weight / permutation study

Date: 2026-12-29 UTC
Source payload: `door53_nonlinear_cw_perm_codes/` (this directory)
Target: Foundation-0/quotient-lp-bounds

## Live PR

- PR: https://github.com/Foundation-0/quotient-lp-bounds/pull/38 (OPEN)
- Branch: `feat/constant-weight-permutation-bounds` (off fresh `origin/main`)
- Commit: `ca6815d4e46b8b3429fb7afe6ef09eb1a547db30`
- Destination: `studies/constant-weight-permutation-bounds/` (129 files, 2,707,869 bytes; no existing studies touched)

## Staging and renames

- Staged only in `$HOME/.cache/pr_stage/quotient-lp-door53/` (deleted after live verification).
- `DOOR53_NONLINEAR_CW_PERM_CODES_REPORT.md` -> `REPORT.md`; `verify_door53_exact.py` -> `verify_exact.py` (verifier `REPORT` constant updated to `REPORT.md`); new `README.md` added; all in-file references updated consistently.
- Exclusions respected: `astra_ultra_door53.log`, `vibe_*.log` not copied; no `*.o`/`*.so`/executables/`__pycache__`/`.pyc`; no file over 15 MB (largest is ~1.3 MB class, all under limit).
- Scrub edits: report title neutralized; one irrelevant `github.com/openai/codex/...` URL removed from `prior_art/cw_24_queries.json` (dead search hit, no proof impact); long paragraphs split at sentence boundaries in REPORT.md/PROOFS.md/STAGING.md/README.md to satisfy the A8 420-char rule (word-level diff vs originals confirms zero word changes beyond the intended renames, the title, and one added bullet marker); STAGING.md allowlist and count line updated to 129 files / 2,707,869 bytes (fixed-point verified by recount).

## Verification (all inside the final staged clone, `CUDA_VISIBLE_DEVICES=""`)

- `python3 -I -B verify_exact.py`, `python3 -I -O -B verify_exact.py`, `python3 -I -B -W error verify_exact.py`: all exit 0, stdout byte-identical across the three modes and byte-identical to `R4.txt` (no refresh needed; R4.txt sha256 `82ab4a6ed63b2989ff9b42bf114cec0f0ba3f8b7734bdf48fa70a391d232a1ab` unchanged), stderr empty in all modes.
- `python3 -I -B verify_exact.py --expect REPORT.md`: exit 0 (report fingerprint check passes with renamed files).
- `SHA256SUMS` regenerated over all 128 committed files (excluding itself); `sha256sum -c SHA256SUMS` exit 0, 128/128 OK. SHA256SUMS sha256 `2609f0d09b16112a9e281b6562304d251631203a0402d622ac574400cbb7ae48`.
- `certificates/results.csv` sha256 `730b7640a5fd71163d3cb9041da39183d3850efe7a790effb3564e23d5994321` (pinned INDEX unchanged; verifier ledger check passes).
- STAGING.md allowlist fence matches the on-disk file set exactly (129/129, no extras, no missing).

## Scrub gate

- `git grep --cached -iE 'door.?53|LPI-|SOP-|CS-[0-9]|Track S|KG-|[REDACTED_SECRET:unix_home_path]|codex|astra|claude|opus|gemini|mistral|vibe' -- studies/constant-weight-permutation-bounds`: ZERO matches (exit 1). Plain recursive grep double-check: also zero.

## apros gate (`verify_apros_gate.py --dupes --strict`)

All runs exit 0 with 0 failures and 0 warnings:

- Local: `PR_TITLE.md`, `PR_BODY.md`, `README.md`, `REPORT.md`, `PROOFS.md`, `STAGING.md`.
- Live (re-fetched via `gh pr view 38 --json title,body`): `LIVE_TITLE.md`, `LIVE_BODY.md` pass; live body byte-identical to the gated local `PR_BODY.md`; live title identical to local (modulo trailing newline in the fetch file).

## Key file hashes (staged commit)

- `verify_exact.py` `fc0bff7a1b607026aa334fb2e4bde554c6671089f180fc20594124e06592077e`
- `REPORT.md` `6cc01e6b32d89e470e64436110dffc027d431930a80ea71318a2bad5000bd2be`
- `README.md` `81a7d5979dd127ec629334bab5864300d495d8d465cc9bc0e3daa9c063e02cdd`
- `R4.txt` `82ab4a6ed63b2989ff9b42bf114cec0f0ba3f8b7734bdf48fa70a391d232a1ab`

## Cleanup

- `$HOME/.cache/pr_stage/quotient-lp-door53/` deleted after live PR verification.
