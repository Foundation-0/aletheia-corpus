# Ship receipt: tournament flag-algebra certificates to Foundation-0/math0

Date: 30 December 2026. CPU only (`CUDA_VISIBLE_DEVICES=""` throughout).

## Live PR

- URL: https://github.com/Foundation-0/math0/pull/507 (state: OPEN)
- Branch: `feat/tournament-flag-algebra-certificates` (off `main`)
- Commit: `2d1a7ac30e4e75f35c575f91de085a53c8526904`
- Study folder: `studies/tournament-flag-algebra-certificates/`
- Files: 27 (12 certificates + 15 study files); total size 2,722,863 bytes (2.6 MiB); largest file 317,259 bytes; zero files over 2 MB; WEIGHTS=0 (no .log/.pt/.pth/.bin/.safetensors/.npz/.npy/.so/.o).

## Audit fixes carried (F1-F6)

- F1: AST allowlist for `math.{comb,factorial,gcd,prod}` plus rejection of `__truediv__/__rtruediv__/__float__/__pow__/__rpow__` attributes in `verify_flag_algebras.py`.
- F2: generic chunk folding plus word-range check in `orbit_function`.
- F3: relative `__file__` fix in `read()` (`(__file__.rpartition("/")[0] or ".")`).
- F4: malformed JSON / `RecursionError` / `UnicodeDecodeError` mapped cleanly to `Rejected("malformed JSON")`.
- F5: E7 novelty disclosure carried in `REPORT.md` §7 and `PRIOR_ART.md` (64*U_E7 ~ 1.8843 vs the uncertified Sikora-Kuc v3 App. B remark below 1.7; N2 tag rests on the rigorous comparator C_7 ~ 0.0518).
- F6: Coregliano Lemma 3.2 anchor corrected to `arxiv.org/pdf/1503.04124v2#page=13` in `README.md`, `REPORT.md`, `PRIOR_ART.md`.
- Independent tools staged and adapted to run in-place with zero host paths and zero internal identifiers: `independent_flag_algebras_recheck.py` (paths relative to script dir; `os` allowlisted in its self-audit) and `check_boundaries.py` (default dir = script dir; relative path printing).

## 3x R4 verification (modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`)

Byte-identical stdout across all three modes and 0-byte stderr for every program, both in the staging clone and in a fresh clone of the pushed branch. Digests (identical in all modes, staging and fresh clone):

| Program | stdout SHA-256 | Result |
|---|---|---|
| verify_flag_algebras.py | `307ae4965196eacc2b5113e58fd4573bb5cbac802d68d3e34f4d98345e5fa2ae` | 12/12 PASS |
| independent_flag_algebras_recheck.py | `e8bbbb001034040be5334393d5bbcab9ad40919f81bb3857ba0365318e5042c0` | 12/12 PASS, all values match (456 unlabeled / 2,097,152 labeled 7-tournaments) |
| mutate_flag_algebras.py | `b4579c9ab099ae9e1611ca4ca70837f7c280bc9d29e96e22e69aadf361a1b47f` | 1547/1547 killed, 0 survivors |
| check_boundaries.py | `b69aafdac068a99d76f039d1dc1635d618908d778d94ceba6c0b06054e625858` | 97/97 as expected, 0 deviations |

`sha256sum -c SHA256SUMS`: all 26 entries OK in staging and in the fresh clone.

## apros prose gate (`verify_apros_gate.py --dupes --strict`)

| File | Result |
|---|---|
| README.md | PASS, 0 failures, 0 warnings |
| REPORT.md | PASS, 0 failures, 0 warnings |
| PRIOR_ART.md | PASS, 0 failures, 0 warnings |
| PR body (staged) | PASS, 0 failures, 0 warnings |
| PR body (live, re-fetched via `gh pr view 507 --json body`) | PASS, 0 failures, 0 warnings; byte-identical to staged except a trailing newline added by GitHub |

## Zero-leak scan

Pattern `/home/|/Users/|shahid|ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|flag_algebras_blinded|CANDIDATE-FA|` + em dash + en dash (case-insensitive): 0 hits across the entire staged study directory, 0 hits in the staged PR body, 0 hits in the live PR body, 0 hits in the fresh clone. Zero `@`-mentions in all `.md` files and both PR bodies. PR body ends with the required line `Posted via an automated research workflow on behalf of ahrazzle.`

## Fresh-clone verification

Fresh clone of the pushed branch into a separate directory: `sha256sum -c SHA256SUMS` 100% OK; all four programs re-run 3x R4 with digests exactly matching the table above and 0 stderr; zero-leak scan clean; WEIGHTS=0; no files over 2 MB; no `__pycache__` or temp artifacts.

## Staging cleanup

Removed: `$HOME/.cache/pr_stage/math0_flag_algebras`, `$HOME/.cache/pr_stage/math0_flag_algebras_verify`, `$HOME/.cache/pr_stage/math0_flag_algebras_pr_body.md`, `$HOME/.cache/pr_stage/math0_live_pr_body.md`, plus temporary patch/smoke files. Confirmed absent after removal.

## Notes

- The verifier and mutation-suite stdout digests are unchanged from the pre-audit snapshot (the F1-F4 hardening alters no accepted behavior on the registered problems); the independent recheck and boundary digests are new because those scripts were adapted to run in-place.
- Commit message omitted the usual agent co-author trailer to keep the public commit leak-free per the task's zero-leak rule.
