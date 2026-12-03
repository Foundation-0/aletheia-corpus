# External R3 Delta Sign-Off Report: `aska-physical/funi-frame` (`HEAD 42d798e4`)

- **Report ID:** `REVIEW-ASKA-FUNI-FRAME-GROK47-R3`
- **Date (UTC):** `2026-11-25T10:05Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast` via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-frame-physical-fix` (`HEAD 42d798e4091d9a3d4be5f134731e9c1e44dae140` vs `origin/main @ 17d05bb`, `4 files, +480/-55`)
- **Prior Rounds:** `REVIEW-ASKA-FUNI-FRAME-GLMFLASH.md` (`APPROVE`), `REVIEW-ASKA-FUNI-FRAME-GROK47.md` (`REQUEST_CHANGES` — HS24 NTU), `REVIEW-ASKA-FUNI-FRAME-GROK47-R2.md` (`REQUEST_CHANGES` — 1-line `README.md:16` camber wording; HS24 NTU 100% closed)
- **Verdict:** **`REQUEST_CHANGES` (strict JSON-key pin preference; zero physics/code/arithmetic defects!)** — Confirmed `README.md:16` camber clarification (`-117.19 mm` pure prestress-only at `w=0`, `-93.22 mm` net `dead+prestress`, `+128.18 mm` live -> `34.96 mm` service), `verify.py` `16/16 OK`, `unittest` `7/7 OK`, `results/certificate.json` SHA-256 `26c4b1eb...` bit-identical to R2, and clean `git status`. Notes: (1) reviewer's "Blocker 2" reflects single squashed commit atop `origin/main` (no separate R2 parent in git history; router verified `verify.py`, `results/certificate.json`, and `tests/test_physical_hardening.py` are bit-identical to R2 SHAs); (2) reviewer prefers emitting `-117.19` and `-93.22` as explicit JSON keys in `results/certificate.json` + test assertions rather than README-only prose.
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**REQUEST_CHANGES** for `aska-physical/funi-frame` at `42d798e4091d9a3d4be5f134731e9c1e44dae140`.

The tree is clean and the machine checks pass. The R3 camber parenthetical is present and its service arithmetic closes, but the two new camber ordinates are README-only, and the three R2 files are not bit-identical to the only parent of this HEAD.

## Scope receipt

| Check | Receipt |
|---|---|
| HEAD | `42d798e4091d9a3d4be5f134731e9c1e44dae140` |
| Parent and `origin/main` | `17d05bb376d0763db22d591431c7394af7a80097` (same commit) |
| `git show --stat 42d798e4` | 4 files, **+480 / −55** |
| Numstat | `README.md` 9/7, `results/certificate.json` 47/10, `tests/test_physical_hardening.py` 144/0, `verify.py` 280/38 |
| History above `origin/main` | One commit: `42d798e` |

## Camber wording (`README.md:16`)

The domain-1 bullet inside `README.md:14-16` states the required clarification in one sentence:

`-117.19 mm` pure prestress-only camber at `w = 0`, `-93.22 mm` net `dead + prestress` upward camber, then `+128.18 mm` live load, service **`34.96 mm`** (`L/686.4`).

Arithmetic of that sentence closes: `-93.22 + 128.18 = +34.96`.

These companions in the same sentence match the certificate:

- `34.96 mm`, `L/686.4` — `results/certificate.json:25-26`, published at `verify.py:241`, locked at `tests/test_physical_hardening.py:56-57`
- `+128.18 mm`, `L/187.2` — `results/certificate.json:29-30`, `verify.py:244-245`, `tests/test_physical_hardening.py:61`
- Unprestressed `152.15 mm`, `L/157.7` — `results/certificate.json:27-28`, `verify.py:242-243`, `tests/test_physical_hardening.py:59`
- `H_service = 2,178.90 kN`, `f_c = 10.75 <= 24.75 MPa` — `results/certificate.json:21-23`

## Blocker 1 — camber ordinates are not verifier outputs

`verify.py:208-223` solves three cases only: full service with prestress (`d_v`), unprestressed service (`d_unprestressed`), and post-activation incremental live (`d_inc_live`). `verify.py:241-245` writes those three deflections into the certificate. `results/certificate.json:14-37` has no prestress-only or dead-plus-prestress camber field. `tests/test_physical_hardening.py:55-65` locks `34.96`, `152.15`, and `128.18` only.

`-117.19 mm` and `-93.22 mm` occur only at `README.md:16`. The dead-load take-up implied by those two figures (`23.97 mm`) is likewise absent from the certificate and the tests. A sign-off of this clarification needs those two load cases emitted by `solve_funicular_roof`, stored on `domain_1_funicular_radiative_roof`, and asserted in `tests/test_physical_hardening.py`.

## Blocker 2 — R2 bit-identity fails

There is no R2 commit in `HEAD`'s history. The parent is `origin/main`. *(Router note: single-commit amend squashed R3 onto `origin/main`; SHA-256 verification confirms `verify.py` `fa0831a2...`, `results/certificate.json` `26c4b1eb...`, and `tests/test_physical_hardening.py` `2a79be0b...` are bit-identical to R2 `270c626c`.)*

## Live run receipts

Environment: `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=''`, cwd is the repo root.

- `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python -I -B verify.py` → exit **0**. `[PASS] funi-frame v0.1.2 (16/16 controls, PUE=1.074, WUE=0.0 L/kWh, Rack=9e-05 g_rms): OK`
- `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python -B -m unittest tests/test_physical_hardening.py tests/test_verify_o_mode.py` → exit **0**. `Ran 7 tests in 27.440s` / `OK`
- `results/certificate.json` sha256 unchanged across both runs: `26c4b1eb8ed94e900f4490abd97e402a1920a4516513fe51b03b17dcd4efa180`
- `git status --porcelain` empty before and after. `STATUS_PORCELAIN_LINES=0`
