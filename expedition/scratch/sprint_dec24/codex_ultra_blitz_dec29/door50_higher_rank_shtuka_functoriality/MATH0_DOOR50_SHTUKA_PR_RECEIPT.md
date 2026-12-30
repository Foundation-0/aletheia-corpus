# MATH0 Door 50 Shtuka PR Receipt

## PR Details

- **PR URL:** https://github.com/Foundation-0/math0/pull/463
- **Branch:** `feat/higher-rank-shtuka-integral-functoriality`
- **Base:** `main`
- **Commit SHA:** `b481adc7486c71858ae7f9dc415de5e4c9f29844`
- **Study directory:** `studies/higher-rank-shtuka-integral-functoriality/`

## Lean Build & Verification

- **Toolchain:** `leanprover/lean4:v4.37.1`
- **Import:** `import Init` only (zero Mathlib, zero external dependencies)
- **Theorem count:** 140
- **`lake build`:** exit 0, zero warnings (guarded via `host_resource_guard.py --exec --pool lean`)
- **`leanchecker --fresh HigherRankShtukaComparison`:** exit 0 (full kernel re-elaboration via `lake env`)
- **Axiom audit:** 133 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`; 7 theorems depend on zero axioms. Zero custom axioms.
- **Purity check:** zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`

## Repairs (3 total)

1. `if_pos h` -> `ite_eq_left h` (Lean 4.37.1 deprecation, line 893)
2. `if_neg h` -> `ite_eq_right h` (Lean 4.37.1 deprecation, line 894)
3. Added `omit [CommRing R] in` before `flip_inverse` (unused section variable, line 968)

## R4 3-Mode Verification

| Mode | Exit | Stdout SHA-256 |
|---|---|---|
| `python3 -I -B verify_higher_rank_shtuka.py` | 0 | `c09d049b5c7aeda9eeba16a1d72c8fe3d57de36ebeaf6f55bf89e5bc556a429b` |
| `python3 -I -O -B verify_higher_rank_shtuka.py` | 0 | `c09d049b5c7aeda9eeba16a1d72c8fe3d57de36ebeaf6f55bf89e5bc556a429b` |
| `python3 -I -B -W error verify_higher_rank_shtuka.py` | 0 | `c09d049b5c7aeda9eeba16a1d72c8fe3d57de36ebeaf6f55bf89e5bc556a429b` |

All 3 modes byte-identical stdout (652 bytes). Saved to `R4.txt`.

## SHA256SUMS

`sha256sum -c SHA256SUMS` exit 0, all 10 files OK. Covers all committed files excluding `.lake/` and `SHA256SUMS` itself.

## Scrub Verification

Zero occurrences of: `Door 50`, `door50`, `Door50`, `Door 34`, `door34`, `D34`, `LPI-`, `SOP-`, `SOP27`, `OPUS`, `CS-[0-9]`, `Track S`, `KG-`, `[REDACTED_SECRET:unix_home_path]`, `uncompiled`, and all model/vendor/CLI names across `README.md`, `REPORT.md`, `HigherRankShtukaComparison.lean`, `verify_higher_rank_shtuka.py`, `certificates.json`, `PR_BODY.md`, `PR_TITLE.md`.

Namespace renamed: `Door50.*` -> `HigherRankShtuka.*` throughout the Lean file.

Reference: `Foundation-0/math0#456` used instead of `Door 34`/`D34`.

## Apros Gate

`verify_apros_gate.py --dupes --strict` on PR title, staged PR body, live re-fetched PR body, `README.md`, and `REPORT.md`:

- **Staged files:** exit 0, 0 failures
- **Live re-fetched PR title + body:** exit 0, 0 failures
- **A8 warnings:** 57 (all from `REPORT.md` dense mathematical paragraphs; A8 is "always a warning, never a failure" per gate design)

## Staging Cleanup

`$HOME/.cache/pr_stage/math0-door50` deleted after live PR verification. Confirmed removed.

## Files Committed (11)

| File | SHA-256 |
|---|---|
| `.gitignore` | `c75666b5df7a332bb2c9d839e7872a51eb4f8d2ab905e41f8f9f0e28f811562d` |
| `HigherRankShtukaComparison.lean` | `62b8885af2fc544979d452921e2d04d8bf74c791995e874a0a21d6304bbb63a4` |
| `R4.txt` | `bb50e052d7ae8416cf31ec4d0afeea8bf389d9ee49255e2d610e1c7ab42da7e9` |
| `README.md` | `f6f0f8a6aa442aeaa63b681a09a05941cec325436a8688790c191efb7ae1c7ec` |
| `REPORT.md` | `a329636975a52e6c160658094a237cc40e0ba36fb2c5b9e14d3f80f19138b8aa` |
| `SHA256SUMS` | (self-excluded) |
| `certificates.json` | `1b6fdc68ec00c51b713e66b0b965be71aed68b37eba41614c930ec64b434afa3` |
| `lake-manifest.json` | `22fdee51c05194fd393b45527c3e1cf6b29685c283c4c84319bee8fc35eec254` |
| `lakefile.toml` | `8f8bae6648e729d1f188c961a062912168f7cfae6e61b4460c55cb0d50460da0` |
| `lean-toolchain` | `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205` |
| `verify_higher_rank_shtuka.py` | `097082eac36e74e52d64aa5ba533a4995579d3cbf7a59896ea6cc3014422b064` |
