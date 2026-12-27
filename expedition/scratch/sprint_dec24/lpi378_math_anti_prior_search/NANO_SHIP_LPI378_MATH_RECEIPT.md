# Nano-ship receipt: carry-free Zeckendorf duality study to Foundation-0/math0

## PR

- URL: https://github.com/Foundation-0/math0/pull/376
- Number: 376
- Branch: `study/carry-free-zeckendorf-duality` (branched from latest `origin/main`, commit `f194310`)
- Commit SHA: `6942d18080416d342f23645e35f2bfd995b20390`
- Target path: `studies/carry-free-zeckendorf-duality/` (13 files; no files outside this path touched)

## Hygiene fixes (all 3 confirmed in the shipped tree)

1. `WHY_PEEL_AND_THEOREMS.md` renamed to `PROOFS_AND_THEOREMS.md`; all references updated in `README.md` (2) and `FINDINGS.md` (4).
2. Header `## Recursive why-peel` replaced with `## Structural derivation`; `accompanying peel` replaced with `accompanying analysis`. Zero occurrences of `why-peel` / `Why-Peel` / `WHY_PEEL` remain anywhere in the tree.
3. All five internal scratch paths removed from the Law 4 novelty audit section and reworded neutrally (no internal directories, no vendor/model names). `Math0/Frontier/OEIS/A373359.lean` kept because it exists in the repo at `lean/Math0/Frontier/OEIS/A373359.lean`.

## Verification results

- `SHA256SUMS`: regenerated, 12 entries (all non-cache files, excluding itself); `sha256sum -c SHA256SUMS` exits 0 (12/12 OK). No `.lake/` or `*.olean` files included.
- Bare `assert` scan: 0 hits in all `.py` files.
- 3-mode Python parity on `verify_exact_oracle.py --check`: `-I -B`, `-I -O -B`, `-I -B -W error` all exit 0, byte-identical output (sha256 `0740e0b7cf858e80ad673a07297d0e9cea1f530f006e6e37fa9fdcc7c9fc8b12`), identical to sealed `results.json`.
- Forbidden-string grep across the whole `studies/carry-free-zeckendorf-duality/` tree: 0 hits for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `why-peel`, `WHY_PEEL`, `opus`, `astra`, `claude`, `codex`, `gemini`, `mistral`, and U+2014 em-dashes.

## Apros gate results

Note: the gate script is not at `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py` (that path does not exist); the actual script at `$HOME/Projects/expedition/scripts/verify_apros_gate.py` was used, as referenced by the apros skill itself.

- Local, `README.md`: exit 0, 0 failures, 0 warnings.
- Local, `FINDINGS.md`: exit 0, 0 failures, 3 A8 paragraph-length warnings (style only).
- Local, `PROOFS_AND_THEOREMS.md`: exit 0, 0 failures, 22 A8 paragraph-length warnings (style only).
- Local, PR body `/tmp/pr_body_zeckendorf.md` with `--dupes --strict`: exit 0, 0 failures, 3 A8 warnings; zero em-dashes; footer present exactly once.
- Live, PR #376 body read back via `gh pr view --json body` with `--dupes --strict`: exit 0, 0 failures, 3 A8 warnings; body identical to the staged file (GitHub adds one trailing newline).

## CI check states (PR #376)

- Analyze (actions): pass (38s)
- Analyze (python): pass (1m14s)
- CodeQL: pass (2s)

## Cleanup

- `/tmp/ship_lpi378_math` deleted after push and verification.
- `/tmp/pr_body_zeckendorf.md`, `/tmp/live_pr_body_zeckendorf.md` and oracle temp files deleted.
