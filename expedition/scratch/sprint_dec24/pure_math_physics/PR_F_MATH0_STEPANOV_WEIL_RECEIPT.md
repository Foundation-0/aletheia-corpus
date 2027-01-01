# PR receipt: stepanov_over_weil on Foundation-0/math0

## Publication

- PR URL: https://github.com/Foundation-0/math0/pull/624
- PR number: 624 (state: OPEN)
- Repo: Foundation-0/math0 (public), base `main`
- Branch: `feat/stepanov-over-weil-engine`
- Commit SHA: `1182ef4f6494864e4451ab3517dd2ccad581f879` (single commit, 6 files)
- PR title: "Add stepanov_over_weil: polynomial abc, Fermat for n >= 3, and Stepanov finite-field certificates in Lean 4.37.1"
- Staged folder (at publish time): `/tmp/pr_stage_math0_stepanov_weil/stepanov_over_weil/`
- Source artifacts (unmodified originals): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_stepanov_over_weil_astra/`

## Staged file SHA-256

| File | SHA-256 |
|---|---|
| `StepanovOverWeilEngine.lean` | `aac1717d5031a5414add8e9e9e74db7fa0d0b2aeec033dcd2c694dab9612b06c` |
| `verify_stepanov_over_weil.py` | `51efdb9fc73387671de8dca54a4239e96dce8802616845251679de3940798a81` |
| `verify_stepanov_over_weil_independent.py` | `57915c5547f2c9bf7954745d9d0e834b019c8c130f8ab6e3d8d586cbd8d159fe` |
| `MONOGRAPH.md` (sanitized) | `c921422d3725cc348b9ba28c0eabdb3785ccd0bc62dafb2aa704517134f732aa` |
| `README.md` | `79c6d994751fbfb01a3ccb3ea75651e35d965597dfa2d90fc18bb0039129c694` |
| `SHA256SUMS.txt` | `94fdb6edc0b15a1ab9a2cb6a94833289f727413d70e5b3914e7d27d6641ca74f` |
| `PR_BODY.md` (staging only, not committed) | `1e8c533d60e96c2fb709a414fa8333991b7b2c63bc47281652b0b9974f82001b` |

The `.lean` and both `.py` files are byte-identical to the verified originals (SHA-256 match). Only `MONOGRAPH.md` was rewritten (sanitized) and `README.md` / `PR_BODY.md` authored fresh.

## Sanitization applied to MONOGRAPH.md

Removed internal IDs (`P1 + P2 + P4`, `definition #73`, `definitions #73 and #75`), internal relative links (`../lpi476_stepanov_shtuka_skolem_motives/...`, `../herbert_bsd_zenodo_25838980/...`), the `§` character, and the `Herbert` project name. Split every paragraph over 420 characters to satisfy the A8 warning rule. The `.lean` and `.py` sources needed no edits (already clean), so no Lean re-verification was triggered by edits; re-verification was done anyway (below).

## Lean verdicts (guarded, Lean 4.37.1)

- Source SHA-256 matches `aac1717d5031...` (byte-identical to verified original).
- Guarded `lean -o` (via `host_resource_guard.py --pool lean --min-mem-gib 10 --timeout-seconds 240`): RC=0, stderr 0 bytes, zero warnings/errors. Axiom inventory: 59 declarations; 11 axiom-free (`Linear.unchangedAway`, `Curves.exact_counts`, `Curves.certificate5/7/11/13/17/19/23`, `Curves.quintic7`, `Curves.quintic11`); the remaining 48 use only `propext`, `Classical.choice`, `Quot.sound`. Single import `Std`.
- Guarded `leanchecker --fresh StepanovOverWeilEngine` (invoked directly, never `--help`): RC=0, stdout 0 bytes, stderr 0 bytes.

## R4 Python verifier verdicts

Both verifiers run from the staged folder in all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`):

- All 6 runs RC=0, stderr 0 bytes.
- All 6 stdout streams byte-identical, SHA-256 `c011f4f42066f0ec3a81187c42c847c4c24cd814b8032b6d82eb279f2581b19e` (matches the source receipt).
- AST inspection: 0 bare `assert` statements, 0 float literals, 0 complex literals in both files.
- Common output begins `PASS kernels=Q+Fp Mason=10 Fermat_degree_cases=744 block_floor=2` and ends `REJECTED Frobenius jet, bracket, coprime, count, duplicate, exponent, floor, full rank, jet, overlap, radical, trap, zero` (13 planted controls caught).

## Prose gate (apros) verdicts

`verify_apros_gate.py --dupes --strict`:

- Local `README.md`: PASS, 0 failures, 0 warnings.
- Local `MONOGRAPH.md`: PASS, 0 failures, 0 warnings.
- Local `PR_BODY.md`: PASS, 0 failures, 0 warnings.
- Live read-back body (`gh pr view 624 --json body`): PASS, 0 failures, 0 warnings; byte-identical to staged `PR_BODY.md` (SHA-256 `1e8c533d...`).

## Zero-leak hygiene sweep

`rg` across all staged files + PR body: 0 hits for local paths (`/home/`, `/Users/`, user name), internal IDs (`Wave *`, `W3A`, `Strike *`, `Scout *`, `LPI-*`, `SOP-*`, `CS-*`, `K-06`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `PR [A-F]`, lowercase `w3a`/`lpiN`/`waveN`), AI model/vendor/CLI names, em dashes (U+2014), en dashes (U+2013), curly quotes (U+2019/U+201C/U+201D), and section signs (U+00A7).

## Notes / deviations

- The automated-posting blockquote was placed at the TOP of the PR body per the task instruction; the `apros` skill default is the last line. Flagged for owner review.
- The commit message omits the usual agent co-author trailer because the task zero-leak policy forbids AI/vendor names in the commit message; the PR body still carries the "Automated posting by agentic team with human oversight" disclosure.
- Staging directory `/tmp/pr_stage_math0_stepanov_weil` removed after receipt written.
