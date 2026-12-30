# Brief: Verify & Ship Open Quantum Problem #6 (`OPUS-10`) to `Foundation-0/math0`

## Context
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/` contains a complete, end-to-end pure-`Init` Lean 4.37.1 disproof of Open Quantum Problem #6 (a dimension-30 non-monomial, non-shift-and-multiply nice unitary error basis with index group `(F_2^2 ⋊ C_3) × (F_5^2 ⋊ C_3)` of order 900):
- `lean/OQP6/*.lean` + `lean/OQP6.lean` (pure `import Init`, Lean 4.37.1, `lake build` RC=0, `leanchecker --fresh OQP6` RC=0 in 57s, standard axioms only),
- `verify_nonmonomial_neb.py` (stdlib-only, zero floats, zero bare `assert`s, 3x R4 byte-identical `29add7f23fe2...`),
- `bridge_mathlib/` (`Upstream.lean`, `make_upstream.py`, `run_bridge.sh` proving the two literal `ℂ` statements of `google-deepmind/formal-conjectures`'s `6.lean`),
- `OPUS10_OPEN_QUANTUM_PROB6_REPORT.md` (source reference; read it for all exact details and honest Law-4 novelty `N0` math / `N1` formalization).

Your mission:
1. **Independently Audit Everything Before Staging:**
   - Verify ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial` in code across `lean/OQP6/*.lean`, `lean/OQP6.lean`, and `bridge_mathlib/Upstream.lean`.
   - Verify ZERO float literals and ZERO bare `assert`s in `verify_nonmonomial_neb.py`.
   - Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_nonmonomial_neb.py` and confirm all RC=0, empty stderr, byte-identical stdout + SHA-256.
   - Inspect `bridge_mathlib/Upstream.lean` and compare against live `google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/6.lean` + `lean-toolchain` + open PRs) — record in the receipt whether `6.lean` still has `sorry` and what exact Lean/Mathlib toolchain version upstream uses (do NOT open any PR on `google-deepmind/formal-conjectures` yet — just report upstream readiness cleanly so we can run a dedicated SOP-23 check next!).
2. **Stage & Ship PR to `Foundation-0/math0` (`studies/open-quantum-problem-6-nonmonomial-neb/`):**
   - Stage strictly under `$HOME/.cache/pr_stage/math0_oqp6_neb/` (NEVER `/tmp`), branch `feat/open-quantum-problem-6-nonmonomial-neb` -> `main`.
   - Include:
     - `README.md` (freshly written in Raz's voice per `apros` skill — concise, honest Law-4 scope separating pure-`Init` Lean 4.37.1, supplementary Mathlib bridge, and stdlib Python; explicit `N0` math citing Klappenecker & Rötteler 2003/2005, Knill 1996, Werner 2000; clear reproduce commands),
     - `verify_nonmonomial_neb.py`,
     - `lean/` (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `OQP6.lean`, `OQP6/*.lean`, and `Axioms.lean` or `#print axioms` check script; NEVER commit `.lake/`),
     - `bridge_mathlib/` (`Upstream.lean`, `make_upstream.py`, `run_bridge.sh` — clearly documented as supplementary Mathlib bridge),
     - `SHA256SUMS` covering all study files (`sha256sum -c SHA256SUMS` all OK).
   - **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!**
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` (`0` failures, `0` warnings) on:
     1. Staged `README.md`,
     2. Staged PR body file,
     3. Re-fetched live PR body (`gh pr view <num> -R Foundation-0/math0 --json body --jq .body`).
   - ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`OPUS-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`, `EXP-Q*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names!
   - End the PR body with exact line: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Push branch and open PR on `Foundation-0/math0` (`gh pr create`).
3. **Fresh-Clone End-to-End Verification (Before Cleanup!):**
   - Clone the pushed commit to `$HOME/.cache/pr_stage/math0_oqp6_neb_verify/`.
   - Run `sha256sum -c SHA256SUMS` (all OK).
   - Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_nonmonomial_neb.py` (all RC=0, empty stderr, byte-identical SHA-256).
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"` (after verifying `MemAvailable >= 12 GiB` and GPU `< 200 MiB`):
     - Run `lake build` from source (RC=0, zero warnings),
     - Run `#print axioms` on all main theorems (standard axioms only),
     - Run `timeout 300 $HOME/.local/bin/leanchecker --fresh OQP6` (RC=0).
     - **NEVER run `leanchecker --help` or `leanchecker --version`!** (RAM-leak bug in Lean 4.37.1!)
   - Delete BOTH `$HOME/.cache/pr_stage/math0_oqp6_neb` and `$HOME/.cache/pr_stage/math0_oqp6_neb_verify` and confirm absent!

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/MATH0_OQP6_PR_RECEIPT.md` (<= 45 lines) with:
- Live PR URL, branch, commit SHA, study path,
- Theorem count, `#print axioms`, fresh-clone `lake build` + `leanchecker --fresh OQP6` RC=0 + timings,
- 3x R4 SHA-256 (local & fresh-clone), `SHA256SUMS` file count,
- `apros --dupes --strict` `0/0` status (README, staged PR, live PR),
- Upstream `google-deepmind/formal-conjectures` `6.lean` + `lean-toolchain` readiness note,
- Staging cleanup confirmation.
