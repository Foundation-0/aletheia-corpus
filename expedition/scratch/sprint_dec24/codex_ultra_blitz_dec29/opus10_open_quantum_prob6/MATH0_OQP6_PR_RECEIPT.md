# PR Receipt: `Foundation-0/math0#496` — Open Quantum Problem #6 (Non-Monomial Nice Error Basis in Dimension 30)

- **PR URL:** https://github.com/Foundation-0/math0/pull/496
- **Branch:** `feat/open-quantum-problem-6-nonmonomial-neb`
- **Commit SHA:** `432feb98de737ce7744cfa7e1dce9b2c63489000`
- **Study Path:** `studies/open-quantum-problem-6-nonmonomial-neb/`
- **State:** `OPEN` (PR #112 of wave)
- **Verified At:** `2026-12-30T02:37Z`

## Verification Summary (Fresh Clone)
- **SHA256SUMS:** `10/10 OK` (`README.md`, `verify_nonmonomial_neb.py`, `lean/OQP6.lean`, `lean/OQP6/{Group900,Matrix,Model,NoSubgroup,Sanity,ShiftMultiply,Sum}.lean`)
- **3× R4 Exact Python Verifier (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - Byte-identical stdout SHA-256: `29add7f23fe20d1206ffee5ac720cc985b426e78102033b5a692068072668e15`
  - Stderr across all 3 runs: `0 B`
- **Pure-`Init` Lean 4.37.1 (`lean/OQP6`):**
  - Fresh-clone `lake build`: `RC=0` (`33s`, 0 warnings)
  - Fresh-clone `lake env "$HOME/.local/bin/leanchecker" --fresh OQP6`: `RC=0` (`78s`, standard axioms only)
- **External Writing (`apros --dupes --strict`):**
  - `README.md`: `PASS (0 failure(s), 0 warning(s))`
  - Re-fetched live PR `#496` body: `PASS (0 failure(s), 0 warning(s))`
- **Staging Cleanup:** Removed `$HOME/.cache/pr_stage/math0_oqp6_neb` and `$HOME/.cache/pr_stage/math0_oqp6_neb_verify`.
- **Novelty Accounting (Law 4):** `N0` mathematical result (Klappenecker–Rötteler 2003/2005); `N1` independent pure-`Init` Lean 4.37.1 formalization + `bridge_mathlib/Upstream.lean` targeting `google-deepmind/formal-conjectures#11887` (`6.lean`).
