# Mission: Blinded Cross-Family Audit & Upstream Contribution Pre-Flight for `google-deepmind/formal-conjectures` Problem 6 (`#11887`)

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), low RAM, zero GPU, zero `lake build` / `leanchecker` runs, and READ-ONLY on GitHub (do NOT fork, push, comment, or open any PR yet!).

## Blinded Audit Input Files
Inspect the candidate formalization files located at:
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/bridge_mathlib/Upstream.lean`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/bridge_mathlib/Bridge.lean`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/bridge_mathlib/make_upstream.py`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/bridge_mathlib/run_bridge.sh`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/verify_nonmonomial_neb.py`

## Part 1 — Live Upstream Pre-Flight (`google-deepmind/formal-conjectures`, READ-ONLY)
1. Query `gh api repos/google-deepmind/formal-conjectures` and inspect:
   - `CONTRIBUTING.md`, `LICENSE`, CLA requirements (e.g., Google CLA check!), PR template (`.github/PULL_REQUEST_TEMPLATE*`)
   - Exact current `lean-toolchain` and `lakefile.toml` / `lakefile.lean` on `main`
   - Current state of issue/PR `#11887` AND search all open/closed PRs touching `OpenQuantumProblems` / `6.lean` / `nonmonomial` / `NiceErrorBasis` (`gh pr list -R google-deepmind/formal-conjectures --state all --search "6.lean OR NiceErrorBasis OR 11887" --limit 20`)
   - Exact current contents of the target file on `google-deepmind/formal-conjectures` `main` (e.g., `FormalConjectures/OpenQuantumProblems/6.lean` or wherever `#11887` lives!).
2. Verify whether the candidate `Upstream.lean` statement signature, imports, namespace, theorem name, attributes (`@[category research solved]`, etc.), and Lean/Mathlib version match the live upstream target file on `main` WITHOUT any breaking drift or competing merged/open PR!

## Part 2 — Blinded Mathematical & Hygiene Audit (Zero Smuggling, Zero Vacuity)
Inspect `Upstream.lean`, `Bridge.lean`, and `verify_nonmonomial_neb.py` line by line:
1. Check for ANY `sorry`, `admit`, `axiom`, `native_decide`, `Lean.ofReduceBool`, `implemented_by`, or suspicious coercions/vacuous definitions.
2. Verify the mathematical faithfulness of the bridge: does the proved theorem actually discharge the exact upstream conjecture statement (non-monomial nice error basis in dimension 30 — Klappenecker–Rötteler 2003/2005, answering `exists` / `answer(...)` accurately with zero definitional mismatch)?
3. Check hygiene: zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero internal labels, clean formatting matching upstream style, accurate historical attribution (Klappenecker–Rötteler 2003/2005).
4. Check `verify_nonmonomial_neb.py` in all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, 0-byte stderr, byte-identical output).

## Part 3 — Deliverable
Write a crisp audit report (`<= 45` lines) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/BLINDED_UPSTREAM_PREFLIGHT_AUDIT.md`
stating:
- Clear Verdict: `PASS_READY_TO_STAGE_PR` vs `BLOCKED_COMPETING_PR` vs `BLOCKED_TOOLCHAIN_OR_SIGNATURE_DRIFT` vs `BLOCKED_CLA_OR_POLICY` vs `FAIL_AUDIT`
- Exact upstream repo state (`main` SHA, `lean-toolchain`, target file path, live PRs touching problem 6, CLA/CONTRIBUTING requirements)
- Exact statement-match & axiom/vacuity audit findings
- Exact diff or repair steps (if any) needed before opening the upstream PR.
