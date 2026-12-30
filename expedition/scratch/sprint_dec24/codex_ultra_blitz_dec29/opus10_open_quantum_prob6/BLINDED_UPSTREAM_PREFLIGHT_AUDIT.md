# Blinded Audit & Upstream Pre-Flight — OQP Problem 6 (`#11887`)
**Verdict: `BLOCKED_CLA_OR_POLICY`** — technical audit is a clean PASS (zero smuggling, zero
vacuity, exact statement match, no competing PR, no bridge toolchain drift); the block is purely
procedural: Google CLA unconfirmed + upstream policy forbids inlining the long proof
(`@[formal_proof]` + Palomar mechanism required).
## 1. Live upstream state (read-only)
- `google-deepmind/formal-conjectures`, `main` SHA `afa871bc41c37d66121cea679f4e2c3553ac5e7a`;
  `lean-toolchain` `leanprover/lean4:v4.36.0`; `lakefile.toml` pins mathlib/TauCeti `v4.36.0`.
- LICENSE Apache-2.0; CONTRIBUTING.md requires **Google CLA**. **No PR template** (404).
- PR `#11887` (user `raidwaleed`) **MERGED** 2026-12-30T00:48:15Z (merge `bfbcc53b92…`); added
  target file `FormalConjectures/OpenQuantumProblems/6.lean` (518 lines) with both target
  theorems still `sorry`, already tagged `@[category research solved, AMS 20 81 94]`.
- Commits touching `6.lean` on main: exactly one (the #11887 merge). Open-PR search
  (`6.lean OR NiceErrorBasis OR 11887 OR nonmonomial`): **zero open PRs on problem 6**.
## 2. Statement-match & drift audit
- `Upstream.lean` is **byte-identical** to `make_upstream.py` applied to live `main` `6.lean`
  (empty diff; 20 category tags stripped, header swapped, `LatinSquare` inlined, sorries cut).
- `Bridge.lean`'s two theorem signatures are **textually identical** to the upstream `sorry`
  statements (same names, namespace `OpenQuantumProblem6`, binders; `¬ ∀` form, no `answer(...)`).
- Bridge receipt: both theorems proved under **Lean 4.36.0 + Mathlib** (matches upstream pin),
  axioms `[propext, Classical.choice, Quot.sound]` only — no `sorryAx`. Caveat: the pure-`Init`
  `lean/` tree pins `v4.37.1`; re-verify under `v4.36.0` if referenced.
## 3. Smuggling / vacuity / hygiene audit
- Grep over all candidate files: **no** `sorry`, `admit`, `axiom` decls, `native_decide`,
  `ofReduceBool`, `implemented_by`, `unsafe`. Only hits: doc comments, `#print axioms`,
  `Classical.axiomOfChoice` (standard), `make_upstream.py`'s own validation logic.
- Faithful & non-vacuous: witness `d=30`, `G=OQP6.G900` (|G|=900=30²), `U=OQP6.U30 roots`;
  discharges `IsNiceErrorBasis` + `¬ IsMonomialBasis`, then derives the `¬ ∀` negative answer
  via `isMonomialBasis_of_isNiceErrorBasis_of_isShiftAndMultiplyBasis`.
- Hygiene: zero host paths; upstream-style header; attribution accurate (Klappenecker–Rötteler,
  arXiv:quant-ph/0301078 (2003) / IEEE Trans. IT 51 (2005)).
- `verify_nonmonomial_neb.py`, 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, CPU-only):
  **RC=0, 0-byte stderr, byte-identical stdout** (md5 `2d18fa55…`, verdict `PASS`). Stdlib-only,
  zero floats, zero bare `assert` (`-O`-safe); independent rebuild mod Φ₆₀; positive controls
  (Weyl–Heisenberg d=2,3,5; A₄×C₃; A₄×A₄) and 5 tampering controls all correct.
## 4. Repair steps before opening the upstream PR
1. **CLA**: confirm signed Google CLA — CI blocks otherwise.
2. **No inline proof** (CONTRIBUTING: >25–50 lines not allowed). Keep the `sorry`s; add
   `@[formal_proof using lean4 at "<url>"]` → hosted proof (`Foundation-0/math0#496`,
   commit `432feb98…`) **plus a Palomar entry link** (required for `research solved` +
   `formal_proof`); submit the Palomar entry and wait for acceptance first.
3. Re-verify under exact upstream pins (`v4.36.0`) if the pure-`Init` tree (4.37.1) is referenced;
   open a planning issue and link the PR to it (no PR template exists).

No competing PR, no signature drift, no audit failures — technically ready once items 1–2 clear.
