# OPUS56_V39 report: combinatorial games, nimbers, Wythoff, dyadics, infinitesimals

**Status:** complete and sealed in `deliverable/`. Nothing committed, pushed or opened as a PR.

| Check (run on a clean copy of the sealed files) | Result |
| --- | --- |
| `lake build --wfail` (Lean 4.37.1, `Init` only, no packages) | exit 0, 0 warnings, 13 s |
| `leanchecker --fresh -v CombinatorialGames` | exit 0, about 60 s |
| `#print axioms` on every public theorem | **422 theorems, 0 forbidden** (30 axiom-free; 400 written as `theorem`, 22 generated from structures and similar) |
| Axiom scan of all 1563 constants | only `propext`, `Classical.choice`, `Quot.sound` |
| Stored certificates | 104: 63 accepted, 28 tampered, 13 malformed |
| Random mutants, Lean kernel against Python | **720 of 720 agree, fault code included**; 657 refused, 63 still true; all 26 codes occur |
| Three Python modes | exit 0, identical stdout, `982b883ea6dd0c2231c7d36f22e03d45ff1e24a39f48ed30d2cb22a0f772e7b1` |
| Negative controls | 6 of 6 false Lean claims refused; 6 of 6 tampered packages fail in Python |
| AST scan of the verifier | 0 floats, 0 asserts, 0 true divisions, 0 shadowed loop variables |
| Prose gate `--dupes --strict` | README 0/0, FINDINGS 0/0 |
| `SHA256SUMS` | 22 entries, verifies, digest `0b1f8b763d80bbf213d827c143d29217bd04d6dbca027cc2f1f27d75a8ff4f6e` |
| Hygiene | no `.lake/`, `__pycache__`, home paths, internal IDs, vendor names or em dashes |

## Pillars: all proved, no size limits unless stated

1. Sprague-Grundy in full, uniqueness of the heap, Bouton with a computed winning move.
2. All field laws of the nim product on every natural number, from the mex definition. `F ⊗ F = F ⊕ F/2` for all `k`. Exact classification: the block below `2^m` is closed iff `m = 0` or `m` is a power of two; `{0..n-1}` is a field iff `n = 2^(2^k)`.
3. Exact periods for `{1..k}`, `{1,3,4}`, `{2,5}`, `{1,3,6}`, and `{2,4,7}` (preperiod 8). Beatty partition, `a_n = beattyPhi n`, Wythoff's theorem, explicit reply move.
4. Order and group laws, dyadic embedding (order and sum), simplicity, number avoidance, star, up and all its multiples, switches. Every all-small game is below every `1/2^n`.
5. `check_sound`: every accepted certificate, of all eight kinds, implies its statement about games.

## Two brief items were false as written and are corrected

- **`-x < ±x < x` is false.** `±x` is fuzzy with both endpoints. Proved instead: `±x ∥ y` iff `-x ≤ y ≤ x`, and `±x < y` iff `x < y` (`switch_fuzzy_iff`, `switch_not_strictly_between`).
- **`a² - an - n² < 0` has no solution at `n = 0`.** The definition uses `≤`; the strict form is proved for `n > 0`.

## Honest limits

- The mathematics is classical. No literature search was made; attributions are from memory.
- Soundness of the checker is proved, completeness is not. Parity covers the 824 listed rows only.
- Number avoidance is stated for Left and for dyadic numbers; switches for dyadic `x`.
- Lean generates `_unsafe_rec` helpers when it compiles recursive definitions. No theorem depends on them.
- `Checker.lean` was split from `Certificates.lean` so the parity data builds in parallel.
