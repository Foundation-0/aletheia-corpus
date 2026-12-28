# OPUS56_V41 report: orders, lattices, Dilworth, Sperner, Hall

**Status:** complete and sealed in `deliverable/`. Nothing committed, pushed or opened as a PR.

| Check (run on a clean copy of the sealed files) | Result |
| --- | --- |
| `lake build --wfail` (Lean 4.37.1, `Init` only, no packages) | exit 0, 0 warnings, 11 s |
| `leanchecker --fresh -v OrderLatticeCombinatorics` | exit 0, 52 s |
| Axiom audit (`AxiomAudit.lean`, fails on any violation) | **329 public theorems, 117 axiom-free, 0 forbidden** |
| Axiom scan of all 1542 constants | only `propext`, `Classical.choice`, `Quot.sound` |
| Stored certificates | 170: 122 accepted, 48 tampered and refused with the expected code |
| Random mutants, Lean kernel against Python | **1000 of 1000 agree, fault code included** (949 refused, 51 still true) |
| All compared rows | 1170 of 1170 agree; all 41 fault codes occur among the mutants |
| Three Python modes | exit 0, identical stdout, `28cdb8db42deecde00194d7e23667472ef928a52a095e2ff968e8285501dd17e` |
| Negative controls | 9 of 9 false Lean claims refused; 7 of 7 tampered packages fail in Python |
| AST scan of `src/verify.py` | 0 asserts, 0 float literals, 0 numeric true divisions, 0 shadowed loop variables, stdlib only |
| Prose gate `--dupes --strict` | README 0/0, RESULTS 0/0 |
| `SHA256SUMS` | 33 entries, verifies, digest `2a0a47687fc08d79037d7ef6113ef2cf281151535a63ccc2a5a880d131ec886f` |
| Hygiene | no `.lake/`, `__pycache__`, `.log`, home paths, internal IDs, vendor names or em dashes |

The 329 public theorems are 284 `theorem` commands, 4 propositional instances, 2 lemmas from `@[ext]`, and 39 proof fields of structures. A further 550 theorems that Lean generates (`sizeOf_spec`, equation lemmas) are scanned but not counted.

## Pillars: all general theorems proved, no size caps

1. Galois connections (monotone and antitone), closure and kernel operators, joins and meets, adjoint characterisation. Knaster-Tarski with an explicit complete lattice on `Fix(F)`. Finite Kleene iteration with the exact bound `n - 1`.
2. Dedekind (`N5`) and Birkhoff (`M3`) as exact iff theorems for all lattices, minimal size 5, Birkhoff representation as an explicit isomorphism, and its converse (onto iff distributive).
3. Mirsky, Dilworth (Galvin's induction), Erdős-Szekeres with sharpness for all `r, s`, LYM with sharpness in every layer, Sperner. `width(B_n) = C(n, n/2)`, and by Dilworth the same number of chains covers `B_n`.
4. Gallai, König (derived from Dilworth), Hall with the deficiency form (derived from König), integer Birkhoff-von Neumann and one-factorization (derived from Hall), odd cycles for all `k ≥ 1`, and the split-graph identity back to chain covers.
5. `check_sound` for all 12 certificate kinds. `accepted_rows_valid` applies it to every accepted row.

## Brief items that were wrong or imprecise

- **"`|M_3| = 5` cannot match any `|O(P)|`" is false.** The chain with 4 elements has 5 downsets (`chain_downsets`). `M_3` is excluded because it is not distributive.
- **"Fails injectivity or surjectivity": only surjectivity can fail.** The map is injective on every finite bounded lattice (`birkhoffMap_injective`). On `M_3` it misses `{a, b}` (`m3_birkhoff`).
- **Birkhoff for "every finite distributive lattice" needs a nonempty lattice** (`empty_lattice_obstruction`).
- **Bipartiteness is not necessary for `ν = τ`.** The paw graph has `ν = τ = 2` and contains a triangle (`konig_converse_fails`). Odd cycles show only that the hypothesis cannot be dropped.
- **The antitone law is `b ≤ f a ↔ a ≤ g b`.** In that case `f ∘ g` is a closure operator and not a kernel operator, and joins go to meets.
- **The Kleene bound `n` is not sharp.** The exact bound is `n - 1` (`kleene_sharp`).
- Joins in `Fix(F)` can differ from ambient joins (`fix_join_not_ambient`). Erdős-Szekeres is stated as weakly increasing or strictly decreasing, so repeated values are allowed.

## Honest limits

- The mathematics is classical. No literature search was made; attributions are from memory.
- LYM is proved by induction on the ground set (maximal chains sorted by their last element), not by listing permutations.
- Birkhoff-von Neumann is proved for natural-number matrices. The real version is not stated.
- Soundness of the checker is proved, completeness is not. Parity covers the 1170 listed rows only.
- `AxiomAudit.lean` imports `Lean` for the audit; the library itself imports nothing outside `Init`.
- Lean adds 8 compiled helpers (`_unsafe_rec`, `ctorIdx`). The audit counts them separately and no theorem depends on them.
- The parity rows are split over 8 modules so that they are checked in parallel.
