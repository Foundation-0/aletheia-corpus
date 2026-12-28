# OPUS56_V43 report: Turán, C4-free graphs, Ramsey, Schur, Erdős-Ko-Rado

**Status:** complete and sealed in `deliverable/`. Nothing committed, pushed or opened as a PR.

| Check (run on a clean copy of the sealed files) | Result |
| --- | --- |
| `lake build --wfail` (Lean 4.37.1, `Init` only, no packages) | exit 0, 0 warnings, 10 s |
| `leanchecker --fresh -v ExtremalRamsey` | exit 0, 54 s |
| Axiom audit (`AxiomAudit.lean`, fails on any violation) | **324 public theorems, 33 axiom-free, 0 forbidden** |
| Axiom scan of all 1562 constants | only `propext`, `Classical.choice`, `Quot.sound` |
| Stored certificates | 174: 126 accepted, 48 tampered and refused with the expected code |
| Random mutants, Lean kernel against Python | **1200 of 1200 agree, fault code included** (1023 refused, 177 still true) |
| All compared rows | 1374 of 1374 agree; all 30 fault codes occur among the mutants and among the tampered certificates |
| Three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) | exit 0, identical stdout, `e8c46547de4e5bfbc7ab139978a74df269d1d6901a03db769475c443846ae574` |
| Negative controls | 10 of 10 false Lean claims refused; 8 of 8 tampered packages fail in Python |
| AST scan of `src/verify.py` | 0 asserts, 0 float literals, 0 numeric true divisions, 0 shadowed loop variables, stdlib only |
| Prose gate `--dupes --strict` | README 0/0, RESULTS 0/0 |
| `SHA256SUMS` | 40 entries, verifies, digest `59a3143fe2eff8b8ddd19e28a63b93e0c7acadb62919061f29056f2ecaf15094` |
| Hygiene | no `.lake/`, `__pycache__`, `.log`, home paths, internal IDs, vendor names or em dashes |

The 324 public theorems are 316 theorems and propositional instances and 8 proof fields of structures. A further 810 theorems that Lean generates are scanned but not counted.

## Pillars

1. **Turán, all `n` and all `r ≥ 1`.** Handshaking lemma, `turan_bound`, closed form for `e(T(n,r))`, `turan_extremal`, `2 r e ≤ (r-1) n²` with the exact gap `s(r-s)`, saturation for every missing edge, Mantel with equality for every `n`. The proof is an induction on `r` with one free integer parameter.
2. **C4-free graphs.** Cherry count, integer Cauchy-Schwarz, `4e² - 2ne ≤ n²(n-1)` and the halved form over `Int`, the bipartite `K_{2,2}` version, equality for the Fano plane, Heawood graph, and windmill graphs as equality cases of the cherry count for every odd `n`. Exact `ex(n; C4)` = 4, 6, 7, 9, 11 for `n = 4..8`.
3. **Ramsey and Schur.** Erdős-Szekeres bound for all `s, t ≥ 1`, parity refinement, `R(3,3)=6`, `R(3,4)=9`, `R(3,5)=14`, `R(4,4)=18`, with no search for the upper bounds. Ramsey for `k` colours, Schur's theorem for all `k`, `S(1)=1`, `S(2)=4`, `S(3)=13`.
4. **Erdős-Ko-Rado, all `n ≥ 2k`, `k ≥ 1`.** Katona's circle lemma for every permutation, double count over all permutations, star sharpness, and an exact iff for the range of the bound.
5. **Checker.** 12 kinds, 30 typed faults, `check_sound` for all kinds. `accepted_rows_valid` applies it to every accepted row.

## Brief items that were wrong or imprecise

- **`C_5` and the Petersen graph are not extremal for `C_4`.** `ex(5; C4) = 6` (two triangles sharing a vertex), and 10 vertices allow at least 16 edges. Both graphs are proved `C_4`-free with 5 and 15 edges, as examples only.
- **The integer bound is not exact on all of `n = 4..8`.** It gives 4, 6, 8, 10, 12. The true values for 6, 7, 8 are one lower and are proved separately.
- **Differences `{±1, ±5}` mod 13 are not the quadratic non-residues.** They are the nonzero cubes: 1 and 12 are squares, 5 and 8 are not (`differences13`). The graph itself is right for `R(3,5) > 13`.
- **Differences `{±1, ±4}` mod 8 are right**, but `4 = -4`, so the graph is 3-regular.
- **The parity refinement and the plain recursion fail at `s = t = 1`** (`R(0,1) = R(1,0) = 0`, `R(1,1) = 1`). The refinement is proved for `s, t ≥ 2`, the recursion for `s + t ≥ 3`.
- **The Erdős-Ko-Rado bound does not fail for all `n < 2k`.** It fails exactly for `k < n < 2k` and holds again for `n ≤ k` (`erdos_ko_rado_iff`). For `k = 0` an intersecting family is empty.
- **"Super-saturation" is saturation.** The statement about many copies of `K_{r+1}` is different and not proved. The condition `n > r` follows from having a non-edge.
- `2 r e(T(n,r)) = (r-1) n²` holds only when `r` divides `n`.

## Honest limits

- The mathematics is classical. No literature search was made; attributions are from memory.
- Uniqueness of the extremal graphs and families is not proved.
- Three statements rest on complete searches run by the kernel, each with a proved search procedure: `ex(6; C4) ≤ 7`, `ex(8; C4) ≤ 11` (after relabelling a cubic graph) and `S(3) ≤ 13` (after fixing two colours, 325 partial colourings).
- `ex(10; C4) = 16` is not claimed; only the example with 16 edges is given.
- Soundness of the checker is proved, completeness is not. Parity covers the 1374 listed rows only, and sizes are capped at 20.
- `AxiomAudit.lean` imports `Lean` for the audit; the library itself imports nothing outside `Init`. Lean adds 4 compiled helpers, which the audit counts separately.
- `Finite.lean` reuses the counting library of the earlier study on orders and lattices, under the new namespace.
