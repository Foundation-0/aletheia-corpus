# Extremal graphs, Ramsey numbers and intersecting families

This package proves classical theorems of extremal combinatorics in Lean 4. They answer one kind of question: how large can a graph, a colouring or a family of sets be before a given pattern must appear? It uses only the Lean core library, with no other packages.

A separate Python program checks the same certificates and recomputes small cases. It uses integers only.

## What is proved

| Statement | Scope | Lean name |
|---|---|---|
| Degrees sum to twice the number of edges | all finite graphs | `Graph.handshake` |
| A graph without triangles has at most `n² / 4` edges, and this is attained (Mantel) | every `n` | `Graph.mantel_extremal` |
| The Turán graph `T(n, r)` has the most edges among graphs without `K_{r+1}` | every `n`, every `r ≥ 1` | `Graph.turan_extremal` |
| Every edge added to `T(n, r)` creates a `K_{r+1}` | every `n`, every `r ≥ 1` | `Graph.turan_saturated` |
| Without a four-cycle, `4 e² - 2 n e ≤ n² (n - 1)` | all finite graphs | `Graph.kst_int` |
| The same count for tables of `m` lines and `n` points | all finite tables | `kst_bipartite_count`, `kst_bipartite_int` |
| The Fano plane attains the count: `7 · 3 = 21 = C(7, 2)` | | `fano_sharp`, `fano_extremal` |
| The most edges without a four-cycle on 4, 5, 6, 7, 8 vertices: 4, 6, 7, 9, 11 | | `Graph.ex_c4_small` |
| `C(s + t - 2, s - 1)` vertices force `K_s` or `t` independent vertices | every `s, t ≥ 1` | `erdos_szekeres` |
| `R(3, 3) = 6`, `R(3, 4) = 9`, `R(3, 5) = 14`, `R(4, 4) = 18` | | `ramsey_3_3` to `ramsey_4_4` |
| Every colouring of a long enough list `1, …, N` has `x + y = z` in one colour (Schur) | any number of colours | `schur` |
| `S(1) = 1`, `S(2) = 4`, `S(3) = 13` | | `schur_1`, `schur_2`, `schur_3` |
| At most `k` arcs of length `k` on a cycle belong to an intersecting family (Katona) | `n ≥ 2k`, every cyclic order | `katona` |
| The largest intersecting family of `k`-subsets has `C(n - 1, k - 1)` members (Erdős, Ko, Rado) | `k ≥ 1`, `n ≥ 2k` | `erdos_ko_rado_extremal` |
| The bound `C(n - 1, k - 1)` fails exactly for `k < n < 2k` | every `k ≥ 1` | `erdos_ko_rado_iff` |

All names live in the namespace `ExtremalRamsey`. `RESULTS.md` has the statements in detail, the claims that are false in their usual short form, and the limits.

The four Ramsey upper bounds need no search. They follow from the general recursion, and `R(3, 4) ≤ 9` also uses the fact that a graph has an even number of vertices of odd degree.

## Certificates

A certificate is a small table of numbers that makes a claim, for example a graph on 17 vertices with neither `K_4` nor four independent vertices. There are 12 kinds. The checker accepts a certificate or names one of 30 faults. The theorem `check_sound` turns every accepted certificate into a true statement about graphs, colourings or families.

The checker exists twice, in Lean and in Python. They were compared on 174 stored certificates and 1200 random changes of them. Every verdict and every fault code agrees, and the Lean kernel confirms this in the theorem `parity`.

## Reproduce

You need the Lean version named in `lean-toolchain`, the program `leanchecker`, and Python 3.10 or later.

```sh
lake build --wfail
lake env leanchecker --fresh -v ExtremalRamsey
lake env lean NegativeControls.lean
lake env lean AxiomAudit.lean | diff - axiom_audit.txt
lake env lean PrintVerdicts.lean | diff - lean_verdicts.txt
python3 -I -B src/verify.py | diff - verifier_receipt.txt
sha256sum -c SHA256SUMS
```

The build takes about 10 seconds on a desktop machine, `leanchecker` about a minute, and the Python program less than a second. A run without output from `NegativeControls.lean` means that Lean refused all ten false claims in it.

## Files

| Path | Content |
|---|---|
| `ExtremalRamsey/Finite.lean`, `Counting.lean` | counting subsets, finite sums, binomial coefficients, integer Cauchy-Schwarz |
| `ExtremalRamsey/Graph.lean` | graphs, degrees, cliques, independent sets |
| `ExtremalRamsey/Turan.lean` | Mantel, Turán, saturation |
| `ExtremalRamsey/Search.lean`, `RowSearch.lean`, `RowSearch6.lean`, `RowSearch8.lean` | searches run by the kernel, with their correctness proofs |
| `ExtremalRamsey/FourCycle.lean`, `FourCycleSmall.lean` | graphs without four-cycles, the Fano plane, small exact values |
| `ExtremalRamsey/Ramsey.lean`, `Schur.lean` | Ramsey's theorem, exact values, several colours, Schur's theorem |
| `ExtremalRamsey/ErdosKoRado.lean` | cyclic orders, Katona's lemma, intersecting families |
| `ExtremalRamsey/Checker.lean`, `Soundness.lean` | the checker, and the proof that it is sound |
| `ExtremalRamsey/ParityData.lean`, `Parity/` | the 1374 compared rows |
| `AxiomAudit.lean`, `axiom_audit.txt` | axioms used by each of the 324 public theorems |
| `NegativeControls.lean` | false claims that Lean must refuse |
| `src/verify.py`, `verifier_receipt.txt` | the Python verifier and its output |
| `certificates.json`, `mutants.json`, `lean_verdicts.txt` | certificates, changed certificates, verdicts printed by Lean |
