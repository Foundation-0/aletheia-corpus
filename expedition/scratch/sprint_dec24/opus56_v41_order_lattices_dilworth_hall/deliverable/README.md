# Finite orders, lattices and matchings

This package proves the classical theorems about finite ordered sets, lattices, set families and matchings in Lean 4. It uses only the Lean core library, with no other packages. The theorems hold for all finite sizes. Where a hypothesis matters, there is a smallest example that shows what goes wrong without it.

A separate Python program checks the same certificates and recomputes small cases. It uses integers and fractions only.

## What is proved

| Statement | Scope | Lean name |
|---|---|---|
| Adjoint pairs of maps give closure operators; left adjoints keep joins and right adjoints keep meets | all posets | `GaloisConnection.closure`, `GaloisConnection.isLUB_image` |
| The fixed points of a monotone map form a complete lattice | all complete lattices | `knaster_tarski`, `fixLattice` |
| Iteration from the least element reaches the least fixed point in at most `n - 1` steps | posets with `n` elements | `kleene_finite`, `kleene_sharp` |
| A lattice is distributive exactly when it contains neither the pentagon nor the diamond | all lattices | `distributive_iff_no_n5_m3` |
| Five is the smallest size of a lattice that is not distributive, or not modular | all finite lattices | `minimal_obstruction_size` |
| A finite distributive lattice is the lattice of downsets of its join-irreducible elements | all finite bounded lattices | `birkhoffIso` |
| Fewest antichains in a cover = size of a longest chain (Mirsky) | all finite posets | `mirsky` |
| Fewest chains in a cover = size of a largest antichain (Dilworth) | all finite posets | `dilworth` |
| More than `r s` terms contain a monotone subsequence of length `r + 1` or `s + 1` | all sequences in a total order | `erdos_szekeres` |
| The LYM inequality, and Sperner's bound with equality in the middle layer | all finite sets | `lym`, `width_boolean` |
| Largest matching = smallest vertex cover (König) | all finite bipartite graphs | `konig` |
| Hall's theorem, and its form with a deficiency | all finite bipartite graphs | `hall`, `hall_deficiency` |
| A matrix of natural numbers with all row and column sums `k` is a sum of `k` permutation matrices | all finite square matrices | `birkhoff_von_neumann` |
| The cycle with `2k + 1` vertices has matching number `k` and cover number `k + 1` | every `k ≥ 1` | `odd_cycle` |

All names live in the namespace `OrderLatticeCombinatorics`. `RESULTS.md` has the statements in detail, the claims that turned out to be false in their usual short form, and the limits.

The theorems depend on each other. Dilworth's theorem gives König's theorem, König's theorem gives Hall's theorem, and Hall's theorem gives the split into permutation matrices. `chainCover_add_matching` goes back from matchings to chains.

## Certificates

A certificate is a small table of numbers that makes a claim, for example a chain and a cover by antichains of the same size. There are 12 kinds. The checker accepts a certificate or names one of 41 faults. The theorem `check_sound` turns every accepted certificate into a true statement about orders, lattices, families or graphs.

The checker exists twice, in Lean and in Python. They were compared on 170 stored certificates and 1000 random changes of them. Every verdict and every fault code agrees, and the Lean kernel confirms this in the theorem `parity`.

## Reproduce

You need the Lean version named in `lean-toolchain` and Python 3.10 or later.

```sh
lake build --wfail
lake env leanchecker --fresh -v OrderLatticeCombinatorics
lake env lean NegativeControls.lean
lake env lean AxiomAudit.lean | diff - axiom_audit.txt
lake env lean PrintVerdicts.lean | diff - lean_verdicts.txt
python3 -I -B src/verify.py | diff - verifier_receipt.txt
sha256sum -c SHA256SUMS
```

The build takes about 15 seconds on a desktop machine, `leanchecker` about a minute, and the Python program less than a second. A run without output from `NegativeControls.lean` means that Lean refused all nine false claims in it.

## Files

| Path | Content |
|---|---|
| `OrderLatticeCombinatorics/Finite.lean` | counting subsets, finite sums, greatest and least values |
| `OrderLatticeCombinatorics/Order.lean` | posets, adjoint pairs, fixed points |
| `OrderLatticeCombinatorics/Lattice.lean` | modular and distributive lattices, Birkhoff's theorem |
| `OrderLatticeCombinatorics/Chains.lean` | Mirsky, Dilworth, Erdős-Szekeres |
| `OrderLatticeCombinatorics/Sperner.lean` | LYM, Sperner, the lattice of all subsets |
| `OrderLatticeCombinatorics/Matching.lean` | König, Hall, regular graphs, odd cycles |
| `OrderLatticeCombinatorics/Checker.lean`, `Soundness.lean` | the checker, and the proof that it is sound |
| `OrderLatticeCombinatorics/ParityData.lean`, `Parity/` | the 1170 compared rows |
| `AxiomAudit.lean`, `axiom_audit.txt` | axioms used by each of the 329 public theorems |
| `NegativeControls.lean` | false claims that Lean must refuse |
| `src/verify.py`, `verifier_receipt.txt` | the Python verifier and its output |
| `certificates.json`, `mutants.json`, `lean_verdicts.txt` | certificates, changed certificates, verdicts printed by Lean |
