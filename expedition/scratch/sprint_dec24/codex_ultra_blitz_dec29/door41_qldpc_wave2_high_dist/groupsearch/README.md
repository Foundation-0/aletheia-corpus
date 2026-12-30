# Group-algebra search notebook

These are search intermediates. Only the parent report identifies submissions. The exact checks in this folder concern *code* distance. They make no claims about circuits.

## Scope

The small run used orders 8 through 21 from the generated table, normalized splits 2+3, 2+4, 3+3 and 3+4, and a distance screen starting at 5 and capped at 8. The wider run used orders 22 through 28, normalized splits 2+3, 2+4 and 3+3, screened from 8 and capped at 10. The 39 and 29 group tables respectively include cyclic and Abelian products, dihedral and split extensions, dicyclic and quaternion products, A4, S4 and SL(2,3). Isomorphic groups may recur. The CSV files give per-group counts. Counts refer to normalized support pairs, not inequivalent codes.

For each group the X rows at g use coordinates (a g, g b) over shifts in A and B respectively in two disjoint blocks. Z uses (g b^-1, a^-1 g) in the same blocks. Left and right multiplications commute. The search keeps the lexicographically first identity-containing support under left and right translations independently, then tests connectivity, rank and sparse syndrome cancellation. That distance search chooses the first physical error, then branches on a remaining qubit in the lowest indexed violated parity constraint. It skips a branch when the unsatisfied check count exceeds the remaining weight times maximum column degree. A minimum nontrivial logical never has a proper nonempty syndrome-free subset, since the subset or its complement would be a lighter logical.

The single-layer board screen is a prefilter only. Geometry optimization used independent subsets of rows and simulated annealing on triangular lattice sites. Integer site (a,b) maps to (a+b/2, sqrt(3)b/2). The penalty is positive for a co-check pair whose squared distance exceeds 16. The code layouts in solutions are inputs for further testing and include duplicates and dominated points. Removing t=19 from X and t=18 from Z, for instance, is encoded as an omit18 suffix when the group has order 20. Without a suffix, use the first linearly independent rows in increasing t order. The promotion0 variant adds one X logical to the stabilizers.

## Independent code checks

From this folder, run the following to reproduce the eight selected checks. This script uses plain Python's standard library.

```bash
python3 -B proof.py solutions/{28-2-6-6-C14-0-1-0-1-2-10,30-3-6-*promotion0,34-2-7*,36-2-7-6-C18-0-1-0-1-2-13,36-4-6-6*,42-4-6-5*,42-6-6*,44-2-8*}.json
```

Each side enumerates every error of weight at most ceil(d/2), keeping the lightest representative of each syndrome. Another representative of that syndrome gives an undetectable difference. The code tests its row-space membership by binary elimination. A lighter logical would split into two enumerated errors of equal syndrome. At least one half must differ logically from the stored representative, whose weight is at most the weight of either half. This would expose a lighter logical, a contradiction. The output includes weight-d witnesses and is saved in independent.jsonl.

For small matched parameter sets, weights.py enumerates the entire X and Z stabilizer spans separately, retains words up to weight ten, and counts every pair whose support union has size at most ten. These are the full Pauli stabilizer counts up to that weight because a pair's union contains both supports. Unequal counts disprove equivalence by permutation and single-qubit Clifford gates. See weight_counts.log.

## Replaying the search

Run from this directory with one CPU and single-threaded libraries. The generated multiplication tables and screening limits are retained in groups and thresholds. Build search.cpp, wide.cpp and layout.cpp with g++ -O3 -std=c++17. The s23, s24, s33 and s34 runs used `./search 21 P Q 8 5 8 <groups` with P and Q given by the two digits. The w23, w24 and w33 runs used `./wide 28 P Q 22 8 10 <groups`. Inputs to the geometric stage are retained in inputs, inputs2, omit and thin. The logs contain the best integer penalty of each attempt. For example the n=44 result came from the following run.

```bash
grep -E '^44-2-8-6-C22-0-1-0-(1-12-18|4-8-15)|^48-4-8-6-C12:C2.11' thin | ./layout 150 130000 1 4
python3 -B convert.py
```
