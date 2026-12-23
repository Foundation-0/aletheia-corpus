**Lean status.** Lean proves Corollary 2 without an extra hypothesis. [FreimanSparse.lean](../../lean/Conjectures/FreimanSparse.lean) proves `freimanSparseLemma_holds` from [Kneser's theorem](../../lean/Conjectures/PlagneExactOrder.lean), `PlagneExactOrder.kneserHypothesis_holds`.
**Review status.** The [written proof](README.md) has no independent review. An earlier check tested the sparse lemma on all 7,409 qualifying sets with $l\le14$. The Lean proof now covers every qualifying set.
theorem matijasevick_conjecture_9_4 (c : ℝ)
Fix $0<c<1$. For all sufficiently large odd $t$, the value is $F(\lfloor ct\rfloor,t)=\lfloor\lfloor ct\rfloor/2\rfloor$. The even numbers are an admissible set attaining this value, and every admissible set attaining it equals them. The stronger form `eventually_eq_evens` shows that every admissible set of size at least $\lfloor\lfloor ct\rfloor/2\rfloor$ is the set of evens.
theorem size_formula (c : ℝ) (hc0 : 0 < c)
`size_formula` gives the size formula for $0<c\le1$. `F_self_of_odd` proves the case $c=1$ for every odd $t$ by the complementary-pair argument, without any hypothesis.
3. **Additive core.** Suppose the popular set contains an odd element. Its density then forces its gcd to be $1$. `card_add_dense` proves the dense case of Freiman's lemma by a residue count modulo the maximum, and `dense_iter` iterates doubling. In the sparse case, `core` applies `freimanSparseLemma_holds` and then finishes with a pigeonhole step (`mem_add_of_few_missing`), which puts $t$ among the sums with repetition. That contradicts step 2. The written proof uses Lev's interval theorem at this point.
5. `eq_evens_of_finite` combines steps 2–4 under explicit finite hypotheses on $N$ and $t$. `eventually_eq_evens` derives these hypotheses for large $t$ from $N\le ct<N+1$.

### Sparse case of Freiman's lemma

Reduce the set modulo its largest element. Only the two endpoints coincide. Kneser's theorem bounds the number of residue classes in the sumset. The original set and its translate by the maximum supply two representatives for each original class.

If the sumset fills the group, this count suffices. Otherwise, choose a coset of the stabilizer that meets the sumset but misses the original classes. The stabilizer consists of shifts preserving the sumset. Adding the two parts of the original set that contribute to this coset gives the extra integer sums needed for the bound.
