# Lean formalization of the odd-target theorem

The target is Corollary 2 of the [written proof](PROOF.md), which is [Conjecture 9.4 of Matijasevick, arXiv:2611.17205v1](https://arxiv.org/abs/2611.17205v1). For every fixed $0<c<1$ and all sufficiently large odd $t$, the even numbers up to $\lfloor ct\rfloor$ form the unique largest set of distinct positive integers up to $\lfloor ct\rfloor$ with no subset summing to $t$. Consequently $F(\lfloor ct\rfloor,t)=\lfloor\lfloor ct\rfloor/2\rfloor$, and this size formula also holds at $c=1$.

**Lean status.** Lean proves Corollary 2 without an extra hypothesis. [FreimanSparse.lean](../../lean/Conjectures/FreimanSparse.lean) proves `freimanSparseLemma_holds` from [Kneser's theorem](../../lean/Conjectures/PlagneExactOrder.lean), `PlagneExactOrder.kneserHypothesis_holds`.

Claude Opus 5.5 contributed the [conditional Lean proof](https://github.com/1337isnot1337/solved-conjectures/commit/7d1cfb92a38a68541ac0d4c77b3c93d5f8794de6). In [PR #2804](https://github.com/1337isnot1337/solved-conjectures/pull/2804), [ahrazzle](https://github.com/ahrazzle) [proved the sparse lemma and removed that hypothesis](https://github.com/1337isnot1337/solved-conjectures/commit/5064a184a996ca1158318c068de558675bd45e09).

**Review status.** The [written proof](README.md) has no independent review. An earlier check tested the sparse lemma on all 7,409 qualifying sets with $l\le14$. The Lean proof now covers every qualifying set.

[Lean source](../../lean/Conjectures/Erdos361OddTarget.lean) (module `Conjectures.Erdos361OddTarget`, namespace `Erdos361OddTarget`).

## Definitions

- `AvoidsSum t A` says that no subset `B ⊆ A` (a `Finset ℕ`, so its elements are distinct) has `∑ b ∈ B, b = t`.
- `F N t` is the supremum of `A.card` over all `A ⊆ Finset.Icc 1 N` with `AvoidsSum t A`. This is the function $F(N,t)$ in the written proof.
- `evens N` is `(Finset.Icc 1 N).filter Even`.
- The cutoff is `⌊c * t⌋₊`, the natural-number floor of the real number $ct$.
- `FreimanSparseLemma` states the following. Let $`A\subseteq\{0,\dots,l\}`$ be a finite set of naturals with $0,l\in A$, and suppose no $d\ne 1$ divides every element of $A$. If $2|A|\le l+2$, then $3|A|\le|A+A|+3$. This is Freiman's $3k-3$ lemma in the case $l\ge 2k-2$.

## Main theorems

**Lean excerpt**

```lean
theorem matijasevick_conjecture_9_4 (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t →
      F ⌊c * t⌋₊ t = ⌊c * t⌋₊ / 2 ∧
      (evens ⌊c * t⌋₊ ⊆ Icc 1 ⌊c * t⌋₊ ∧ AvoidsSum t (evens ⌊c * t⌋₊) ∧
        (evens ⌊c * t⌋₊).card = F ⌊c * t⌋₊ t) ∧
      ∀ A : Finset ℕ, A ⊆ Icc 1 ⌊c * t⌋₊ → AvoidsSum t A → A.card = F ⌊c * t⌋₊ t →
        A = evens ⌊c * t⌋₊
```

Fix $0<c<1$. For all sufficiently large odd $t$, the value is $F(\lfloor ct\rfloor,t)=\lfloor\lfloor ct\rfloor/2\rfloor$. The even numbers are an admissible set attaining this value, and every admissible set attaining it equals them. The stronger form `eventually_eq_evens` shows that every admissible set of size at least $\lfloor\lfloor ct\rfloor/2\rfloor$ is the set of evens.

**Lean excerpt**

```lean
theorem size_formula (c : ℝ) (hc0 : 0 < c)
    (hc1 : c ≤ 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t → F ⌊c * t⌋₊ t = ⌊c * t⌋₊ / 2

theorem F_self_of_odd {t : ℕ} (ht : Odd t) : F t t = t / 2
```

`size_formula` gives the size formula for $0<c\le1$. `F_self_of_odd` proves the case $c=1$ for every odd $t$ by the complementary-pair argument, without any hypothesis.

The axiom check for all three theorems reports only `propext`, `Classical.choice` and `Quot.sound`.

## Proof route

The proof follows the $q=2$ case of Sections 1–3 of the written proof, with explicit finite inequalities.

1. **Popular midpoints and Roth.** `greedy` and `card_unpopular_le` show that the elements of $A$ that are midpoints of fewer than $h$ pairs number at most $h$ times the size of a 3AP-free set. The proof extracts a 3AP-free set greedily, which replaces the probabilistic deletion in the written proof. Mathlib's `roth_3ap_theorem_nat` then makes this $o(N)$ (`unpopular_small`). The constant $h=2^{J+2}$ depends only on $c$.
2. **Replacement.** `replacement` converts a sum of at most $h$ elements with repetitions, where every repeated summand is popular, into a subset sum of $A$.
3. **Additive core.** Suppose the popular set contains an odd element. Its density then forces its gcd to be $1$. `card_add_dense` proves the dense case of Freiman's lemma by a residue count modulo the maximum, and `dense_iter` iterates doubling. In the sparse case, `core` applies `freimanSparseLemma_holds` and then finishes with a pigeonhole step (`mem_add_of_few_missing`), which puts $t$ among the sums with repetition. That contradicts step 2. The written proof uses Lev's interval theorem at this point.
4. **Complementary pairs.** Step 3 shows that $A$ contains nearly all even numbers. If $A$ also contained an odd $x$, `rep` would write $(t-x)/2$ as a sum of distinct halves of even elements of $A$. That is the observation (2) of the written proof. Hence $A$ contains only even numbers, and the size bound forces $A$ to be exactly the set of evens.
5. `eq_evens_of_finite` combines steps 2–4 under explicit finite hypotheses on $N$ and $t$. `eventually_eq_evens` derives these hypotheses for large $t$ from $N\le ct<N+1$.

### Sparse case of Freiman's lemma

Reduce the set modulo its largest element. Only the two endpoints coincide. Kneser's theorem bounds the number of residue classes in the sumset. The original set and its translate by the maximum supply $2|A|-1$ distinct sums over the original classes. Zero has the representatives $0,l,2l$, and each other original class has two.

If the sumset fills the group, this count suffices. Otherwise, choose a coset of the stabilizer that meets the sumset but misses the original classes. The stabilizer consists of shifts preserving the sumset. Adding the two parts of the original set that contribute to this coset gives the extra integer sums needed for the bound.

## What is not covered

- Theorem 1 of the written proof is not formalized. This covers a general least nondivisor $q$, the uniform range $(q-1+\eta)N\le t\le N(\log N)^2$ with $\eta=\exp(-a(\log N)^{1/9})$, the Bloom–Sisask bound, the classification of maximizers for $q\ge3$, and the complementary-cutoff formula. The consequences for the original Erdős–Graham question and the link with Conlon–Fox–Pham are not formalized either.
- The proof constructs $T$ using Mathlib's bound in the corners theorem. No numerical threshold is evaluated.
