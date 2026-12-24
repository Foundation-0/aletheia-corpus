## Savings in the least binomial gcd (Erdős 700)

Adds `studies/erdos-700c-binomial-gcd-savings/`.

Erdős 700(c) asks whether $f(n)=\min_{1<k\le n/2}\gcd(n,\binom nk)$ satisfies $f(n)\ll_A n/(\log n)^A$ for every $A$. **The question stays open.** This PR proves the structural lemmas that any attack must use and adds one exact data point.

### Formal results (Lean 4.36.0 + Mathlib)

* `gcd_choose_unitary`: if $p\nmid m$ then $\gcd(p^a m,\binom{p^a m}{p^a})=m$. The proof goes through $\binom{p^a m}{p^a}\equiv m\pmod p$, via Lucas.
* `exists_index_unitary`: hence $f(n)\le n/Q(n)$ for every $n$ that is not a prime power. The prime-power exception is genuine but harmless.
* `saving_dvd_gcd`: the saving $n/\gcd(n,\binom nk)$ divides $\gcd(n,k)$.
* `pow_dvd_of_not_dvd_choose`: if $p^a\mid n$ and $p\nmid\binom nk$, then $p^a\mid k$.
* `saving_of_absent_pair`: two distinct primes of $n$ absent from $\binom nk$ give a saving divisible by their product.

Verification of the Lean module:
* It has no `sorry`, no `native_decide`, no custom axioms and no `partial`.
* All 8 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
* It uses narrow Mathlib imports (Lucas's theorem, `Nat` gcd/prime basics, the `norm_num` and `ring` tactics), so `leanchecker --fresh` replays a small closure rather than the whole library.
* `leanchecker -v` and `leanchecker --fresh` both exit 0.

### Exact data

`verify_binomial_gcd.py` uses integers only: no floats and no `assert`. Its output is byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`. It confirms the following:

* **The least product of six distinct primes with $f(n)=n/P(n)$ is $275730=2\cdot3\cdot5\cdot7\cdot13\cdot101$**, with $f=2730$. All 147 six-prime products up to that bound were tested.
* The unitary identity holds in 3013 cases.
* The saving lemmas hold on 80199 pairs.
* $f(4r)=4$ for the 76 primes $5\le r<400$.
* $f(p^a)=p$ for the 28 prime powers $p^a\le1500$ with $a\ge2$, so $n/f(n)=p^{a-1}\ge\sqrt n$ there.
* Negative controls are included, for example $(n,q)=(30,6)$.

### Prior art

* The $n/P(n)$ and $n/Q(n)$ bounds are due to Erdős and Szekeres (1978).
* Lucas's and Kummer's theorems are classical.
* Onishi's characterisation covers equality in 700(a).
* The five-prime minima come from the earlier wave of this project.

No improvement of the exponent in 700(c) is claimed.

### Checks

```sh
LEAN_PATH=<Mathlib build paths> sh studies/erdos-700c-binomial-gcd-savings/verify.sh
```
