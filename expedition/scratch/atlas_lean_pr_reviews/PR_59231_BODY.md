# PR description

On the block $2,3,4$, the powerful parts multiply to $4$, while the powerful part of $2\cdot3\cdot4$ is $8$. That extra factor of $2$ is the distinction between Erdős problems 367 and 935. For any block of positive integers, `prod_kFullPart_dvd` shows that the first product divides the second, so a bound on the second controls both.

Assuming abc, `MetaMathlibExt.abc_gap_bound` bounds two positive integers in terms of their gap and the radical of their product. For the blocks, a finite difference of the logarithm gives a pair whose prime factors all occur in the block. For Erdős 393 the pair is already there, since the two endpoints of a factorisation both divide $n!$. A fixed bound on their distance would bound the number of factors and put an exponential ceiling on their product, which $n!$ eventually exceeds.

### Results

* **Erdős 367.** Assuming abc, for each fixed $k\ge1$, `erdos_367.variants.parts_i_of_abc` gives a sequence $e_k(n)\to0$ such that the product of the powerful parts on $[n,n+k)$ is eventually at most $n^{2+e_k(n)}$. For two factors, `erdos_367.variants.higher_full_parts_abc_two` gives $B_r(n)B_r(n+1)=o(n^{1+\varepsilon})$ for fixed $r\ge2$ and $\varepsilon>1/(r-1)$, where $B_r$ retains the entire prime power once its exponent reaches $r$.
* **Erdős 935.** Assuming abc, for each $\varepsilon>0$ and fixed $\ell\ge1$, `erdos_935.variants.parts_i_of_abc` bounds the powerful part of $n(n+1)\cdots(n+\ell)$ strictly below $n^{2+\varepsilon}$ for $n\ge N(\ell,\varepsilon)$. For fixed $\ell\ge2$, `erdos_935.variants.parts_iii_of_abc` gives $o(n^{\ell+1})$ under the same hypothesis.
* **Unconditional lower bounds.** A Pell construction shows that three factors already rule out a quadratic big-O bound in `erdos_367.parts.ii`. For each $\ell\ge2$ and each real $C$, the powerful part in problem 935 exceeds $Cn^2$ for arbitrarily large $n$ (`erdos_935.parts.ii` and `erdos_935.variants.ell_two`).
* **Erdős 393.** For $n\ge2$, `factorialWidth n` minimises the difference between the largest and smallest of at least two distinct positive integers with product $n!$. Both endpoints occur and interior values may be skipped. The sentinel $0$ occurs exactly at $n=0,1$. Assuming abc, `erdos_393.variants.luca` proves divergence to infinity and `finite_width_of_abc` gives finiteness of each fibre $\{n : \operatorname{factorialWidth}(n)=m\}$ for fixed $m$.

### Sources and verification

I adapted the statements from the Formal Conjectures Authors’ *Formal Conjectures* (Apache 2.0), revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`. The line numbers below refer to that revision, under `FormalConjectures/`.

* `Wikipedia/ABC.lean`, lines 63–66, gives the finite-exception statement `ABC.abc`.
* `ErdosProblems/367.lean`, lines 38–63 and 213–217, gives the full part, the two questions and the two-factor variant. I added abc as a hypothesis for 367(i).
* `ErdosProblems/935.lean`, lines 69–149, gives the block statements and credits van Doorn for the Pell construction.
* `ErdosProblems/393.lean`, lines 48–64, 178–227 and 398–406, supplies the width definitions, Luca’s variant, the elementary width lemmas and the implication from divergence to finite fibres.

I proved the conditional upper bounds, the Pell lower bounds and divergence of the minimum width here. The shared `MetaMathlibExt.AbcConjecture` matches the signed constant form in `WantedExt`. The bridge cites [Chan, *Arithmetic Progressions Among Powerful Numbers* (Conjecture 5, p. 2)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf) for that form and [Granville and Tucker, *It's As Easy As abc* (p. 1227)](https://dms.umontreal.ca/~andrew/PDF/abc.pdf) for the positive constant form. The proof of `MetaMathlibExt.abcConjecture_iff_finite` lets both arguments use the positive finite-exception form. The conjecture remains a hypothesis.

I used AI assistance and checked `33e89bb0649b8403f6dcaf7eec7216ad4b725d7f` locally with Lean 4.36.0. All seven changed modules and the existing `KFull` test compiled without warnings and passed `leanchecker -v`. The 42 public theorems, lemmas and aliases in the five library modules use only `propext`, `Classical.choice` and `Quot.sound`.

Graph: new

Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | Equivalent forms of the abc conjecture

Place: MathlibExt/NumberTheory/AbcGap -> NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture

Place: MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc -> NumberTheory/diophantine-equations/higher-degree-equations | Consecutive powerful numbers

Place: MathlibExt/NumberTheory/ErdosFactorialWidthFromAbc -> NumberTheory/special-numbers/binomial-coefficients | Factorizations of factorials

---

# Reply to zibo-yang

I addressed the three points in `ffeb4b6713` and updated the shared abc citations in `33e89bb064`.

1. I generalised `KFull` to `Nat.kFullPart` and kept `Nat.powerfulPart` and `Nat.powerfulPart_factorization` as the squareful API. The blocks use `Nat.ascFactorial`. I removed the local abc definition and used `habc.finite` in `MetaMathlibExt.abc_gap_bound` to pass from the signed statement to positive triples.
2. I split off `ErdosFactorialWidthFromAbc` so the blocks and factorials have separate placements. The headers and source paragraphs pin the adapted material to `052e41081fc7cd924311c33dbde51b56b2d6dd40` and distinguish the elementary lemmas taken from that revision from the main proofs here. The bridge now cites both papers by page and bibliography key.
3. I corrected the uniformity claim. The threshold in `erdos_935.variants.parts_i_of_abc` depends on both $\ell$ and $\varepsilon$. Both width results assume abc, and `finite_width_of_abc` fixes the minimum width. The tests check full exponents, shared primes, and the two zero values characterised by `factorialWidth_eq_zero_iff`.
