# Equal products of consecutive positive integers

**Rahil Banthia** · [Paper](paper/equal-products.pdf) · [Theorems in Lean](Solution.lean) · [Verification](verification/README.md)

$$
8\cdot9\cdot10\cdot11\cdot12\cdot13\cdot14
=63\cdot64\cdot65\cdot66
=17{,}297{,}280.
$$

Seven consecutive integers on one side, four on the other. In [1976](https://www.renyi.hu/~p_erdos/1976-39.pdf#page=4), Paul Erdős asked whether this could happen infinitely often with two disjoint blocks of at least four positive integers. Both lengths are free to vary.

**There are only finitely many such pairs.** Erdős also asked what happens if we fix a positive rational ratio between the products and allow blocks as short as three. We prove finiteness in that setting too.

## The theorem

Write $P_k(x)=(x+1)\cdots(x+k)$. For each pair of positive integers $a,b$, there are only finitely many integer quadruples $(x,k,y,\ell)$ satisfying

$$
aP_k(x)=bP_\ell(y),\qquad 0\le x,\quad x+k\le y,\quad k,\ell\ge3.
$$

Three is sharp for the fixed-ratio question. For any integer $x\ge2$, the number $u=(x+1)(x+4)$ is even. Then $P_4(x)=u(u+2)=4P_2(u/2-1)$ and the blocks are disjoint.

## Why the lengths matter

[MacLeod and Barrodale](https://doi.org/10.4153/CMB-1970-052-8) recorded the opening example. [Pintér](https://arxiv.org/abs/2612.14536v2) proved that it is the only disjoint one for lengths seven and four.

For two fixed lengths of at least three, finiteness follows from [Beukers, Shorey and Tijdeman](https://doi.org/10.1515/9783110285581.11). That would still allow one solution for each of infinitely many length pairs. The theorem rules this out. Finding the full list of solutions remains open.

A prime larger than both lengths can appear in only one place in each block. In the opening example, 11 pairs with 66 and 13 pairs with 65. In general there are $k\ell$ possible pairs of positions. The proof estimates how much of the product they can account for together.

When both lengths grow, a bound on common divisors handles blocks whose entries are growing faster than any fixed power of the longer length. Factorial divisibility and estimates for primes handle the other scales. When one length stays fixed, the proof divides the longer product by its factorial and constructs auxiliary points for the resulting binomial polynomial.

The paper also gives a result on [Erdős Problem 930](https://www.erdosproblems.com/930). Take any fixed number of disjoint blocks. If the longest has length $K$ and the shortest has length at least $K/(\log K)^{4/3}$, then for sufficiently large $K$ some prime occurs exactly once in their combined product. So the product cannot be a square, a cube or any higher power, however far apart the blocks are.

## Read or check the proof

[Solution.lean](Solution.lean) proves both finiteness statements for [Erdős Problem 388](https://www.erdosproblems.com/388) as written in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/388.lean). The [proof guide](verification/README.md) links the main steps to their Lean files.

~~~sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
~~~

The proofs use propositional extensionality, classical choice and quotient soundness. The argument builds on the arithmetic tensor comparison and radical estimates in [OpenAI's mathematical preprints](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2) and uses their Lean library. See [NOTICE](NOTICE) for credits and revisions.
