# Erdős–Turán additive basis conjecture

**Status:** Partial result on an open problem.

**Lean status:** none. Written proofs with [source and proof checks](AUDIT.md) and [small examples](verify_finite_complexity.py).

Suppose every sufficiently large integer is a sum of two elements of a fixed set of nonnegative integers. Must some integers have arbitrarily many such representations? This is [Erdős and Turán’s question (2), p. 215](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5). Repeated summands are allowed. Counting ordered pairs changes the count by at most a factor of two.

## Which bases must have large representation counts?

* **A grammar for the digits.** If a multiple context-free grammar generates the canonical base-$`b`$ numerals of the basis for some fixed $`b\ge2`$, then the maximum number of representations up to $`X`$ is at least $`cX^\delta`$ for some $`c,\delta>0`$ and all large $`X`$. The [proof](GRAMMARS.md) pairs complementary choices of recursive substitutions.
* **A different description at each length.** A counterexample would need exponentially large grammars for its zero-padded prefixes of length $`L`$, at fixed fanout and maximum production rank. The [finite counting theorem](FINITE-PREFIX-COMPLEXITY.md) also forces exponential width for programs that read each position exactly once on every path to acceptance, even when the order varies by path.
* **A prescribed subset.** There is a fixed infinite set with at most four ordered representations per sum that cannot be included in any basis with bounded counts. A second such set forces at least $`c\sqrt{\log X}`$ representations up to $`X`$ using one summand from that set and one from **any** basis. The [reflection argument](REFLECTED-PATTERNS.md) also gives a finite obstruction to choosing the next set from a short list.

An arbitrary basis need not come with a small description or contain either prescribed set. The unrestricted conjecture remains open.

[Research issue #379](https://github.com/1337isnot1337/solved-conjectures/issues/379) · [Erdős problem 28](https://www.erdosproblems.com/28) · [ProofAtlas rank 374](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases)
