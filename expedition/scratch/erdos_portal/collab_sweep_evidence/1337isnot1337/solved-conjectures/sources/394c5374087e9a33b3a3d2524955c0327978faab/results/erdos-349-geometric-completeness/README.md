# Erdős–Graham 349 on complete sequences of geometric floors

**Partial theorem.** Let $`\rho`$ be the plastic constant, the positive root of $`x^3=x+1`$. Fix any algebraic $`1\lt\alpha\lt\rho`$ and any real $`t>0`$. Every sufficiently large integer is a sum of distinct terms of $`(\lfloor t\alpha^n\rfloor)_{n\ge1}`$ if and only if one finite prefix represents all residues modulo an explicit integer depending only on the minimal polynomial of $`\alpha`$. The prefix length has no prescribed bound.

For a reduced rational base $`p/q`$, the modulus is $`\mathop{\mathrm{lcm}}(1,\ldots,p-1)`$. For example, at $`5/4`$ it is 12. For arbitrary real bases in this interval the modulus 6 suffices outside a countable set of pairs. With either parameter fixed, an odd term suffices outside a countable set of values of the other parameter.

The [proof](single-ray.md) also characterizes completeness after every finite deletion for all increasing positive integer sequences whose successive ratios have upper limit below $`\rho`$. It uses Steve Fan’s selection argument and a partition that reaches this threshold.

**What remains open.** The [original question on p. 57](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=53) asks for the pairs giving completeness. The results here leave exceptional transcendental pairs and the range from the plastic constant to the golden ratio without a general classification.

**Lean status:** none. The proof is written and author-checked. The [finite checks](check-single-ray.py) illustrate the estimates and residue criterion. See the [source and proof audit](AUDIT.md) and [research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1134).
