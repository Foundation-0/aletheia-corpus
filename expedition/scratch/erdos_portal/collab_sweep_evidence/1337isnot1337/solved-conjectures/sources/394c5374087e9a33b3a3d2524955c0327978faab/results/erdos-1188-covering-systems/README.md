# Sharp constants for minimal distinct covering systems

[Proof](proof.md) · [Question and prior results](sources.md) · [Self-audit](audit.md) · [Finite check](check.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1461)

How many ways are there to cover all integers by residue classes with distinct moduli between $2$ and $x$, if every class must have an integer it alone covers? Let $F(x)$ count these systems and $k(x)$ be their largest possible number of classes. The answer to [Pedro Martins's Question 6.7](https://zenodo.org/records/23427851) is
```math
\log F(x)\sim(1-\log 2)x\log x,\qquad k(x)\sim(1-\log 2)x.
```

Martins proved the order of growth in the [Erdős 1188 catalogue formulation](https://www.erdosproblems.com/1188) and both upper constants. A prime greater than $\sqrt x$ cannot occur in any modulus. The new construction reaches both bounds by using almost every integer left by this restriction.

The proof first uses small congruences to make the remaining integers carry labels. A binary linear code lets almost every eligible large modulus distinguish all the words in its group. Each bijection between words and moduli gives classes with private integers. The last section shows how to prescribe subsets of a large set of moduli and how rarely a system omits a positive fraction of eligible moduli.

Minimality here concerns deleting the given classes. A smaller set of moduli may cover after the residues are changed. The result does not address [irreducible sets of moduli](https://www.erdosproblems.com/1189) or the packing problem suggested by the wording of the 1980 survey.

**Verification.** Written proof, self-audit and exact finite example. No independent mathematical review or Lean verification has occurred.
