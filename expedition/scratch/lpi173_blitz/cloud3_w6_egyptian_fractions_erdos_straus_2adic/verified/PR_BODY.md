## Summary

For every prime $p>7$, the smallest possible largest denominator in a
representation of $3/n$ as three distinct unit fractions satisfies

$$
M(p(p-2))=p(p-1),\qquad M(2p(p-1))=p(2p-1).
$$

The more general obstruction gives $z\ge pt+p$ for a representation of
$3/(pt)$ when $t\ge2$, $p>3$ is prime and $p$ divides neither $2t$ nor
$2t-3$. Within the forbidden cap, divisibility would force two distinct
multiples of $p$ among the denominators whose sum with the third
denominator contradicts $x+y+z\ge3pt$. Explicit triples attain the cap
for both families, giving an exact existence equivalence in `sharp`.

The included proof formalises the general bound and both sharp
families. The independent oracle enumerates candidate denominators
using the representation equation, with three composite controls
demonstrating the role of primality.

Publication priority remains unconfirmed.

## Verification

An `Init`-only Lean 4.36.0 proof compiled with warnings treated as errors and passed kernel replay in both ordinary and fresh environments. Both theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`. Source audit found zero proof placeholders, custom axiom declarations or native decision calls. The Python oracle contains zero assertion statements and uses exact arithmetic throughout. All three execution modes produced identical successful output. Checks cover 182 threshold instances, 1,785 general obstruction instances and three composite counterexamples per execution.

The study is in `studies/three-term-egyptian-fraction-thresholds/`. It includes the proof, axiom audit, independent oracle, pinned toolchain, headliner entry and SHA-256 manifest.
