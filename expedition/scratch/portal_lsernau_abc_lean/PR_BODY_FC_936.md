Adds conditional proofs under the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`) for the remaining three parts of Erdős Problem 936 in `FormalConjectures/ErdosProblems/936.lean`:

- `erdos_936.variants.two_pow_sub_one_of_abc` ($2^n - 1$ is eventually not powerful)
- `erdos_936.variants.factorial_add_one_of_abc` ($n! + 1$ is eventually not powerful)
- `erdos_936.variants.factorial_sub_one_of_abc` ($n! - 1$ is eventually not powerful)

This intentionally avoids colliding with open PR #10594, which adds `two_pow_add_one_of_abc`, and uses the same unfolded `(habc : ...)` signature and `@[category research solved, AMS 11]` annotation style.

### Proof Outline
Applying *abc* at $\varepsilon = 1/3$ to the coprime triple $(\min(x,y), 1, \max(x,y))$ when $|x - y| = 1$ and $y$ is powerful ($\operatorname{rad}(y)^2 \le y$) gives $x \le |K|^3 \operatorname{rad}(x)^4$ after cubing to stay in integer powers. For $x = 2^n$, $\operatorname{rad}(2^n) = 2$ is constant while $2^n \to \infty$; for $x = n!$, $\operatorname{rad}(n!) \le n\# \le 4^n$ (`primorial_le_four_pow`), so $(4^4)^n / n! \to 0$ (`FloorSemiring.tendsto_pow_div_factorial_atTop`).

### Verification & Disclosure
The core proof was developed with AI assistance and verified with zero `sorry`s and standard axioms (`[propext, Classical.choice, Quot.sound]`); companion unconditional closures against `lsernau/abc-lean` are published in `Foundation-0/math0#190`.
