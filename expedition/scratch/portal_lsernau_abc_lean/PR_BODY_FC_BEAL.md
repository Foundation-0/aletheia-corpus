Assuming the constant-bound form of the $abc$ conjecture (`ABC.abc.variants.lt_constant_mul`), only finitely many distinct coprime triples $(A^x, B^y, C^z)$ can satisfy Beal's equation $A^x + B^y = C^z$ with $A, B, C > 0$, $\gcd(A, B) = 1$, and $x, y, z > 2$.

### Mathematical argument

1. Mathlib's `fermatLastTheoremThree` rules out $(x, y, z) = (3, 3, 3)$ unconditionally.
2. For every remaining exponent triple with $x, y, z \ge 3$, at least one exponent is $\ge 4$, so integer exponentiation gives
   $$\operatorname{rad}(A^x B^y C^z)^{12} \le (ABC)^{12} \le (C^z)^{4+4+3} = (C^z)^{11}.$$
3. Applying `ABC.abc.variants.lt_constant_mul` at $\varepsilon = \frac{1}{12}$ yields $C^z \le \lfloor |K|^{1/d} \rfloor$ with $d = 1 - \frac{11}{12}\left(1 + \frac{1}{12}\right) = \frac{1}{144} > 0$, bounding all three coordinates uniformly.

### Changes & Verification

- Adds `BealConjecture.beal_conjecture.variants.finite_of_abc` (`@[category research solved, AMS 11]`) in a companion module `FormalConjectures/Wikipedia/BealOfABC.lean` (94 lines) to avoid merge conflicts with currently open PRs touching `FormalConjectures/Wikipedia/BealConjecture.lean` (`#10589`, `#10776`, `#4198`). Happy to fold directly into `BealConjecture.lean` if reviewers prefer.
- Verified with `lake build --wfail FormalConjectures.Wikipedia.BealOfABC` (`0` errors, `0` warnings, `0` `sorry`, axioms `[propext, Classical.choice, Quot.sound]`).
- AI-usage disclosure: authored with AI assistance; all proofs verified directly by the Lean kernel.
