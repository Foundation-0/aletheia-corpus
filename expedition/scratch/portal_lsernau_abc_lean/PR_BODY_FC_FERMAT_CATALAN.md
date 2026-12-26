The Fermat–Catalan conjecture follows directly from the constant-bound form of the $abc$ conjecture (`ABC.abc.variants.lt_constant_mul`).

### Mathematical argument

For any positive integers $m, n, k$ satisfying $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1$, a finite case split on the ordered triple gives the sharp upper bound $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} \le \frac{41}{42}$ (attained at $\{2, 3, 7\}$). For any coprime solution $A + B = C$ with $A = a^m$, $B = b^n$, $C = c^k$,

$$\operatorname{rad}(ABC) = \operatorname{rad}(a^m b^n c^k) \le a b c \le C^{1/m + 1/n + 1/k} \le C^{41/42}.$$

Applying `ABC.abc.variants.lt_constant_mul` at $\varepsilon = \frac{1}{84}$ yields $C \le K \cdot C^{\frac{41}{42}\left(1 + \frac{1}{84}\right)}$, which gives an explicit uniform upper bound $C \le \lfloor |K|^{1/d} \rfloor$ with $d = 1 - \frac{41}{42}\left(1 + \frac{1}{84}\right) > 0$, and hence finiteness of `FermatCatalanSet`.

### Changes & Verification

- Adds `fermat_catalan.variants.of_abc_lt_constant_mul` (`@[category research solved, AMS 11]`) and its two private helper lemmas to `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` (`+90` lines, no changes to existing statements).
- Verified with `lake build --wfail FormalConjectures.Wikipedia.FermatCatalanConjecture` (`0` errors, `0` warnings, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- AI-usage disclosure: authored with AI assistance; all proofs verified directly by the Lean kernel.
