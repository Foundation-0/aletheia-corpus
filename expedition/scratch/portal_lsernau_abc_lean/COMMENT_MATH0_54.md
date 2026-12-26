### New Formalised Results & Sharpened Thresholds (Lean `v4.36.0` / `v4.34.1`, `0` `sorry`)

#### Sharpened Explicit $abc$ & Fermat's Last Theorem Bounds
- **Explicit rational $abc$ constant tightened** (`lsernau/abc-lean#1`, `Foundation-0/math0#190`): improved the doubly exponential height ceiling from $\exp(2^{2^{12n+89}})$ to $\exp(2^{2^{\lfloor 23n/2 \rfloor + 84}})$, reducing the explicit Fermat's Last Theorem threshold from $n > 2^{2^{89}} + 6$ to $n > 2^{2^{84}} + 6$ and the uniform number-field $abc$ exponent from $12n + 89$ to $12n + 82$ (`lake build` 19,626 jobs, standard axioms `[propext, Classical.choice, Quot.sound]`).

#### Open-Problem Reductions Proved in Lean (`0` `sorry`, Kernel-Verified)
- **Fermat–Catalan conjecture from $abc$:** Proved finiteness of coprime solutions to $a^m + b^n = c^k$ with $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1$ via the sharp $\frac{41}{42}$ bound at $\varepsilon = \frac{1}{84}$ (`google-deepmind/formal-conjectures#10794`, `facebookresearch/atlas-lean#59233`, `Foundation-0/math0#190`).
- **Beal finiteness from $abc$:** Combined Mathlib's `fermatLastTheoremThree` (ruling out $(3,3,3)$ unconditionally) with the remaining $\operatorname{rad}(A^x B^y C^z)^{12} \le (C^z)^{11}$ bound at $\varepsilon = \frac{1}{12}$ (`google-deepmind/formal-conjectures#10795`, `facebookresearch/atlas-lean#59233`, `Foundation-0/math0#190`).
- **Six Erdős powerful-number problems from $abc$ (plus unconditional parts):** Formalised and kernel-verified (`leanchecker v4.36.0`, `25/25` modules `RC=0`) Erdős **#936** (all four families $2^n \pm 1, n! \pm 1$, conditional + unconditional), **#977** (factorial variant), **#364** (three consecutive powerful numbers via $(n-1)(n+1)+1 = n^2$), **#367** ($2 + o(1)$ powerful-part bound + unconditional part ii), **#935** (consecutive-block bounds + unconditional parts), and **#393** (bounded-width factorial representations).

#### Structural Obstruction Identified
- **Why the doubly exponential tower in $abc$ resists direct gluing depth-reduction:** The gluing step is depth-agnostic; the $m = 2^\ell$ exponent doubling is enforced upstream by Gibbs harmonic-sum counting over Witt weights $p^j$ together with the $\ell^{2^{21}(m+1)}$ threshold. Breaking the tower requires pairing Buium $p$-jet structure with exponential slope decay $j_\ell / r_\ell \le 2^{-\ell}$.
