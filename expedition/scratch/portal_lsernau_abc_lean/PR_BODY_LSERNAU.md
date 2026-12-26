Tightens the explicit double-exponential constants in `abc_explicit`, `abc_numberField`, and `fermat_last_theorem` across the `WittVanishing` / `Vojta.Abc` parameter pipeline without weakening any hypotheses or adding axioms.

### Summary of Improvements
- **Explicit rational ABC (`Theorems/Abc.lean`, `New/Vojta/Abc/Rational.lean`):**
  $$\exp\!\left(2^{2^{12n + 89}}\right) \;\longrightarrow\; \exp\!\left(2^{2^{\lfloor 23n/2 \rfloor + 84}}\right)$$
  under the same hypotheses and radical exponent $1 + 1/(n+1)$, strictly tighter for every $n \ge 0$ (a $2^5 = 32\times$ reduction in the inner tower exponent at $n = 0$, widening by $2^{\lfloor (n+1)/2 \rfloor}$ as $n$ grows).
- **Explicit Fermat's Last Theorem threshold (`Theorems/Fermat.lean`, `Theorems/Bridge/FermatEquation.lean`):**
  $$n > 2^{2^{89}} + 6 \;\longrightarrow\; n > 2^{2^{84}} + 6$$
- **Uniform number-field ABC (`Theorems/AbcNumberField.lean`, `New/Vojta/Abc/SlopeOne.lean`):**
  inner tower exponent tightened from $12n + 89$ to $12n + 82$.
- **Szpiro caller (`New/Corollaries/Szpiro.lean`) & `Statements.lean`:** updated to stay in sync.

### Parameter Adjustments
- `New/WittVanishing/Range.lean` & `Main.lean`: tightened numerical thresholds (`2^12 → 3232`, `2^35 → 211815584`, `Q = z^n → z^(32n)`).
- `New/Vojta/Abc/AuxiliaryPolynomial.lean`: added the tightened auxiliary polynomial lemma at `j = 2868` (down from `2900`).
- `New/Vojta/Abc/SlopeOne.lean` & `WittVanishingOnLine.lean`: tightened slope parameter `r = 8192(l + 3)` and propagated cleanly to `Rational.lean` and `AbcNumberField.lean`.

### Verification
- `lake build Theorems.Abc Theorems.Fermat Theorems.AbcNumberField Statements` passed (`RC=0`, 19,626 jobs, Lean `v4.36.0`).
- `lake build New.Corollaries.Szpiro` passed (`RC=0`).
- Zero `sorry`/`admit`/`axiom` in `src/` and `Statements.lean`; `#print axioms` on all three updated flagship statements reports only `[propext, Classical.choice, Quot.sound]`.
- Developed with AI assistance and independently build- and axiom-checked locally.
