Adds our Lean 4.36.0 study building on `lsernau/abc-lean` (commit `6b1a33c`, Apache-2.0): a sharpened explicit rational ABC constant, Lean closures of open Erdős problems, and a constructive catalytic Strassen tight-move refinement.

### What is in this PR (`studies/abc-erdos-closures/`)
- **Sharpened explicit ABC constant (`lean/Astra/*.lean`, 9 modules):** tightens `abc_explicit` from $\exp(2^{2^{12n+89}})$ to $\exp(2^{2^{\lfloor 23n/2 \rfloor + 84}})$ under the same hypotheses and radical exponent $1 + 1/(n+1)$ (strictly stronger for every $n \ge 0$, cutting the explicit Fermat threshold from $n > 2^{2^{89}} + 6$ to $n > 2^{2^{84}} + 6$). All 9 modules pass `leanchecker` (`v4.36.0`, `RC=0`) with standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Erdős closures (`Erdos936FromAbc`, `Erdos936Unconditional`, `Erdos977FromAbc`, `FCBridge`, `Erdos367FromAbc`, `Erdos935FromAbc` + `Wave4{ABC,Block,Factorial}`):**
  - Erdős #936 (all four parts: $2^n \pm 1$, $n! \pm 1$ eventually not powerful) — conditional `of_abc` and unconditional via `@Theorems.abc`.
  - Erdős #977 (factorial variant) — conditional and unconditional.
  - Erdős #367 ($2 + o(1)$ powerful-part bound) and Erdős #935 (consecutive-block / Pell-lifting bounds) — clean Lean 4.36.0 compilation (`0` `sorry`/`admit`/`axiom`).
- **Catalytic Strassen bridge (`PQ07TightMoves.lean`, `SeedCatalytic.lean`):** constructive (`[propext, Quot.sound]`, `leanchecker --fresh` PASS) refinement of `StrassenPositivstellensatz.TensorProfile.finite_power_tight_moves` paired with `New.Seed.Tensor.{tight_catalytic_iff, catalytic_square_obstruction}`.
- **Structural obstruction note (`README.md`, `VERIFICATION_RECEIPT.md`):** documents why the double-exponential tower cannot be collapsed to single-exponential by parameter tweaks inside Witt-vector charts (Gibbs harmonic-sum compounding $m = 2^l$ at `SlopeOne` + $\ell^{2^{21}(m+1)}$ threshold).

Follow-up commits on this branch (or a second PR) will append `#393`, `#364`, and `Fermat–Catalan` closures plus their `leanchecker` receipts as soon as the current verification run lands.
