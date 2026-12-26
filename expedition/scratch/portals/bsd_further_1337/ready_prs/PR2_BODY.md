In `OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean`, `Triple.tri` unpacked `rothNumberNat_spec` and `Behrend.roth_lower_bound` inline before taking logarithms, which couples the main asymptotic inequality directly to Behrend's specific lower bound.

This factors that quantitative input out into a local helper `private lemma behrend_log` producing a 3-AP-free subset $s \subseteq \{0,\dots,n-1\}$ with $|s| > 0$ and $\log n - 4\sqrt{\log n} \le \log |s|$, so `Triple.tri` only consumes the logarithmic lower bound. That keeps the door open to swapping in tighter 3-AP bounds later without touching the triangle inequality argument.

Closes #2

**Verification**
- `scripts/check-imports.sh main`: RC=0, all tracked modules reachable (`+5` lines / `+306` bytes vs `7dea51c0`)
- `lake build OAI.NumberTheory.Transcendence.TensorRate.Triangle` plus direct caller `FlatLaw`: 0 errors, 0 warnings
- `#print axioms Triple.tri`: `[propext, Classical.choice, Quot.sound]`
