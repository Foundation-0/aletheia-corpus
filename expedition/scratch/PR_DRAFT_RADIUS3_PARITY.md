# PR Title

Kernel-check Alternating.lean and formalize the fourth bond-toggle rule (erase21) with four-rule switching

# PR Body

This PR makes two additions on the pinned `leanprover/lean4:v4.19.0` toolchain while keeping every existing declaration name and type signature in `Alternating.lean` and `Theorem.lean` unchanged (adding `RadiusThreeParity.FourRuleSwitching` to `lakefile.toml` and `Theorem.lean`'s imports, and extending the `run_cmd` axiom check in `Theorem.lean`):

1. **Kernel-check `RadiusThreeParity/Alternating.lean` (zero `native_decide`).**
   The two `native_decide` obligations in `Alternating.lean` (`table_current` over `Fin 128` and `preimages` over `Fin 4096`) are small enough to verify inside the kernel directly. Replacing them with a balanced power-of-two checker (`checkBits`) and a prefix-pruning extension search (`checkAltExt`) removes `Lean.ofReduceBool` from `Alternating.lean` without requiring a `maxHeartbeats` bump. Because `ParityRule.inequivalent` already uses `decide` (`[propext]`), every theorem in the `ParityRule` switching reduction (`inequivalent`, `original_update`, `parity_update`, `alternatingWords_vanish`, `agrees_after`, and `scheduledParity_of_solvesParity`) now depends only on `[propext]` or `[propext, Quot.sound]`, enforced on `ParityRule.inequivalent` and `ParityRule.scheduledParity_of_solvesParity` by `Theorem.lean`.

2. **Formalize the fourth `{21, 42}` bond-toggle table (`erase21`) and arbitrary four-rule switching in `RadiusThreeParity/FourRuleSwitching.lean`.**
   Toggling only the six-bit bond `21` (`010101`) gives the remaining table $U_3 = \{21\}$ alongside the three existing tables (`R0 = original` for $\varnothing$, `R1 = erase42` for $\{42\}$, and `R2 = eraseBoth` for $\{21, 42\}$):
   ```
   R3 = 0xd3ffd39023a0c390d300e090d0afc390
   ```
   Under `R3` (`ParityRule4.erase21`), one-step alternating-interval expansion is no longer guaranteed: `ParityRule4.erase21_nonExpanding_witness` exhibits the thirteen-bit input `1011101010111` mapping to the seven-bit alternating word `1010101` (`85`) while neither adjacent shifted six-bit input window — `110101 = 53` at bit offset `4` (0-based position `3` from the left) and `101011 = 43` at bit offset `1` (position `6` from the left) — alternates.

   Rather than requiring pure alternation across the whole backward interval, `FourRuleSwitching.lean` tracks a wider invariant (`CombAnchor`): a stride-2 comb of `1`s ending in the seven-bit anchor `1010101`, with no two consecutive off-parity `1`s (`1111`-free inside the comb). Any alternating six-bit output word (`21` or `42`) under any of `R0`–`R3` forces a `1010101` anchor in its 12-bit preimage (`preimage_anchor_of_alt`), a `1010101` anchor seeds one leftward comb bit while shifting the anchor back by one step (`preimage_anchor_back`), and the nine-bit check `comb_step_bits` (512 cases) extends the `1111`-free comb by one stride-2 step across all four rules (with preimage seed offset `seedPos = 1` for `original`/`eraseBoth` and `seedPos = 2` for `erase42`/`erase21`, placing the shifted anchor at `seedPos + 2`). On an odd ring of length $L$, alternating six-bit words cannot exist at all for $L \le 5$ (`alt6_not_short_odd`), and for odd $L \ge 7$ any surviving alternating word after $t \ge 1$ steps pulls back to a `CombAnchor` with parameter $k = t - 1$ that wraps onto a `0` inside its own anchor once $L \le 2t + 3$ (`combAnchor_not_odd`). Together (`L <= max 5 (2 * t + 3)`), alternating six-bit words vanish under any four-rule schedule in `0` steps for $L \le 5$ and at most $(L - 3)/2$ steps for odd $L \ge 7$, tightening the three-rule bound `max 0 (L - 5)` (`ParityRule.agrees_after`, left untouched) for every odd $L \ge 9$.

   `FourRuleSwitching.lean` uses zero `native_decide` and zero `sorry`, proving:
   - `ParityRule4.inequivalent`: all four tables `{R0, R1, R2, R3}` are pairwise inequivalent under reflection and state interchange (witnessed on `{21, 42, 43, 58}`, axioms `[propext]`).
   - `ParityRule4.ofParityRule_update` and `ParityRule4.erase21_nonExpanding_witness` (`[propext]`), plus `ParityRule4.original_update`, `parity_update`, `alternatingWords_vanish`, `agrees_after`, `scheduledParity_of_solvesParity`, and `erase21_solvesParity_of_solvesParity` (`[propext, Quot.sound]`).
   - `Theorem.lean` adds `scheduledFourRuleSolvesParity` and `fourthRuleSolvesParity` (derived from `radiusThreeSolvesParity` and `ParityRule4`), and extends its `run_cmd` check to enforce `⊆ {propext, Quot.sound}` on five switching targets (`ParityRule.inequivalent`, `ParityRule.scheduledParity_of_solvesParity`, `ParityRule4.inequivalent`, `ParityRule4.scheduledParity_of_solvesParity`, and `ParityRule4.erase21_solvesParity_of_solvesParity`).

## Scope notes

- `lean-toolchain` (`leanprover/lean4:v4.19.0`), `README.md`, and `paper/*` are left untouched so the PR stays additive and does not presume how you want to reflect the fourth rule in the README or manuscript.
- `radiusThreeSolvesParity`, `scheduledRadiusThreeSolvesParity`, `scheduledFourRuleSolvesParity`, and `fourthRuleSolvesParity` in `Theorem.lean` still depend on `Lean.ofReduceBool` and `Classical.choice` through the upstream `radiusThreeSolvesParity` theorem; kernel-only axioms (`⊆ {propext, Quot.sound}`) apply to the switching reduction layer.

## Verification

On `leanprover/lean4:v4.19.0`:

```sh
lake build
lake env lean -DwarningAsError=true RadiusThreeParity/Alternating.lean
lake env lean -DwarningAsError=true RadiusThreeParity/FourRuleSwitching.lean
lake env lean -DwarningAsError=true RadiusThreeParity/Theorem.lean
```

- `lake build` and all three `-DwarningAsError=true` checks succeed with `0` warnings and `0` errors.
- `Alternating.lean` and `FourRuleSwitching.lean` contain `0` `native_decide` and `0` `sorry`.
- Direct `#print axioms` output in `Theorem.lean` (`run_cmd` enforces the subset guards on build):
  - `RadiusThreeParity.ParityRule.scheduledParity_of_solvesParity`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule4.scheduledParity_of_solvesParity`: `[propext, Quot.sound]`
  - `RadiusThreeParity.radiusThreeSolvesParity`, `scheduledRadiusThreeSolvesParity`, `scheduledFourRuleSolvesParity`, `fourthRuleSolvesParity`: `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`
- Running `#print axioms` across the remaining public theorems in `ParityRule` and `ParityRule4` reports `[propext]` for `ParityRule.inequivalent`, `ParityRule4.ofParityRule_update`, `ParityRule4.inequivalent`, and `ParityRule4.erase21_nonExpanding_witness`, and `[propext, Quot.sound]` for `ParityRule.{original_update, parity_update, alternatingWords_vanish, agrees_after}` and `ParityRule4.{original_update, parity_update, alternatingWords_vanish, agrees_after, erase21_solvesParity_of_solvesParity}`.
