# Modularity at every positive index

- Old head `2eee24abb7d1debc7316d96f23457a52899b7866`
- New head `083368b4b64af151877af95107045396428d1108`

```lean
def modularityConjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), IsNormalisedEigenform f ∧
    ∀ n : ℕ, 0 < n → a_[n]f = E.LFunction n
```

The level remains existential. The classical newform at the conductor supplies a witness. The Lean theorem still has its original `sorry`. Both `modularFormAn_hasSum` and Sato–Tate are unchanged.

## Mathlib on Lean v4.34.1

[WeierstrassCurve.LFunction](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean) has type `ArithmeticFunction ℤ`. Lean casts its integer coefficients to ℂ in this equality. `E.LSeries` uses the same coefficients. Its term at zero vanishes.

Over ℚ, the coefficient at pʳ is the coefficient of Tʳ in the reciprocal of the local minimal model's polynomial. At good primes this polynomial is 1 − aₚT + pT², with aₚ = p + 1 − #E(𝔽ₚ). At split multiplicative, nonsplit multiplicative and additive primes it is 1 − T, 1 + T and 1, respectively. The corresponding prime coefficients are 1, −1 and 0.

Separate Lean checks proved normalization at 1 and multiplicativity on coprime inputs. They also proved that the updated predicate implies agreement at every prime and equality of the L-series.

## Verification

Both builds exited 0 with zero warnings and zero errors. `git diff --check` passed.

```sh
lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture
lake --wfail build FormalConjectures.Wikipedia.SatoTateConjecture
```

The updated PR description and [comment to bocowgill](https://github.com/google-deepmind/formal-conjectures/pull/10924#issuecomment-7903777017) matched the staged text. Both passed `verify_apros_gate.py --dupes` before and after posting (exit 0).
