`Fermion.pascal_gram_minor` was the only consumer of `OAI/NumberTheory/Transcendence/Shared/Compound.lean` (303 lines), which built explicit compound matrices and indexed-minor conversions just to evaluate a sum of principal minors of a Gram product.

That sum is the $[X^r]$ coefficient of $\det(I + X A B)$, so comparing coefficients in Sylvester's determinant identity $\det(I + X A B) = \det(I + X B A)$ proves `pascal_gram_minor` directly in `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean` without changing any public signatures, allowing `Shared/Compound.lean` to be deleted cleanly.

**Changes**
- Delete `OAI/NumberTheory/Transcendence/Shared/Compound.lean` (-303 lines)
- Update `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean` (+30 / -12 lines, including the upstream modification header per `CONTRIBUTING.md`)

**Verification**
- `scripts/check-imports.sh main`: RC=0, all tracked modules reachable (`-1` module, `-285` lines, `-10,580` bytes vs `7dea51c0`)
- `lake build` and from-source `lake env lean` on `Fermion` and both direct importers (`Energy`, `Wick`): RC=0, 0 warnings; repo-wide `git grep 'Shared.Compound'` is empty
- `#print axioms` on `Fermion.pascal_gram_minor`, `Fermion.pascal_gram_entry`, `Fermion.pairing_left_inverse`, and `Fermion.eq_or_weight_lt_of_pascalMinor_ne_zero`: `[propext, Classical.choice, Quot.sound]`
- Zero file overlap with the `shared-costs` branch
