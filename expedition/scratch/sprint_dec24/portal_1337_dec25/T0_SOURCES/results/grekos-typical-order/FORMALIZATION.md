# Lean formalization of $`S(3)=5`$

The module `GrekosTypicalOrder` and its submodules in `lean/Conjectures/GrekosTypicalOrder/` formalize the whole theorem $`S(3)=5`$ for subsets of $`\mathbb N`$: the [upper bound](upper.md) and the [lower-bound construction](lower.md) with its [pair analysis](pairs.md), [gap construction](gap.md) and [finite verification](finite.md). The statement is unconditional. The exact order of the constructed basis, the extension to infinite abelian groups and the reduction from bounded-below integer sets to subsets of $`\mathbb N`$ remain paper arguments.

[Root Lean source](../../lean/Conjectures/GrekosTypicalOrder.lean), [submodule directory](../../lean/Conjectures/GrekosTypicalOrder/)

## Definitions

* For `A : Set ℕ`, `h • A` is Mathlib's pointwise `nsmul`: the sums of exactly $`h`$ elements of $`A`$, with repetitions.
* `Cofinite' S` means that $`S`$ contains every natural number from some point on.
* `order A : ℕ∞` is the infimum of $`h>0`$ for which `h • A` is cofinite (Grekos's $`G(A)`$).
* `typicalOrder A` is `limsup (fun a => order (A \ {a})) (atTop ⊓ 𝓟 A)`.
* `S h` is `⨆ (A : Set ℕ) (_ : order A ≤ h), typicalOrder A`.

The source works with sets of integers bounded below. A subset of $`\mathbb N`$ is such a set, so the lower bound needs no reduction. For the upper bound, translating $`A`$ by $`t`$ translates $`hA`$ by $`ht`$, which preserves cofiniteness and commutes with single deletions. The bound $`S(3)\le5`$ over $`\mathbb Z`$ is also proved in Lean, as `GrekosOrderGrowth.S_le` at $`h=3`$. No Lean theorem states $`S(3)=5`$ over $`\mathbb Z`$.

## Main theorem

**Lean excerpt**

```lean
theorem GrekosTypicalOrder.S_three_eq_five :
    S 3 = 5 ∧ ∃ A : Set ℕ, order A ≤ 3 ∧ typicalOrder A = 5
```

It is in `GapDone.lean`. Its axioms are `propext`, `Classical.choice` and `Quot.sound` only.

## Structure of the proof

1. **Upper bound** (root file): `S_three_le_five`, from `at_most_two_bad`.
2. **Reduction to finite labels.** `S_three_eq_five_of_labels` (`Conditional.lean`) derives the theorem from `GapLabelsStatement`. The architecture is a stage invariant `InvK`, the mark-adding step `addMarkK`, the modulus change and the thinning and coverage lemmas (`Architecture`, `InvK`, `AddMarkK`, `ChangeModulusInfK`, `TagBridgeK`, `GapCMK`, `FinalUnique`, `FinalLists`, `FinalThin`, `GapAssembly`).
3. **The labels exist.** `GapLabelsStatement` says that, for every input `GapInput O C T M b q c`, there is a bound `Kc` such that for all cutoffs `J`, `Lc` and `Λ` there are a finite set `F` and a number `n` with the uniqueness, omission, class-`b` and hook properties of [gap.md](gap.md). It is proved by `gapLabelsStatement` (`GapDone.lean`) as follows.
   * **Formal model** (`GapForms`, `GapOmR`, `GapOmK`, `GapOmL`, `GapUnF`, `GapUnF2`, `GapTable`). Labels are affine forms in the variables $`n,s_p,z,t_i,u_a`$. The omission of $`n`$ and the uniqueness at every mark are proved as identities of forms, including the finite pair table (`ltab_C`).
   * **Realization** (`GapRealize`, `GapRealizeVar`, `GapBundle`, `GapBundle2`, `GapBundle3`). `bundle_realize2` realizes the variables by integers in prescribed classes modulo $`q`$ and prescribed windows, so that no form of the finite family `FamOf2` vanishes unless it is the zero form.
   * **Transfer** (`GapTransfer`, `GapFinal`, `GapFinal2`, `GapFinal3`). `Bset_unique` and `Bset_omit` carry the formal results to the numerical set $`F\cup T_J`$.
   * **Classes and magnitudes** (`GapClass`, `GapFinal4`, `GapMag`). The classes of all labels are computed (`k_cls`, `l_cls`, `Rset_notb`, `Fnat_b_alone`). `Isel_val` shows that all labels are nonnegative and exceed `J`, except the elements of $`O`$.
   * **Hook** (`GapHook1` to `GapHook6`). `hook_core` is the coefficient analysis in $`s_p`$ and $`u_{(p)}`$, and `n_minus` gives the three-term representations of $`n-y`$. `hook_main` assembles the hook property.

The Lean proof departs from the text in three places. Richness asks for a number of pairs growing faster than every power of $`\log s`$, instead of linearly many, for sums above an explicit threshold in the auxiliary modulus. Thinning is a finite counting argument extended to infinite sets by compactness, instead of a random selection with Borel–Cantelli. Each new modulus is a power of a fresh prime chosen above all earlier data.

## Coverage

| Part of the written theorem | Lean status |
| --- | --- |
| At most two bad elements, so $`S(3)\le5`$ | Fully proved |
| Lower-bound construction and $`S(3)=5`$ with attained maximum, for subsets of $`\mathbb N`$ | Fully proved (`S_three_eq_five`) |
| The constructed basis has least order exactly three ([lower.md](lower.md), last paragraph) | Not formalized. Lean gives `order A ≤ 3` |
| Reduction from sets of integers bounded below to subsets of $`\mathbb N`$ | Not formalized |
| Extension to infinite abelian groups and its sharpness example | Not formalized |

No file uses `sorry`, custom axioms or `native_decide`. The submodules are built with `lake build Conjectures.GrekosTypicalOrder.GapDone`. The five modules that no other submodule imports (`GapDone`, `GapCM`, `ChangeModulus`, `ClassSize`, `ClassWindowMany`) are imported by `lean/Conjectures.lean`, and every submodule is in the kernel-recheck list of `scripts/verify_lean.sh`. `GrekosTypicalOrder.S_three_eq_five` and `GrekosTypicalOrder.gapLabelsStatement` are in the axiom audit. The root file `GrekosTypicalOrder.lean` is unchanged; its conditional `S_three_eq_five_of_lowerBoundBasis` is superseded by `S_three_eq_five`.
