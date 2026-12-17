/- Reading edition
Constructs jointly nondegenerate prime-power residues approximating Galois integer lifts
and expresses squared cone distances as sums of coordinate profile distances.
-/

module
public import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative
public import P.AuxiliaryBounds.N.NondegenerateReductionAndConeDistance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_reduction_close (w : Setup2 L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → SampleDomain → ResidueVector w.D (q α)} (hX : Uniform2 fun o α => X α o) {P : Nat.Primes} (hP : P ∈ w.SubFamily)
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (fun o α => E α o) ∧
      ∀ α, prob (fun o => E α o ≠ w.primePowerReduction P n (w.galoisIntegerLift β (X α) o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  have hUnitLoc : Loc (fun _ : SampleDomain => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : SampleDomain => ()) := by
    refine ⟨hX.1, hUnitLoc, fun c z => ?_⟩
    cases z
    simp [prob]
  obtain ⟨Θ, _, _, _, E, Q, dec, -, hDecAux, hDecProp, -, hpr⟩ := exists_independent_residue_decoder w (β := β) hX hUnitLoc hind hP hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have hFstProjection : isBalancedMap (fun (x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α // (fun α => (x α).1) = c} ≃ ((α : σ) → Θ α) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact hDecProp.comp hFstProjection
  · refine le_trans ?_ (hpr α)
    unfold prob
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    show E α o = w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (X α o))
    rw [heq, hDecAux]

theorem Setup2.dist_sq_conePoint_eq_sum (w : Setup2 L) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) (hB : ∀ α, IsDecreasingProfile n (B α))
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    dist (w.toBase5.coneSum2 P n A E) (w.toBase5.coneSum2 P n B E) ^ 2 = ∑ α, Cone.logDistanceSq2 (P : ℕ) n (A α) (B α) := by
  exact w.toBase5.dist_sq_conePoint_eq_sum hP hA hB hE

end ZeroEstimates.Field.Quantitative2
