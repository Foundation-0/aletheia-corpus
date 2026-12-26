/- Reading edition
Given a block cancellation setup and a nondegenerate random vector, builds a bounded
random label independent of its residue lift so that the pair determines the original
vector.
-/

module
public import P.AuxiliaryBounds.I.IndependentSphereCapReplacement
public import P.AuxiliaryBounds.I.IndependentRefinementOfDeterminedVariables

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.BlockCancellation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_independent_residue_complement {w : Setup2 L} {c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.IsAdmissibleModulus4 N) {X : SampleDomain → ResidueVector w.D N} (hX : Uniform2 X) :
    ∃ (m : ℕ) (R : SampleDomain → Fin m), Uniform2 R ∧ Indep (residueLiftMap p X) R ∧
      Setoid.ker (pair2 (residueLiftMap p X) R) = Setoid.ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ Fintype.card w.D := by
  classical
  have hPN : (p.1.P : ℕ) ∣ N := by
    obtain ⟨k, hk⟩ := K.gamma_is_prime_power
    have hKNeZero : k ≠ 0 := by
      rintro rfl
      rw [hk, pow_zero] at hΓ
      exact lt_irrefl _ hΓ
    have h1 : (p.1.P : ℕ) ∣ K.Γ := by
      rw [hk]
      exact dvd_pow_self _ hKNeZero
    exact h1.trans ((dvd_pow_self _ two_ne_zero).trans hN.2.1)
  let φ : ResidueVector w.D N →+ algClosureZMod p.1.P :=
    { toFun := fun x => ∑ c, ZMod.castHom hPN (algClosureZMod p.1.P) (x c) * p.1.ι (w.galoisConjugateBasis 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, residueLiftMap p X o = φ (X o) := by
    intro o
    simp only [residueLiftMap, Setup2.galoisIntegerLift, lift2, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : ResidueVector w.D N →+ φ.range := φ.rangeRestrict
  let E : SampleDomain → φ.range := fun o => f (X o)
  have hE : Uniform2 E := hX.comp (uniform_fibers_surjective_add_hom f φ.rangeRestrict_surjective)
  have hPointwiseEqE : ∀ o, residueLiftMap p X o = (E o : algClosureZMod p.1.P) := fun o => hcap o
  have hCopySumCardPos : 0 < Fintype.card (ResidueVector w.D N) := Fintype.card_pos_iff.2 ⟨X (Classical.arbitrary SampleDomain)⟩
  have hRangeCardPos : 0 < Fintype.card φ.range := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary SampleDomain)⟩
  have hFiberCardMulRange : ∀ d, Fintype.card {a // f a = d} * Fintype.card φ.range = Fintype.card (ResidueVector w.D N) := by
    intro d
    have h1 : prob (fun ω => E ω = d) = 1 / Fintype.card φ.range := hE.2 d
    rw [prob_uniform_pred hX (fun a => f a = d), FiniteEntropy.prob] at h1
    rw [Fintype.card_subtype]
    have hCopySumCardCastPos : (0 : ℝ) < Fintype.card (ResidueVector w.D N) := by exact_mod_cast hCopySumCardPos
    have hRangeCardCastPos : (0 : ℝ) < Fintype.card φ.range := by exact_mod_cast hRangeCardPos
    rw [div_eq_div_iff hCopySumCardCastPos.ne' hRangeCardCastPos.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := Fintype.card (ResidueVector w.D N) / Fintype.card φ.range with hmEq2
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hRangeCardPos.ne' (hFiberCardMulRange d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : ResidueVector w.D N ≃ φ.range × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  set R : SampleDomain → Fin m := fun ω => (Φ (X ω)).2 with hRDef
  have hp : pair2 E R = fun ω => Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : Uniform2 (pair2 E R) := by
    rw [hp]
    exact Locality.nondegenerate_comp_equiv hX Φ
  obtain ⟨-, hR, hIndep⟩ := nondegenerate_pair_iff.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine hIndep.mono ?_ (factors_through_self R)
    intro ω ω' h
    rw [hPointwiseEqE, hPointwiseEqE, h]
  · ext ω ω'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      simp only [pair2, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [hPointwiseEqE, hPointwiseEqE] at this
      exact this
    · intro h
      simp only [pair2, Prod.mk.injEq]
      exact ⟨by rw [hPointwiseEqE, hPointwiseEqE]; simp only [E, h], by simp only [hRDef, h]⟩
  · have h1 : m ≤ Fintype.card (ResidueVector w.D N) := Nat.div_le_self _ _
    have h2 : Fintype.card (ResidueVector w.D N) = N ^ Fintype.card w.D := by
      rw [Fintype.card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end ZeroEstimates.Field.Quantitative2.LowerBound.BlockCancellation
