import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

variable {g : ℕ}

private def conjSub (R : Type) [CommRing R] (γ : Sp g) : Mat g R → Mat g R :=
  fun b => AdR R γ b - b

private def conjSubSpan (R : Type) [Field R] [CharZero R] (Γ : Subgroup (Sp g)) :
    Submodule ℚ (Mat g R → Mat g R) :=
  Submodule.span ℚ (conjSub R '' (Γ : Set (Sp g)))

private def adjointMap (R : Type) [Field R] [CharZero R] (a : Mat g ℚ) : Mat g R → Mat g R :=
  fun b => a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R)

private lemma map_ratCast_eq (R : Type) [Field R] [CharZero R] (a : Mat g ℚ) :
    a.map (Rat.cast : ℚ → R) = (Rat.castHom R).mapMatrix a := rfl

private lemma spR_mul (R : Type) [CommRing R] (γ δ : Sp g) :
    spR R (γ * δ) = spR R γ * spR R δ := by
  show (γ.1 * δ.1).map (Int.castRingHom R) = γ.1.map (Int.castRingHom R) * δ.1.map (Int.castRingHom R)
  exact Matrix.map_mul

private lemma adR_mul (R : Type) [CommRing R] (γ δ : Sp g) (b : Mat g R) :
    AdR R (γ * δ) b = AdR R γ (AdR R δ b) := by
  simp only [AdR, _root_.mul_inv_rev, spR_mul, Matrix.mul_assoc]

private lemma adR_add (R : Type) [CommRing R] (γ : Sp g) (x y : Mat g R) :
    AdR R γ (x + y) = AdR R γ x + AdR R γ y := by
  simp only [AdR, Matrix.mul_add, Matrix.add_mul]

private lemma adR_smul (R : Type) [Field R] [CharZero R] (γ : Sp g) (q : ℚ) (x : Mat g R) :
    AdR R γ (q • x) = q • AdR R γ x := by
  simp only [AdR, ← Rat.cast_smul_eq_qsmul R, Matrix.mul_smul, Matrix.smul_mul]

private lemma conjSub_comp (R : Type) [CommRing R] (γ δ : Sp g) :
    conjSub R γ ∘ conjSub R δ = conjSub R (γ * δ) - conjSub R γ - conjSub R δ := by
  funext b
  simp only [Function.comp_apply, Pi.sub_apply, conjSub, adR_mul]
  rw [show AdR R γ (AdR R δ b - b) = AdR R γ (AdR R δ b) - AdR R γ b by
    simp only [AdR, Matrix.mul_sub, Matrix.sub_mul]]
  abel

private lemma conjSubSpan_comp (R : Type) [Field R] [CharZero R] (Γ : Subgroup (Sp g))
    {f h : Mat g R → Mat g R} (hf : f ∈ conjSubSpan R Γ) (hh : h ∈ conjSubSpan R Γ) :
    f ∘ h ∈ conjSubSpan R Γ := by
  have generator : ∀ γ ∈ Γ, conjSub R γ ∘ h ∈ conjSubSpan R Γ := by
    intro γ hγ
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, hδ, rfl⟩ := hx
      rw [conjSub_comp]
      exact sub_mem (sub_mem (Submodule.subset_span ⟨_, Γ.mul_mem hγ hδ, rfl⟩)
        (Submodule.subset_span ⟨_, hγ, rfl⟩)) (Submodule.subset_span ⟨_, hδ, rfl⟩)
    | zero =>
      have hzero : conjSub R γ ∘ (0 : Mat g R → Mat g R) = 0 := by
        funext b
        simp [conjSub, AdR]
      rw [hzero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have hadd : conjSub R γ ∘ (x + y) = conjSub R γ ∘ x + conjSub R γ ∘ y := by
        funext b
        simp only [Function.comp_apply, Pi.add_apply, conjSub, adR_add]
        abel
      rw [hadd]
      exact add_mem hx hy
    | smul q x _ hx =>
      have hsmul : conjSub R γ ∘ (q • x) = q • (conjSub R γ ∘ x) := by
        funext b
        simp only [Function.comp_apply, Pi.smul_apply, conjSub, adR_smul, smul_sub]
      rw [hsmul]
      exact Submodule.smul_mem _ q hx
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    exact generator γ hγ
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

private lemma adSpan_iff (R : Type) [Field R] [CharZero R] (Γ : Subgroup (Sp g)) (a : Mat g ℚ) :
    AdSpan R Γ a ↔ adjointMap R a ∈ conjSubSpan R Γ := by
  constructor
  · rintro ⟨s, c, hs, h⟩
    have hsum : adjointMap R a = ∑ γ ∈ s, c γ • conjSub R γ := by
      funext b
      rw [Finset.sum_apply]
      refine (h b).trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hs γ hγ, rfl⟩)
  · intro h
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 h
    refine ⟨l.support, l, fun γ hγ => (Finsupp.mem_supported ℚ l).1 hl (Finset.mem_coe.2 hγ),
      fun b => ?_⟩
    have hb := congrFun hlx b
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hb
    refine hb.symm.trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
    rfl

private lemma adjointMap_add (R : Type) [Field R] [CharZero R] (a a' : Mat g ℚ) :
    adjointMap R (a + a') = adjointMap R a + adjointMap R a' := by
  funext b
  simp only [adjointMap, map_ratCast_eq, map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma adjointMap_smul (R : Type) [Field R] [CharZero R] (q : ℚ) (a : Mat g ℚ) :
    adjointMap R (q • a) = q • adjointMap R a := by
  have hcast : (q • a).map (Rat.cast : ℚ → R) = (q : R) • a.map (Rat.cast : ℚ → R) := by
    ext i j
    simp
  funext b
  simp only [adjointMap, hcast, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Rat.cast_smul_eq_qsmul R]

private lemma adjointMap_commutator (R : Type) [Field R] [CharZero R] (a a' : Mat g ℚ) :
    adjointMap R (a * a' - a' * a) =
      adjointMap R a ∘ adjointMap R a' - adjointMap R a' ∘ adjointMap R a := by
  funext b
  simp only [adjointMap, map_ratCast_eq, map_sub, map_mul, Function.comp_apply, Pi.sub_apply]
  noncomm_ring

private lemma inSymplecticLie_commutator {a a' : Mat g ℚ} (ha : InSymplecticLieAlgebra a) (ha' : InSymplecticLieAlgebra a') :
    InSymplecticLieAlgebra (a * a' - a' * a) := by
  unfold InSymplecticLieAlgebra at *
  have left : aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a) := eq_neg_of_add_eq_zero_left ha
  have right : a'ᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a') := eq_neg_of_add_eq_zero_left ha'
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, left, right, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, right, left]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private def adSpanSubalgebra (Γ : Subgroup (Sp g)) : LieSubalgebra ℚ (Mat g ℚ) where
  carrier := {a | InSymplecticLieAlgebra a ∧ AdSpan ℚ Γ a}
  add_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    refine ⟨?_, ?_⟩
    · unfold InSymplecticLieAlgebra at *
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add,
        show aᵀ * J (Fin g) ℚ + a'ᵀ * J (Fin g) ℚ + (J (Fin g) ℚ * a + J (Fin g) ℚ * a') =
          (aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a) + (a'ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a') by abel,
        ha, ha', add_zero]
    · rw [adSpan_iff] at *
      rw [adjointMap_add]
      exact add_mem hs hs'
  zero_mem' := by
    refine ⟨by simp [InSymplecticLieAlgebra], ?_⟩
    rw [adSpan_iff]
    have hzero : adjointMap ℚ (0 : Mat g ℚ) = 0 := by
      funext b
      simp [adjointMap]
    rw [hzero]
    exact zero_mem _
  smul_mem' := by
    rintro q a ⟨ha, hs⟩
    refine ⟨?_, ?_⟩
    · unfold InSymplecticLieAlgebra at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]
    · rw [adSpan_iff] at *
      rw [adjointMap_smul]
      exact Submodule.smul_mem _ q hs
  lie_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    rw [Ring.lie_def]
    refine ⟨inSymplecticLie_commutator ha ha', ?_⟩
    rw [adSpan_iff] at *
    rw [adjointMap_commutator]
    exact sub_mem (conjSubSpan_comp ℚ Γ hs hs') (conjSubSpan_comp ℚ Γ hs' hs)

private lemma map_ratCast_adR (R : Type) [Field R] [CharZero R] (γ : Sp g) (b : Mat g ℚ) :
    (AdR ℚ γ b).map (Rat.cast : ℚ → R) = AdR R γ (b.map (Rat.cast : ℚ → R)) := by
  have hsp : ∀ δ : Sp g, (spR ℚ δ).map (Rat.cast : ℚ → R) = spR R δ := by
    intro δ
    ext i j
    simp [spR]
  simp only [AdR, map_ratCast_eq, map_mul] at hsp ⊢
  rw [hsp, hsp]

private lemma adSpan_extend (R : Type) [Field R] [CharZero R] (Γ : Subgroup (Sp g)) (a : Mat g ℚ)
    (h : AdSpan ℚ Γ a) : AdSpan R Γ a := by
  obtain ⟨s, c, hs, hq⟩ := h
  refine ⟨s, c, hs, fun b => ?_⟩
  set A := a.map (Rat.cast : ℚ → R)
  let F : Mat g R →ₗ[R] Mat g R := LinearMap.mulLeft R A - LinearMap.mulRight R A -
    ∑ γ ∈ s, (c γ : R) • (LinearMap.mulLeft R (spR R γ) ∘ₗ LinearMap.mulRight R (spR R γ⁻¹) -
      LinearMap.id)
  have hF : ∀ x, F x = A * x - x * A - ∑ γ ∈ s, (c γ : R) • (AdR R γ x - x) := by
    intro x
    simp [F, AdR, LinearMap.sum_apply, Matrix.mul_assoc]
  have hunit : ∀ i j, F (single i j 1) = 0 := by
    intro i j
    have hq' := congrArg (Rat.castHom R).mapMatrix (hq (single i j 1))
    have hself : (Rat.castHom ℚ).mapMatrix a = a := by
      ext k l
      simp
    have hsingle : (Rat.castHom R).mapMatrix (single i j (1 : ℚ)) = single i j 1 := by
      ext k l
      simp only [RingHom.mapMatrix_apply, single_apply, Matrix.map_apply]
      split_ifs <;> simp
    have hsmul : ∀ (q : ℚ) (M : Mat g ℚ),
        (Rat.castHom R).mapMatrix (q • M) = (q : R) • (Rat.castHom R).mapMatrix M := by
      intro q M
      ext k l
      simp
    have hconj : ∀ (γ : Sp g) (M : Mat g ℚ),
        (Rat.castHom R).mapMatrix (AdR ℚ γ M) = AdR R γ ((Rat.castHom R).mapMatrix M) :=
      fun γ M => map_ratCast_adR R γ M
    simp only [map_ratCast_eq, map_sub, map_mul, map_sum, hself, Rat.cast_id, hsmul, hconj,
      hsingle] at hq'
    rw [hF, sub_eq_zero]
    exact hq'
  have hzero : F b = 0 := by
    rw [Matrix.matrix_eq_sum_single b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show single i j (b i j) = b i j • single i j (1 : R) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]
  rw [hF] at hzero
  exact sub_eq_zero.1 hzero

theorem rational_adjoint_span_lieSubalgebra : A1c := by
  intro g Γ
  exact ⟨⟨adSpanSubalgebra Γ, fun a => Iff.rfl⟩,
    fun a ha => ⟨adSpan_extend ℝ Γ a ha, adSpan_extend ℂ Γ a ha⟩⟩

end SiegelZilberPink.AxSchanuelOnArc
