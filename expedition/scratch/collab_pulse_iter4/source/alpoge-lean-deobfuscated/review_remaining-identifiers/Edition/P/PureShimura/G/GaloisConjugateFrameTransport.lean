/- Reading edition
Shows how rational matrices commute with field automorphisms and conjugation on complex
frames, transports frame data along Lie-compatible maps, and proves a nonzero frame vector
yields a nonvanishing weight.
-/

import P.PureShimura.R.RationalLieLatticeTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Top.U
open Matrix Complex PureShimura2.L PureShimura2.Lie
variable {n m r : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {α : Matrix (Fin m) (Fin n) ℚ} {J : Vec2 n ℝ} {J' : Vec2 m ℝ} {E : TriBits}
  {A : Matrix (Fin r) (Fin r) ℤ} {U : RationalSubspace n}

theorem signMatrix (σ : ℂ ≃+* ℂ) (v : Vec2 n ℂ) : σ ∘ (hqMem3 ℂ α *ᵥ v) = hqMem3 ℂ α *ᵥ (σ ∘ v) :=
  funext fun i => by simp [hqMem3, mulVec, dotProduct]
theorem intStep (v : Vec2 n ℂ) : star (hqMem3 ℂ α *ᵥ v) = hqMem3 ℂ α *ᵥ star v := funext fun i => by simp [hqMem3, mulVec, dotProduct]
theorem span_image_map {R : Type} [Field R] [CharZero R] : Submodule.span R (padicVal R '' (U.map α.mulVecLin : RationalSubspace m)) =
    (Submodule.span R (padicVal R '' U)).map (hqMem3 R α).mulVecLin := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [mulVecLin_apply, ratCastMatrix_mulVec]
theorem transport_along_embedding (P : RationalSlTwoFrame L J E A U) (h : IsAdjointIntertwiner L L' α) (hIndexJ : realMatrix α * ad L ℝ J = ad L' ℝ J' * realMatrix α) (ne : ∀ i, hqMem3 ℂ α *ᵥ P.e i ≠ 0)
    {U' : RationalSubspace m} (e : U.map α.mulVecLin = U') : ∃ P' : RationalSlTwoFrame L' J' E A U', P'.μ = P.μ ∧ (P.IsGaloisCompatible2 → P'.IsGaloisCompatible2) := by
  subst e
  have b : ∀ x y, monoElt L' ℂ (hqMem3 ℂ α *ᵥ x) (hqMem3 ℂ α *ᵥ y) = hqMem3 ℂ α *ᵥ monoElt L ℂ x y := fun x y => ((h.splitting_map ℂ).monoElt x y).symm
  have j : ∀ y, monoElt L' ℂ (permutationTags J') (hqMem3 ℂ α *ᵥ y) = hqMem3 ℂ α *ᵥ monoElt L ℂ (permutationTags J) y := fun y => by
    have q : hqMem3 ℂ α = (realMatrix α).map ofRealHom := Matrix.ext fun _ _ => by simp [hqMem3, realMatrix]
    have := congrArg (fun M => M.map ofRealHom) hIndexJ
    simp only [Matrix.map_mul, ← q] at this
    rw [monoElt, monoElt, mulVec_mulVec, mulVec_mulVec, ad_complexify, ad_complexify]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : Vec2 n ℂ, (∀ k, v k ∈ E) → ∀ k, (hqMem3 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (hqMem3 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => hqMem3 ℂ α *ᵥ P.e i, fun i => hqMem3 ℂ α *ᵥ P.f i, P.c, P.μ, P.isActiveSlot, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_⟩
  · rw [intStep, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [signMatrix, j, P.third_joint_of_generation_and_bounds, mulVec_smul]
  · rw [b, b, signMatrix, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (span_image_map (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (signMatrix σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (signMatrix σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [signMatrix, b]
    exact P.defectIdeal _ (c W a) u σ k l
  · simp only [signMatrix, b, a k l, mulVec_zero, and_self]

namespace EndomorphismLevelData
variable (P : RationalSlTwoFrame L J E A U)
include P
theorem sub2 : ∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U := fun x a y b => by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have := P.gen.1.1 (padicVal ℂ x) (Submodule.subset_span ⟨x, a, rfl⟩) (padicVal ℂ y) (Submodule.subset_span ⟨y, b, rfl⟩)
  rw [monoElt, ad_ratCast_eq_ratCastMatrix_ad, ratCastMatrix_mulVec] at this
  exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e _)).mp (mem_span_iff_functionals.1 this φ)
theorem perm_apply_eq_of_fixes_torsion {β : SquareMatrix n ℚ} (h : ∀ x ∈ U, β *ᵥ x = x) (i : Fin r) : hqMem3 ℂ β *ᵥ P.e i = P.e i :=
  Submodule.span_le (p := LinearMap.eqLocus (hqMem3 ℂ β).mulVecLin LinearMap.id).2
    (by rintro _ ⟨x, a, rfl⟩; exact (ratCastMatrix_mulVec β x).trans (congrArg _ (h x a))) (P.gen.1.2 (RingEquiv.refl ℂ) i)
theorem discriminant_ne_zero_of_adjoint (σ : ℂ ≃+* ℂ) (i : Fin r) : σ ∘ P.e i ≠ 0 := fun h =>
  (P.mem i).1 (funext fun k => σ.map_eq_zero_iff.1 (congrFun h k))
theorem conj (σ σ' : ℂ ≃+* ℂ) (h : ∀ a ∈ E, σ' a = star (σ a)) : P.μ σ' = -P.μ σ := funext fun i => by
  have e : σ' ∘ P.e i = star (σ ∘ P.e i) := funext fun k => h _ ((P.mem i).2.1 k).1
  have s : monoElt L ℂ (permutationTags J) (star (σ ∘ P.e i)) = star (monoElt L ℂ (permutationTags J) (σ ∘ P.e i)) := funext fun k => by
    simp [monoElt, ad_complexify, mulVec, dotProduct]
  rw [P.third_joint_of_generation_and_bounds, star_smul, ← e, P.third_joint_of_generation_and_bounds] at s
  have := smul_left_injective ℂ (discriminant_ne_zero_of_adjoint P σ' i) s
  have t : I * (P.μ σ' i : ℂ) = I * ((-P.μ σ i : ℤ) : ℂ) := by simpa using this
  exact Int.cast_injective (mul_left_cancel₀ I_ne_zero t)
end EndomorphismLevelData
theorem exists_weight_coord_ne_zero (P : RationalSlTwoFrame L J E A ⊤) (a : J ∈ periodPoints2 L) (b : J ≠ 0) : ∃ σ, P.μ σ ≠ 0 := not_forall.1 fun h => b (by
  have : _ ≤ LinearMap.ker (ad L ℂ (permutationTags J)).mulVecLin := P.gen.2 ⟨fun x u y v => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [monoElt, base_scale_input, u, v, ad_zero, zero_mulVec, mulVec_zero, add_zero], fun σ i => (P.third_joint_of_generation_and_bounds σ i).trans (by simp [h])⟩
  have z : permutationTags J = 0 := eq_zero_of_ad_eq_zero a (ext_of_mulVec_single fun i =>
    (LinearMap.mem_ker.1 (this (mem_span_iff_functionals.2 fun _ => trivial))).trans (zero_mulVec _).symm)
  exact funext fun i => ofReal_eq_zero.1 (congrFun z i))
end PureShimura2.Top.U
