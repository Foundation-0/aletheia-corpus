/- Reading edition
Constructs a Cartan root-space decomposition and Lagrange spectral projections for a
regular semisimple rational automorphism of a complex Lie algebra, bounding projection
denominators to build an algebraic root frame.
-/

import Mathlib
import P.PureShimura.R.RootSystemBlocksAndLocalBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix PureShimura2.L LieModule LieAlgebra

section Relations2
variable {n : ℕ} (L : LieLattice2 n)

def ComplexLieAlgebra (_L : LieLattice2 n) : Type := Fin n → ℂ
instance ComplexLieAlgebra.addCommGroup3 : AddCommGroup (ComplexLieAlgebra L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance ComplexLieAlgebra.nat_mod2 : Module ℂ (ComplexLieAlgebra L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance ComplexLieAlgebra.instFiniteDimensional2 : FiniteDimensional ℂ (ComplexLieAlgebra L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def ComplexLieAlgebra.v : ComplexLieAlgebra L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance ComplexLieAlgebra.hModLoc : LieRing (ComplexLieAlgebra L) :=
  { ComplexLieAlgebra.addCommGroup3 L with
    bracket := fun x y => (ComplexLieAlgebra.v L).symm (ad L ℂ (ComplexLieAlgebra.v L x) *ᵥ ComplexLieAlgebra.v L y)
    add_lie := fun x y z => by
      apply (ComplexLieAlgebra.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, ad_add, add_mulVec]
    lie_add := fun x y z => by
      apply (ComplexLieAlgebra.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (ComplexLieAlgebra.v L).injective
      simp only [map_zero, ad_mulVec_self]
    leibniz_lie := fun x y z => by
      apply (ComplexLieAlgebra.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact base_scale_input (L := L) _ _ _ }
instance ComplexLieAlgebra.la : LieAlgebra ℂ (ComplexLieAlgebra L) :=
  { ComplexLieAlgebra.nat_mod2 L with
    lie_smul := fun c x y => by
      apply (ComplexLieAlgebra.v L).injective
      show ComplexLieAlgebra.v L ((ComplexLieAlgebra.v L).symm (ad L ℂ (ComplexLieAlgebra.v L x) *ᵥ ComplexLieAlgebra.v L (c • y))) =
        ComplexLieAlgebra.v L (c • (ComplexLieAlgebra.v L).symm (ad L ℂ (ComplexLieAlgebra.v L x) *ᵥ ComplexLieAlgebra.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem ComplexLieAlgebra.monoElt (x y : ComplexLieAlgebra L) : ComplexLieAlgebra.v L ⁅x, y⁆ = ad L ℂ (ComplexLieAlgebra.v L x) *ᵥ ComplexLieAlgebra.v L y :=
  LinearEquiv.apply_symm_apply _ _

theorem ComplexLieAlgebra.bounded_generated_field_properties (x y : ComplexLieAlgebra L) : killingForm ℂ (ComplexLieAlgebra L) x y = ComplexLieAlgebra.v L x ⬝ᵥ killingMatrix2 L ℂ *ᵥ ComplexLieAlgebra.v L y := by
  rw [killingForm_apply_apply, killing_eq_trace_ad_mul]
  have h : (LieAlgebra.ad ℂ (ComplexLieAlgebra L) x ∘ₗ LieAlgebra.ad ℂ (ComplexLieAlgebra L) y) =
      (ComplexLieAlgebra.v L).symm.conj (Matrix.toLin' (ad L ℂ (ComplexLieAlgebra.v L x) * ad L ℂ (ComplexLieAlgebra.v L y))) := by
    apply LinearMap.ext; intro w
    apply (ComplexLieAlgebra.v L).injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, ComplexLieAlgebra.monoElt, mulVec_mulVec]
  rw [h, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem ComplexLieAlgebra.isKilling_of_det_ne_zero (hk : (killingMatrix2 L ℂ).det ≠ 0) : LieAlgebra.IsKilling ℂ (ComplexLieAlgebra L) := by
  refine ⟨?_⟩
  ext x
  rw [LieIdeal.mem_killingCompl]
  constructor
  · intro h
    have h1 : killingMatrix2 L ℂ *ᵥ ComplexLieAlgebra.v L x = 0 := by
      funext i
      have := h ((ComplexLieAlgebra.v L).symm (Pi.single i 1)) (LieSubmodule.mem_top _)
      rw [ComplexLieAlgebra.bounded_generated_field_properties, LinearEquiv.apply_symm_apply] at this
      simpa [dotProduct, Pi.single_apply] using this
    have hu : IsUnit (killingMatrix2 L ℂ).det := isUnit_iff_ne_zero.2 hk
    have : ComplexLieAlgebra.v L x = 0 := by
      have e : (killingMatrix2 L ℂ)⁻¹ *ᵥ (killingMatrix2 L ℂ *ᵥ ComplexLieAlgebra.v L x) = ComplexLieAlgebra.v L x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [← e, h1, mulVec_zero]
    refine (LieSubmodule.mem_bot x).2 ?_
    exact (ComplexLieAlgebra.v L).injective (this.trans (map_zero _).symm)
  · intro h y _
    rw [(LieSubmodule.mem_bot x).1 h, map_zero]

end Relations2

section Decomp
variable {n : ℕ} (L : LieLattice2 n)

structure RootSpaceDecomp (T : Submodule ℂ (Fin n → ℂ)) (m : ℕ) (z : Fin m → Fin n → ℂ) (α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ) : Prop where
  exists_fourth_roots : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0
  lieCenter : ∀ y, (∀ s ∈ T, ad L ℂ s *ᵥ y = 0) → y ∈ T
  norm_charpoly_root_le : ∀ s ∈ T, ∀ i, ad L ℂ s *ᵥ z i = α i s • z i
  height_bound_of_growth_and_placement : ∀ y, ∃ c : Fin m → ℂ, y - ∑ i, c i • z i ∈ T
  ind : ∀ c : Fin m → ℂ, ∑ i, c i • z i ∈ T → c = 0

variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem TaggedMatrixRank.sum_single_smul (i : Fin m) (a : ℂ) (w : Fin m → Fin n → ℂ) :
    ∑ k, (Pi.single i a : Fin m → ℂ) k • w k = a • w i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem RootSpaceDecomp.eq_zero_of_smul_rootVector_mem (hd : RootSpaceDecomp L T m z α) (i : Fin m) (a : ℂ) (h : a • z i ∈ T) : a = 0 := by
  have := congrFun (hd.ind (Pi.single i a) (by rwa [TaggedMatrixRank.sum_single_smul])) i
  simpa using this

theorem RootSpaceDecomp.eq_zero_of_add_smul_mem (hd : RootSpaceDecomp L T m z α) {i j : Fin m} (hij : i ≠ j) (a b : ℂ) (h : a • z i + b • z j ∈ T) :
    a = 0 ∧ b = 0 := by
  have e := hd.ind (Pi.single i a + Pi.single j b) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, TaggedMatrixRank.sum_single_smul]; exact h)
  have e1 := congrFun e i
  have e2 := congrFun e j
  simp [hij, Ne.symm hij] at e1 e2
  exact ⟨e1, e2⟩

theorem RootSpaceDecomp.rootVector_ne_zero (hd : RootSpaceDecomp L T m z α) (i : Fin m) : z i ≠ 0 := by
  intro h0
  have := hd.eq_zero_of_smul_rootVector_mem i 1 (by rw [one_smul, h0]; exact T.zero_mem)
  exact one_ne_zero this

theorem RootSpaceDecomp.nz (hd : RootSpaceDecomp L T m z α) (i : Fin m) : ∃ s ∈ T, α i s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hz : z i ∈ T := hd.lieCenter _ fun s hs => by rw [hd.norm_charpoly_root_le s hs i, hc s hs, zero_smul]
  exact one_ne_zero (hd.eq_zero_of_smul_rootVector_mem i 1 (by rwa [one_smul]))

def torusSubalgebra (exists_fourth_roots : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : LieSubalgebra ℂ (ComplexLieAlgebra L) :=
  { T.comap (ComplexLieAlgebra.v L).toLinearMap with
    lie_mem' := fun {a b} ha hb => by
      show ComplexLieAlgebra.v L ⁅a, b⁆ ∈ T
      rw [ComplexLieAlgebra.monoElt, exists_fourth_roots (ComplexLieAlgebra.v L a) ha (ComplexLieAlgebra.v L b) hb]; exact T.zero_mem }

theorem torusSubalgebra.mem_genWeightSpace2 (exists_fourth_roots : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) (a : ComplexLieAlgebra L) :
    a ∈ torusSubalgebra (L := L) exists_fourth_roots ↔ ComplexLieAlgebra.v L a ∈ T := Iff.rfl

instance torusSubalgebra.instIsLieAbelian (exists_fourth_roots : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : IsLieAbelian (torusSubalgebra (L := L) exists_fourth_roots) :=
  ⟨fun a b => by
    apply Subtype.ext
    apply (ComplexLieAlgebra.v L).injective
    rw [LieSubalgebra.coe_bracket, ComplexLieAlgebra.monoElt, exists_fourth_roots (ComplexLieAlgebra.v L a) a.2 (ComplexLieAlgebra.v L b) b.2]
    simp⟩

theorem RootSpaceDecomp.isCartan (hd : RootSpaceDecomp L T m z α) : (torusSubalgebra hd.exists_fourth_roots).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  obtain ⟨c, hc⟩ := hd.height_bound_of_growth_and_placement (ComplexLieAlgebra.v L x)
  have key : ∀ i, ∀ s ∈ T, c i * α i s = 0 := by
    intro i s hs
    have h1 := hx ((ComplexLieAlgebra.v L).symm s) (by rw [torusSubalgebra.mem_genWeightSpace2, LinearEquiv.apply_symm_apply]; exact hs)
    rw [torusSubalgebra.mem_genWeightSpace2, ComplexLieAlgebra.monoElt, LinearEquiv.apply_symm_apply, ad_mul_vec_antisymm] at h1
    have h2 : ad L ℂ s *ᵥ ComplexLieAlgebra.v L x ∈ T := by simpa using T.neg_mem h1
    have h3 : ad L ℂ s *ᵥ ComplexLieAlgebra.v L x = ∑ i, (c i * α i s) • z i := by
      have : ComplexLieAlgebra.v L x = (ComplexLieAlgebra.v L x - ∑ i, c i • z i) + ∑ i, c i • z i := by abel
      rw [this, mulVec_add, hd.exists_fourth_roots _ hs _ hc, zero_add, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hd.norm_charpoly_root_le s hs i, smul_smul]
    rw [h3] at h2
    exact congrFun (hd.ind _ h2) i
  have c0 : c = 0 := by
    funext i
    obtain ⟨s, hs, hNonzero⟩ := hd.nz i
    exact (mul_eq_zero.1 (key i s hs)).resolve_right hNonzero
  rw [torusSubalgebra.mem_genWeightSpace2]
  simpa [c0] using hc

theorem RootSpaceDecomp.mem_genWeightSpace2 (hd : RootSpaceDecomp L T m z α) (χ : torusSubalgebra hd.exists_fourth_roots → ℂ) (i : Fin m) (hχ : ∀ h, χ h = α i (ComplexLieAlgebra.v L h)) :
    (ComplexLieAlgebra.v L).symm (z i) ∈ genWeightSpace (ComplexLieAlgebra L) χ := by
  rw [mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, hχ]
  apply (ComplexLieAlgebra.v L).injective
  rw [map_sub, map_smul, LieSubalgebra.coe_bracket_of_module, ComplexLieAlgebra.monoElt, LinearEquiv.apply_symm_apply, map_zero,
    hd.norm_charpoly_root_le (ComplexLieAlgebra.v L h) h.2 i, sub_self]

def RootSpaceDecomp.rootWeight (hd : RootSpaceDecomp L T m z α) (i : Fin m) : Weight ℂ (torusSubalgebra hd.exists_fourth_roots) (ComplexLieAlgebra L) where
  toFun h := α i (ComplexLieAlgebra.v L h)
  genWeightSpace_ne_bot' := by
    intro h0
    have h1 := hd.mem_genWeightSpace2 _ i fun _ => rfl
    rw [h0, LieSubmodule.mem_bot] at h1
    apply hd.rootVector_ne_zero i
    simpa using congrArg (ComplexLieAlgebra.v L) h1

theorem RootSpaceDecomp.weight_apply2 (hd : RootSpaceDecomp L T m z α) (i : Fin m) (h : torusSubalgebra hd.exists_fourth_roots) : hd.rootWeight i h = α i (ComplexLieAlgebra.v L h) := rfl

theorem RootSpaceDecomp.weight_isNonZero (hd : RootSpaceDecomp L T m z α) (i : Fin m) : (hd.rootWeight i).IsNonZero := by
  intro h0
  obtain ⟨s, hs, hNonzero⟩ := hd.nz i
  have := congrFun h0 ⟨(ComplexLieAlgebra.v L).symm s, by rw [torusSubalgebra.mem_genWeightSpace2, LinearEquiv.apply_symm_apply]; exact hs⟩
  apply hNonzero
  simpa [RootSpaceDecomp.weight_apply2] using this

end Decomp

section Roots
open LieAlgebra.IsKilling

theorem TaggedMatrixRank.mono_of_le2 {K BoxInputIndex : Type} [Field K] [CharZero K] [LieRing BoxInputIndex] [LieAlgebra K BoxInputIndex] [LieAlgebra.IsKilling K BoxInputIndex]
    [FiniteDimensional K BoxInputIndex] {H : LieSubalgebra K BoxInputIndex} [H.IsCartanSubalgebra] [IsTriangularizable K H BoxInputIndex]
    (α β : Weight K H BoxInputIndex) (hα : α.IsNonZero) : chainLength α β + 1 ≤ Module.finrank K BoxInputIndex := by
  classical
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → (H → K) := fun k => (k : ℤ) • (α : H → K) + β
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨h, hh⟩ : ∃ h, α h ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hα (funext hc)
    have := congrFun hab h
    simp only [f, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, add_left_inj] at this
    have e : ((a : ℤ) : K) = (b : ℤ) := mul_right_cancel₀ hh this
    exact Subtype.ext (by exact_mod_cast e)
  have hind : iSupIndep fun k => ((genWeightSpace BoxInputIndex (f k) : LieSubmodule K H BoxInputIndex) : Submodule K BoxInputIndex) :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace (R := K) (L := H) (M := BoxInputIndex))).comp hf
  have hNonzero : ∀ k, ((genWeightSpace BoxInputIndex (f k) : LieSubmodule K H BoxInputIndex) : Submodule K BoxInputIndex) ≠ ⊥ := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    have := (rootSpace_zsmul_add_ne_bot_iff α β hα k).2 ⟨hk.2, by omega⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have h1 := hind.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hNonzero), Fintype.card_coe, Int.card_Icc] at h1
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega

variable {n : ℕ} {L : LieLattice2 n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem RootSpaceDecomp.inj (hd : RootSpaceDecomp L T m z α) (hk : (killingMatrix2 L ℂ).det ≠ 0) (i j : Fin m) (h : ∀ s ∈ T, α i s = α j s) :
    i = j := by
  haveI := ComplexLieAlgebra.isKilling_of_det_ne_zero L hk
  haveI := hd.isCartan
  by_contra hij
  have h1 := finrank_rootSpace_eq_one (hd.rootWeight i) (hd.weight_isNonZero i)
  have hi : (ComplexLieAlgebra.v L).symm (z i) ∈ rootSpace (torusSubalgebra hd.exists_fourth_roots) (hd.rootWeight i) := hd.mem_genWeightSpace2 _ i fun _ => rfl
  have hj : (ComplexLieAlgebra.v L).symm (z j) ∈ rootSpace (torusSubalgebra hd.exists_fourth_roots) (hd.rootWeight i) :=
    hd.mem_genWeightSpace2 _ j fun x => by rw [RootSpaceDecomp.weight_apply2]; exact h _ x.2
  have hRootElemNeZero : (⟨_, hi⟩ : rootSpace (torusSubalgebra hd.exists_fourth_roots) (hd.rootWeight i)) ≠ 0 := by
    intro h0
    apply hd.rootVector_ne_zero i
    have := congrArg (fun x : rootSpace (torusSubalgebra hd.exists_fourth_roots) (hd.rootWeight i) => ComplexLieAlgebra.v L (x : ComplexLieAlgebra L)) h0
    simpa using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hRootElemNeZero).1 h1 ⟨_, hj⟩
  have e := congrArg (fun x : rootSpace (torusSubalgebra hd.exists_fourth_roots) (hd.rootWeight i) => ComplexLieAlgebra.v L (x : ComplexLieAlgebra L)) hc
  simp only [LieSubmodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply] at e
  have := hd.eq_zero_of_add_smul_mem hij c (-1) (by rw [e, neg_one_smul, add_neg_cancel]; exact T.zero_mem)
  exact one_ne_zero (neg_eq_zero.1 this.2)

theorem RootSpaceDecomp.root_pairing_bound (hd : RootSpaceDecomp L T m z α) (hk : (killingMatrix2 L ℂ).det ≠ 0) (i j : Fin m)
    (hneg : ∀ s ∈ T, α j s = -α i s) (hkf : z i ⬝ᵥ killingMatrix2 L ℂ *ᵥ z j ≠ 0) :
    α i (ad L ℂ (z i) *ᵥ z j) ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * α k (ad L ℂ (z i) *ᵥ z j) = a * α i (ad L ℂ (z i) *ᵥ z j) ∧
      |a| ≤ n := by
  haveI := ComplexLieAlgebra.isKilling_of_det_ne_zero L hk
  haveI := hd.isCartan
  set H := torusSubalgebra hd.exists_fourth_roots
  have he : (ComplexLieAlgebra.v L).symm (z i) ∈ rootSpace H (hd.rootWeight i) := hd.mem_genWeightSpace2 _ i fun _ => rfl
  have hf : (ComplexLieAlgebra.v L).symm (z j) ∈ rootSpace H (-(hd.rootWeight i)) :=
    hd.mem_genWeightSpace2 _ j fun x => by rw [Pi.neg_apply, RootSpaceDecomp.weight_apply2]; exact (hneg _ x.2).symm
  have hl := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
  obtain ⟨t, ht⟩ : ∃ t : H, t = (cartanEquivDual H).symm (hd.rootWeight i) := ⟨_, rfl⟩
  rw [← ht] at hl
  have hc : ad L ℂ (z i) *ᵥ z j = (z i ⬝ᵥ killingMatrix2 L ℂ *ᵥ z j) • ComplexLieAlgebra.v L (t : ComplexLieAlgebra L) := by
    have := congrArg (ComplexLieAlgebra.v L) hl
    rwa [ComplexLieAlgebra.monoElt, map_smul, ComplexLieAlgebra.bounded_generated_field_properties, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  have hti : hd.rootWeight i t ≠ 0 := by rw [ht]; exact root_apply_cartanEquivDual_symm_ne_zero (hd.weight_isNonZero i)
  have hAlphaAdEq : ∀ k, α k (ad L ℂ (z i) *ᵥ z j) = (z i ⬝ᵥ killingMatrix2 L ℂ *ᵥ z j) * hd.rootWeight k t := by
    intro k; rw [hc, map_smul, smul_eq_mul, RootSpaceDecomp.weight_apply2]
  refine ⟨by rw [hAlphaAdEq]; exact mul_ne_zero hkf hti, fun k => ?_⟩
  refine ⟨(chainLength (hd.rootWeight i) (hd.rootWeight k) : ℤ) - 2 * chainTopCoeff (hd.rootWeight i) (hd.rootWeight k), ?_, ?_⟩
  · have hApplyCoroot := apply_coroot_eq_cast' (hd.rootWeight i) (hd.rootWeight k)
    have hCorootEvalEq : (hd.rootWeight k) (coroot (hd.rootWeight i)) = 2 * (hd.rootWeight i t)⁻¹ * hd.rootWeight k t := by
      have hcd : coroot (hd.rootWeight i) = 2 • ((hd.rootWeight i) t)⁻¹ • t := by rw [ht]; rfl
      have e1 : (hd.rootWeight k) (coroot (hd.rootWeight i)) = Weight.toLinear ℂ H (ComplexLieAlgebra L) (hd.rootWeight k) (coroot (hd.rootWeight i)) := rfl
      have e2 : (hd.rootWeight k) t = Weight.toLinear ℂ H (ComplexLieAlgebra L) (hd.rootWeight k) t := rfl
      rw [e1, e2, hcd, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    rw [hAlphaAdEq, hAlphaAdEq, ← hApplyCoroot, hCorootEvalEq]
    field_simp
  · have h1 := TaggedMatrixRank.mono_of_le2 (hd.rootWeight i) (hd.rootWeight k) (hd.weight_isNonZero i)
    have h2 := chainTopCoeff_le_chainLength (hd.rootWeight i) (hd.rootWeight k)
    have h3 : Module.finrank ℂ (ComplexLieAlgebra L) = n := by
      show Module.finrank ℂ (Fin n → ℂ) = n
      simp
    rw [h3] at h1
    rw [abs_le]; constructor <;> omega

end Roots

section MinpolyRoots
open Polynomial
variable {n : ℕ}

theorem TaggedMatrixRank.pow_mulVec_of_eigenvec (Δ : SquareMatrix n ℂ) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) (k : ℕ) : (Δ ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem TaggedMatrixRank.aeval_mulVec_of_eigenvec (Δ : SquareMatrix n ℂ) (p : ℂ[X]) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) :
    aeval Δ p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      TaggedMatrixRank.pow_mulVec_of_eigenvec Δ h, smul_smul]

def TaggedMatrixRank.blockProjectionMatrix (Δ : SquareMatrix n ℂ) (S : Finset ℂ) (l : ℂ) : SquareMatrix n ℂ := aeval Δ (Lagrange.basis S id l)

theorem TaggedMatrixRank.sum_spectralProj_eq_one (Δ : SquareMatrix n ℂ) {S : Finset ℂ} (hS : S.Nonempty) : ∑ l ∈ S, TaggedMatrixRank.blockProjectionMatrix Δ S l = 1 := by
  simp only [TaggedMatrixRank.blockProjectionMatrix, ← map_sum]
  rw [Lagrange.sum_basis (Set.injOn_id _) hS, map_one]

theorem TaggedMatrixRank.sub_smul_mul_spectralProj_eq_zero (Δ : SquareMatrix n ℂ) {S : Finset ℂ} (hn : aeval Δ (Lagrange.nodal S id) = 0) {l : ℂ} (hl : l ∈ S) :
    (Δ - l • 1) * TaggedMatrixRank.blockProjectionMatrix Δ S l = 0 := by
  have e1 : Δ - l • 1 = aeval Δ (X - C l) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have e2 : (X - C l) * Lagrange.basis S id l = C (Lagrange.nodalWeight S id l) * Lagrange.nodal S id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hl, Lagrange.nodal_eq_mul_nodal_erase hl]
    have hx : (X - C l : ℂ[X]) ≠ 0 := X_sub_C_ne_zero l
    simp only [id_eq]
    rw [mul_div_cancel_left₀ _ hx]
    ring
  rw [e1, TaggedMatrixRank.blockProjectionMatrix, ← map_mul, e2, map_mul, hn, mul_zero]

theorem TaggedMatrixRank.blockProjection_mulVec_eigenvector (Δ : SquareMatrix n ℂ) {S : Finset ℂ} {l μ : ℂ} (hl : l ∈ S) (hμ : μ ∈ S) {v : Fin n → ℂ}
    (h : Δ *ᵥ v = μ • v) : TaggedMatrixRank.blockProjectionMatrix Δ S l *ᵥ v = if μ = l then v else 0 := by
  rw [TaggedMatrixRank.blockProjectionMatrix, TaggedMatrixRank.aeval_mulVec_of_eigenvec Δ _ h]
  split_ifs with hm
  · subst hm
    have := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ)) (Set.injOn_id _) hl
    simp only [id_eq] at this
    rw [this, one_smul]
  · have := Lagrange.eval_basis_of_ne (s := S) (v := id) (Ne.symm hm) hμ
    simp only [id] at this
    rw [this, zero_smul]

end MinpolyRoots

section Delta
open Polynomial
variable {n : ℕ} (δ : SquareMatrix n ℚ)

def TaggedMatrixRank.complexifiedMatrix : SquareMatrix n ℂ := δ.map (Rat.cast : ℚ → ℂ)
def TaggedMatrixRank.toFamily2 : Finset ℂ := ((minpoly ℚ δ).aroots ℂ).toFinset
def TaggedMatrixRank.E (l : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (TaggedMatrixRank.complexifiedMatrix δ - l • 1).mulVecLin

theorem TaggedMatrixRank.mem_eigenspace_iff2 {l : ℂ} {v : Fin n → ℂ} : v ∈ TaggedMatrixRank.E δ l ↔ TaggedMatrixRank.complexifiedMatrix δ *ᵥ v = l • v := by
  rw [TaggedMatrixRank.E, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem TaggedMatrixRank.aeval_complexMat_eq_map (p : ℚ[X]) : aeval (TaggedMatrixRank.complexifiedMatrix δ) p = (aeval δ p).map (Rat.cast : ℚ → ℂ) := by
  have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℚ ℂ).mapMatrix (m := Fin n)) δ p
  have e : ∀ M : SquareMatrix n ℚ, (Algebra.ofId ℚ ℂ).mapMatrix M = M.map (Rat.cast : ℚ → ℂ) := fun M => by
    ext i j; simp
  rw [e, e] at h
  exact h

theorem TaggedMatrixRank.int : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem TaggedMatrixRank.minpoly_map_splits : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _

theorem TaggedMatrixRank.nodal_eq_minpoly_map (hsep : (minpoly ℚ δ).Separable) :
    Lagrange.nodal (TaggedMatrixRank.toFamily2 δ) id = (minpoly ℚ δ).map (algebraMap ℚ ℂ) := by
  classical
  have hMonic29 := (minpoly.monic (TaggedMatrixRank.int δ)).map (algebraMap ℚ ℂ)
  have hcard := splits_iff_card_roots.1 (TaggedMatrixRank.minpoly_map_splits δ)
  have hProdEq25 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hMonic29 hcard
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsep.map
  rw [Lagrange.nodal_eq, TaggedMatrixRank.toFamily2, aroots_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  simpa using hProdEq25

theorem TaggedMatrixRank.aeval_nodal_eq_zero (hsep : (minpoly ℚ δ).Separable) : aeval (TaggedMatrixRank.complexifiedMatrix δ) (Lagrange.nodal (TaggedMatrixRank.toFamily2 δ) id) = 0 := by
  rw [TaggedMatrixRank.nodal_eq_minpoly_map δ hsep, aeval_map_algebraMap, TaggedMatrixRank.aeval_complexMat_eq_map, minpoly.aeval]
  ext i j; simp

theorem TaggedMatrixRank.mem_roots_iff_aeval_minpoly {l : ℂ} : l ∈ TaggedMatrixRank.toFamily2 δ ↔ aeval l (minpoly ℚ δ) = 0 := by
  rw [TaggedMatrixRank.toFamily2, Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨(minpoly.ne_zero (TaggedMatrixRank.int δ)), h⟩⟩

theorem TaggedMatrixRank.card_roots_eq_natDegree2 (hsep : (minpoly ℚ δ).Separable) : (TaggedMatrixRank.toFamily2 δ).card = (minpoly ℚ δ).natDegree := by
  classical
  rw [TaggedMatrixRank.toFamily2, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    splits_iff_card_roots.1 (TaggedMatrixRank.minpoly_map_splits δ), natDegree_map]

theorem TaggedMatrixRank.roots_nonempty (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) : (TaggedMatrixRank.toFamily2 δ).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Finset.card_pos, TaggedMatrixRank.card_roots_eq_natDegree2 δ hsep]
  exact minpoly.natDegree_pos (TaggedMatrixRank.int δ)

theorem TaggedMatrixRank.exists_eigenvector {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) : ∃ v ≠ 0, TaggedMatrixRank.complexifiedMatrix δ *ᵥ v = l • v := by
  have h1 : aeval l δ.charpoly = 0 := by
    obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hq, map_mul, (TaggedMatrixRank.mem_roots_iff_aeval_minpoly δ).1 hl, zero_mul]
  have h2 : (TaggedMatrixRank.complexifiedMatrix δ).charpoly.eval l = 0 := by
    have e : TaggedMatrixRank.complexifiedMatrix δ = δ.map (Rat.castHom ℂ) := rfl
    have e2 : (Rat.castHom ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [e, Matrix.charpoly_map, eval_map, e2, ← aeval_def]
    exact h1
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h2
  obtain ⟨v, hWitness, h⟩ := h2
  refine ⟨v, hWitness, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) (y : Fin n → ℂ) :
    TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ y ∈ TaggedMatrixRank.E δ l := by
  have h := congrArg (· *ᵥ y) (TaggedMatrixRank.sub_smul_mul_spectralProj_eq_zero (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.aeval_nodal_eq_zero δ hsep) hl)
  simp only [← mulVec_mulVec, zero_mulVec] at h
  rw [TaggedMatrixRank.E, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact h

theorem TaggedMatrixRank.spectralProj_mulVec_eq_self {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) {v : Fin n → ℂ} (hWitness : v ∈ TaggedMatrixRank.E δ l) :
    TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ v = v := by
  rw [TaggedMatrixRank.blockProjection_mulVec_eigenvector _ hl hl ((TaggedMatrixRank.mem_eigenspace_iff2 δ).1 hWitness), if_pos rfl]

theorem TaggedMatrixRank.spectralProj_mulVec_eq_zero_of_ne {l μ : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) (hμ : μ ∈ TaggedMatrixRank.toFamily2 δ) (hNonzero : μ ≠ l) {v : Fin n → ℂ}
    (hWitness : v ∈ TaggedMatrixRank.E δ μ) : TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ v = 0 := by
  rw [TaggedMatrixRank.blockProjection_mulVec_eigenvector _ hl hμ ((TaggedMatrixRank.mem_eigenspace_iff2 δ).1 hWitness), if_neg hNonzero]

theorem TaggedMatrixRank.trace_spectralProj_eq_finrank (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) :
    (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l).trace = (Module.finrank ℂ (TaggedMatrixRank.E δ l) : ℂ) := by
  have hp : LinearMap.IsProj (TaggedMatrixRank.E δ l) (Matrix.toLin' (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l)) :=
    ⟨fun y => by rw [Matrix.toLin'_apply]; exact TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace δ hsep hl y,
     fun v hWitness => by rw [Matrix.toLin'_apply]; exact TaggedMatrixRank.spectralProj_mulVec_eq_self δ hl hWitness⟩
  rw [← Matrix.trace_toLin'_eq, hp.trace]

theorem TaggedMatrixRank.sum_finrank_eigenspace_eq_dim (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) :
    ∑ l ∈ TaggedMatrixRank.toFamily2 δ, Module.finrank ℂ (TaggedMatrixRank.E δ l) = n := by
  have h := congrArg Matrix.trace (TaggedMatrixRank.sum_spectralProj_eq_one (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.roots_nonempty δ hsep hn))
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun l hl => TaggedMatrixRank.trace_spectralProj_eq_finrank δ hsep hl] at h
  exact_mod_cast h

end Delta

section KernelTestBounds
variable {n : ℕ}

def TaggedMatrixRank.ratVecToComplex (x : Fin n → ℚ) : Fin n → ℂ := fun i => ((x i : ℝ) : ℂ)

theorem TaggedMatrixRank.ratVecToComplex_apply (x : Fin n → ℚ) (i : Fin n) : TaggedMatrixRank.ratVecToComplex x i = (x i : ℂ) := by
  simp [TaggedMatrixRank.ratVecToComplex]

theorem TaggedMatrixRank.rat_cast_mul_eq_smul (q : ℚ) (z : ℂ) : (q : ℂ) * z = q • z := by
  rw [Rat.smul_def]

theorem TaggedMatrixRank.mem_span_rat_ker_of_mulVec_eq_zero {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℚ) (v : Fin n → ℂ) (h : M.map (Rat.cast : ℚ → ℂ) *ᵥ v = 0) :
    v ∈ Submodule.span ℂ (TaggedMatrixRank.ratVecToComplex '' {a | M *ᵥ a = 0}) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let F := Finset.univ.biUnion fun i => (b.repr (v i)).support
  let w : _ → Fin n → ℚ := fun k i => b.repr (v i) k
  have hw : ∀ k, M *ᵥ w k = 0 := by
    intro k; funext q
    have := congrArg (fun u => b.repr (u q) k) h
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
      TaggedMatrixRank.rat_cast_mul_eq_smul, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have hWitness : v = ∑ k ∈ F, b k • TaggedMatrixRank.ratVecToComplex (w k) := by
    funext i
    have e := b.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (v i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (b k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, TaggedMatrixRank.ratVecToComplex_apply, mul_comm, TaggedMatrixRank.rat_cast_mul_eq_smul]
  rw [hWitness]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)

theorem TaggedMatrixRank.linearIndependent_ratVecToComplex {r : ℕ} (u : Fin r → Fin n → ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℂ fun k => TaggedMatrixRank.ratVecToComplex (u k) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg k
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (g k)]
  intro φ
  refine hu (fun k => φ (g k)) ?_ k
  funext i
  have := congrArg (fun u => φ (u i)) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TaggedMatrixRank.ratVecToComplex_apply, Pi.zero_apply, map_zero, map_sum] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (g k), TaggedMatrixRank.rat_cast_mul_eq_smul, map_smul, smul_eq_mul, mul_comm]

theorem TaggedMatrixRank.finrank_le_finrank_complexSpan (W : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ W ≤ Module.finrank ℂ (Submodule.span ℂ (TaggedMatrixRank.ratVecToComplex '' (W : Set (Fin n → ℚ)))) := by
  let basisW := Module.finBasis ℚ W
  have hli := TaggedMatrixRank.linearIndependent_ratVecToComplex (fun k => (basisW k : Fin n → ℚ)) (basisW.linearIndependent.map' W.subtype W.ker_subtype)
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨_, (basisW k).2, rfl⟩

end KernelTestBounds

section Setup
open Polynomial
variable {n : ℕ} (L : LieLattice2 n) (δ : SquareMatrix n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))

structure TaggedMatrixRank.HasLocalProductExpansion : Prop where
  hk : (killingMatrix2 L ℚ).det ≠ 0
  hδ : ∀ x, δ * ad L ℚ x = ad L ℚ (δ *ᵥ x) * δ
  hDetNe28 : δ.det ≠ 0
  ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  hc : (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) = 𝔱
  hsep : (minpoly ℚ δ).Separable
  hreg : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  hn : 0 < n

variable {L δ 𝔱}

def TaggedMatrixRank.T (𝔱 : Submodule ℚ (Fin n → ℚ)) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (TaggedMatrixRank.ratVecToComplex '' (𝔱 : Set (Fin n → ℚ)))

theorem TaggedMatrixRank.coordinateCast_eq (x : Fin n → ℚ) : TaggedMatrixRank.ratVecToComplex x = fun i => (x i : ℂ) := funext fun i => TaggedMatrixRank.ratVecToComplex_apply x i

theorem TaggedMatrixRank.ad_ratVecToComplex (x : Fin n → ℚ) : ad L ℂ (TaggedMatrixRank.ratVecToComplex x) = (ad L ℚ x).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp [ad, TaggedMatrixRank.ratVecToComplex_apply, Matrix.sum_apply]

theorem TaggedMatrixRank.complexMat_mulVec_ratVecToComplex (x : Fin n → ℚ) : TaggedMatrixRank.complexifiedMatrix δ *ᵥ TaggedMatrixRank.ratVecToComplex x = TaggedMatrixRank.ratVecToComplex (δ *ᵥ x) := by
  rw [TaggedMatrixRank.coordinateCast_eq, TaggedMatrixRank.coordinateCast_eq]
  funext i
  have h := (Rat.castHom ℂ).map_mulVec δ x i
  simpa [TaggedMatrixRank.complexifiedMatrix, Function.comp_def] using h.symm

theorem TaggedMatrixRank.complexMat_mul_ad (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) (v : Fin n → ℂ) : TaggedMatrixRank.complexifiedMatrix δ * ad L ℂ v = ad L ℂ (TaggedMatrixRank.complexifiedMatrix δ *ᵥ v) * TaggedMatrixRank.complexifiedMatrix δ := by
  let f : (Fin n → ℂ) →ₗ[ℂ] SquareMatrix n ℂ := (LinearMap.mulLeft ℂ (TaggedMatrixRank.complexifiedMatrix δ)).comp (adLinear L ℂ)
  let g : (Fin n → ℂ) →ₗ[ℂ] SquareMatrix n ℂ := (LinearMap.mulRight ℂ (TaggedMatrixRank.complexifiedMatrix δ)).comp ((adLinear L ℂ).comp (Matrix.toLin' (TaggedMatrixRank.complexifiedMatrix δ)))
  have hfg : f = g := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    have e : (Pi.basisFun ℂ (Fin n)) i = TaggedMatrixRank.ratVecToComplex (Pi.single i 1) := by
      funext j; simp only [Pi.basisFun_apply, TaggedMatrixRank.ratVecToComplex_apply, Pi.single_apply]; split_ifs <;> simp
    simp only [f, g, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.toLin'_apply,
      e, ← ad_eq_ad_linear, TaggedMatrixRank.complexMat_mulVec_ratVecToComplex, TaggedMatrixRank.ad_ratVecToComplex]
    have h := congrArg (fun M : SquareMatrix n ℚ => M.map (Rat.castHom ℂ)) (hs.hδ (Pi.single i 1))
    rw [Matrix.map_mul, Matrix.map_mul] at h
    simp only [Rat.coe_castHom] at h
    exact h
  have := LinearMap.congr_fun hfg v
  simpa [f, g, ← ad_eq_ad_linear] using this

theorem TaggedMatrixRank.ad_mulVec_mem_eigenspace_mul (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ TaggedMatrixRank.E δ a) (hw : w ∈ TaggedMatrixRank.E δ b) :
    ad L ℂ u *ᵥ w ∈ TaggedMatrixRank.E δ (a * b) := by
  rw [TaggedMatrixRank.mem_eigenspace_iff2] at *
  rw [mulVec_mulVec, TaggedMatrixRank.complexMat_mul_ad hs, ← mulVec_mulVec, hw, hu, ad_smul, mulVec_smul, smul_mulVec, smul_smul, mul_comm]

theorem TaggedMatrixRank.torus_le_eigenspace_one (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) : TaggedMatrixRank.T 𝔱 ≤ TaggedMatrixRank.E δ 1 := by
  rw [TaggedMatrixRank.T, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, TaggedMatrixRank.mem_eigenspace_iff2, TaggedMatrixRank.complexMat_mulVec_ratVecToComplex, (hs.ht a).1 ha, one_smul]

theorem TaggedMatrixRank.eigenspace_one_le_torus (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) : TaggedMatrixRank.E δ 1 ≤ TaggedMatrixRank.T 𝔱 := by
  intro v hWitness
  rw [TaggedMatrixRank.mem_eigenspace_iff2, one_smul] at hWitness
  have h : (δ - 1).map (Rat.cast : ℚ → ℂ) *ᵥ v = 0 := by
    have e : (δ - 1).map (Rat.cast : ℚ → ℂ) = TaggedMatrixRank.complexifiedMatrix δ - 1 := by
      ext i j; simp [TaggedMatrixRank.complexifiedMatrix, Matrix.one_apply]; split_ifs <;> simp
    rw [e, sub_mulVec, hWitness, one_mulVec, sub_self]
  have := TaggedMatrixRank.mem_span_rat_ker_of_mulVec_eq_zero (δ - 1) v h
  have e2 : {a | (δ - 1) *ᵥ a = 0} = (𝔱 : Set (Fin n → ℚ)) := by
    ext a; simp [sub_mulVec, sub_eq_zero, hs.ht a]
  rwa [e2] at this

theorem TaggedMatrixRank.eigenspace_one_eq_torus (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) : TaggedMatrixRank.E δ 1 = TaggedMatrixRank.T 𝔱 := le_antisymm (TaggedMatrixRank.eigenspace_one_le_torus hs) (TaggedMatrixRank.torus_le_eigenspace_one hs)

theorem TaggedMatrixRank.eigen_mem_roots (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {μ : ℂ} {v : Fin n → ℂ} (hWitness : v ≠ 0) (h : TaggedMatrixRank.complexifiedMatrix δ *ᵥ v = μ • v) :
    μ ∈ TaggedMatrixRank.toFamily2 δ := by
  have e := TaggedMatrixRank.aeval_mulVec_of_eigenvec (TaggedMatrixRank.complexifiedMatrix δ) (Lagrange.nodal (TaggedMatrixRank.toFamily2 δ) id) h
  rw [TaggedMatrixRank.aeval_nodal_eq_zero δ hs.hsep, zero_mulVec, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at e
    obtain ⟨l, hl, e⟩ := e
    rw [id, sub_eq_zero] at e
    rwa [e]
  · exact absurd e hWitness

theorem TaggedMatrixRank.torus_ne_bot (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) : 𝔱 ≠ ⊥ := by
  intro h0
  have h1 := hs.hc
  rw [h0] at h1
  have : (⨅ x ∈ (⊥ : Submodule ℚ (Fin n → ℚ)), LinearMap.ker (ad L ℚ x).mulVecLin) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    simp only [Submodule.mem_iInf, Submodule.mem_bot, LinearMap.mem_ker]
    rintro x rfl
    simp [ad_zero]
  have e := h1.symm.trans this
  have hn := hs.hn
  have : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℚ) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [e]; trivial
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨0, hn⟩
  simp at this

theorem TaggedMatrixRank.one_mem_roots (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) : (1 : ℂ) ∈ TaggedMatrixRank.toFamily2 δ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (TaggedMatrixRank.torus_ne_bot hs)
  refine TaggedMatrixRank.eigen_mem_roots hs (v := TaggedMatrixRank.ratVecToComplex a) ?_ ?_
  · intro h0; apply ha0; funext i
    have := congrFun h0 i
    rw [TaggedMatrixRank.ratVecToComplex_apply] at this
    simpa using this
  · rw [TaggedMatrixRank.complexMat_mulVec_ratVecToComplex, (hs.ht a).1 ha, one_smul]

theorem TaggedMatrixRank.one_le_finrank_eigenspace (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) : 1 ≤ Module.finrank ℂ (TaggedMatrixRank.E δ l) := by
  obtain ⟨v, hWitness, h⟩ := TaggedMatrixRank.exists_eigenvector δ hl
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  apply hWitness
  have : v ∈ TaggedMatrixRank.E δ l := (TaggedMatrixRank.mem_eigenspace_iff2 δ).2 h
  rwa [h0, Submodule.mem_bot] at this

theorem TaggedMatrixRank.finrank_eigenspace_eq_one_of_ne_one (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) (h1 : l ≠ 1) :
    Module.finrank ℂ (TaggedMatrixRank.E δ l) = 1 := by
  classical
  have hsum := TaggedMatrixRank.sum_finrank_eigenspace_eq_dim δ hs.hsep hs.hn
  rw [← Finset.add_sum_erase _ _ (TaggedMatrixRank.one_mem_roots hs)] at hsum
  have hr : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (TaggedMatrixRank.E δ 1) := by rw [TaggedMatrixRank.eigenspace_one_eq_torus hs]; exact TaggedMatrixRank.finrank_le_finrank_complexSpan 𝔱
  have hcard := TaggedMatrixRank.card_roots_eq_natDegree2 δ hs.hsep
  have hce : ((TaggedMatrixRank.toFamily2 δ).erase 1).card = (TaggedMatrixRank.toFamily2 δ).card - 1 := Finset.card_erase_of_mem (TaggedMatrixRank.one_mem_roots hs)
  have hreg := hs.hreg
  have hle : ∑ μ ∈ (TaggedMatrixRank.toFamily2 δ).erase 1, Module.finrank ℂ (TaggedMatrixRank.E δ μ) ≤ ((TaggedMatrixRank.toFamily2 δ).erase 1).card := by omega
  by_contra hNonzero
  have hlt : ((TaggedMatrixRank.toFamily2 δ).erase 1).card < ∑ μ ∈ (TaggedMatrixRank.toFamily2 δ).erase 1, Module.finrank ℂ (TaggedMatrixRank.E δ μ) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun μ hμ => TaggedMatrixRank.one_le_finrank_eigenspace hs (Finset.mem_of_mem_erase hμ)) ⟨l, Finset.mem_erase.2 ⟨h1, hl⟩, ?_⟩
    have := TaggedMatrixRank.one_le_finrank_eigenspace hs hl
    omega
  omega

end Setup

section ResultantBounds
open Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.spectralProj_ne_zero {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) : TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l ≠ 0 := by
  obtain ⟨v, hWitness, h⟩ := TaggedMatrixRank.exists_eigenvector δ hl
  intro h0; apply hWitness
  rw [← TaggedMatrixRank.spectralProj_mulVec_eq_self δ hl ((TaggedMatrixRank.mem_eigenspace_iff2 δ).2 h), h0, zero_mulVec]

def TaggedMatrixRank.traceOrthogonalCenter (δ : SquareMatrix n ℚ) (l : ℂ) : Fin n → ℂ :=
  if h : ∃ j, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ Pi.single j 1 ≠ 0 then TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ Pi.single h.choose 1
  else 0

theorem TaggedMatrixRank.center_ne_zero {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) : TaggedMatrixRank.traceOrthogonalCenter δ l ≠ 0 := by
  have h : ∃ j, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply TaggedMatrixRank.spectralProj_ne_zero hl
    ext i j
    have := congrFun (hc j) i
    simpa [Matrix.mulVec_single_one] using this
  rw [TaggedMatrixRank.traceOrthogonalCenter, dif_pos h]
  exact h.choose_spec

theorem TaggedMatrixRank.eigenvector_mem_eigenspace (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) : TaggedMatrixRank.traceOrthogonalCenter δ l ∈ TaggedMatrixRank.E δ l := by
  rw [TaggedMatrixRank.traceOrthogonalCenter]
  split_ifs with h
  · exact TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace δ hsep hl _
  · exact (TaggedMatrixRank.E δ l).zero_mem

theorem TaggedMatrixRank.exists_smul_eigenvec_of_mem (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) (h1 : l ≠ 1) {w : Fin n → ℂ} (hw : w ∈ TaggedMatrixRank.E δ l) :
    ∃ c : ℂ, w = c • TaggedMatrixRank.traceOrthogonalCenter δ l := by
  have hz : (⟨_, TaggedMatrixRank.eigenvector_mem_eigenspace hs.hsep hl⟩ : TaggedMatrixRank.E δ l) ≠ 0 := fun h0 => TaggedMatrixRank.center_ne_zero hl (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hz).1 (TaggedMatrixRank.finrank_eigenspace_eq_one_of_ne_one hs hl h1) ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

def TaggedMatrixRank.eigenvalueFunctional (L : LieLattice2 n) (δ : SquareMatrix n ℚ) (l : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : ∃ k, TaggedMatrixRank.traceOrthogonalCenter δ l k ≠ 0 then
    { toFun := fun y => (ad L ℂ y *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ l) h.choose / TaggedMatrixRank.traceOrthogonalCenter δ l h.choose
      map_add' := fun y y' => by simp only [ad_add, add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun c y => by simp only [ad_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  else 0

theorem TaggedMatrixRank.eigenvalueFunctional_eq_of_ad_eigen {l c : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) {y : Fin n → ℂ} (h : ad L ℂ y *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ l = c • TaggedMatrixRank.traceOrthogonalCenter δ l) :
    TaggedMatrixRank.eigenvalueFunctional L δ l y = c := by
  have h0 : ∃ k, TaggedMatrixRank.traceOrthogonalCenter δ l k ≠ 0 := by
    by_contra hc; push Not at hc; exact TaggedMatrixRank.center_ne_zero hl (funext hc)
  rw [TaggedMatrixRank.eigenvalueFunctional, dif_pos h0]
  show (ad L ℂ y *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ l) h0.choose / TaggedMatrixRank.traceOrthogonalCenter δ l h0.choose = c
  rw [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self h0.choose_spec, mul_one]

theorem TaggedMatrixRank.ad_mulVec_eigenvec_eq_root_smul (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) (h1 : l ≠ 1) {s : Fin n → ℂ} (hs' : s ∈ TaggedMatrixRank.T 𝔱) :
    ad L ℂ s *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ l = TaggedMatrixRank.eigenvalueFunctional L δ l s • TaggedMatrixRank.traceOrthogonalCenter δ l := by
  have hm : ad L ℂ s *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ l ∈ TaggedMatrixRank.E δ l := by
    have := TaggedMatrixRank.ad_mulVec_mem_eigenspace_mul hs (a := 1) (b := l) (by rw [TaggedMatrixRank.eigenspace_one_eq_torus hs]; exact hs') (TaggedMatrixRank.eigenvector_mem_eigenspace hs.hsep hl)
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := TaggedMatrixRank.exists_smul_eigenvec_of_mem hs hl h1 hm
  rw [TaggedMatrixRank.eigenvalueFunctional_eq_of_ad_eigen hl hc, hc]

theorem TaggedMatrixRank.exists_fourth_roots (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {s s' : Fin n → ℂ} (h : s ∈ TaggedMatrixRank.T 𝔱) (h' : s' ∈ TaggedMatrixRank.T 𝔱) : ad L ℂ s *ᵥ s' = 0 := by
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0 := by
    intro a ha b hb
    have : b ∈ (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) := by rw [hs.hc]; exact hb
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this a ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [TaggedMatrixRank.ad_ratVecToComplex, TaggedMatrixRank.coordinateCast_eq]
      funext i
      have := (Rat.castHom ℂ).map_mulVec (ad L ℚ a) b i
      rw [base a ha b hb] at this
      simpa [Function.comp_def] using this.symm
    | zero => exact mulVec_zero _
    | add y y' _ _ hy hy' => rw [mulVec_add, hy, hy', add_zero]
    | smul c y _ hy => rw [mulVec_smul, hy, smul_zero]
  | zero => rw [ad_zero, zero_mulVec]
  | add x x' _ _ hx hx' => rw [ad_add, add_mulVec, hx, hx', add_zero]
  | smul c x _ hx => rw [ad_smul, smul_mulVec, hx, smul_zero]

end ResultantBounds

section isAdmissible
open Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.lieCenter (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) (y : Fin n → ℂ) (hy : ∀ s ∈ TaggedMatrixRank.T 𝔱, ad L ℂ s *ᵥ y = 0) : y ∈ TaggedMatrixRank.T 𝔱 := by
  classical
  let basisT := Module.finBasis ℚ 𝔱
  let M : Matrix (Fin (Module.finrank ℚ 𝔱) × Fin n) (Fin n) ℚ := Matrix.of fun p j => ad L ℚ (basisT p.1 : Fin n → ℚ) p.2 j
  have h1 : M.map (Rat.cast : ℚ → ℂ) *ᵥ y = 0 := by
    funext p
    have := congrFun (hy (TaggedMatrixRank.ratVecToComplex (basisT p.1)) (Submodule.subset_span ⟨_, (basisT p.1).2, rfl⟩)) p.2
    rw [TaggedMatrixRank.ad_ratVecToComplex] at this
    simpa [M, Matrix.mulVec, dotProduct, Matrix.map_apply] using this
  have h2 := TaggedMatrixRank.mem_span_rat_ker_of_mulVec_eq_zero M y h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  have hk : ∀ k, ad L ℚ (basisT k : Fin n → ℚ) *ᵥ a = 0 := by
    intro k; funext i
    have := congrFun (show M *ᵥ a = 0 from ha) (k, i)
    simpa [M, Matrix.mulVec, dotProduct] using this
  show a ∈ 𝔱
  rw [← hs.hc]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  intro x hx
  have e : x = ∑ k, (basisT.repr ⟨x, hx⟩ k) • (basisT k : Fin n → ℚ) := by
    have := congrArg Subtype.val (basisT.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [e, ad_sum, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ad_smul, smul_mulVec, hk, smul_zero]

def TaggedMatrixRank.WeightedSlTwoNormEstimate (δ : SquareMatrix n ℚ) : Finset ℂ := (TaggedMatrixRank.toFamily2 δ).erase 1
def TaggedMatrixRank.lam (δ : SquareMatrix n ℚ) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : ℂ := ((TaggedMatrixRank.WeightedSlTwoNormEstimate δ).equivFin.symm i : ℂ)

theorem TaggedMatrixRank.lam_mem_nonOneRoots (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.lam δ i ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ := ((TaggedMatrixRank.WeightedSlTwoNormEstimate δ).equivFin.symm i).2
theorem TaggedMatrixRank.lam_mem_roots (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.lam δ i ∈ TaggedMatrixRank.toFamily2 δ := Finset.mem_of_mem_erase (TaggedMatrixRank.lam_mem_nonOneRoots i)
theorem TaggedMatrixRank.lam_ne_one (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.lam δ i ≠ 1 := Finset.ne_of_mem_erase (TaggedMatrixRank.lam_mem_nonOneRoots i)
theorem TaggedMatrixRank.lam_injective : Function.Injective (TaggedMatrixRank.lam δ) := fun i j h =>
  (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).equivFin.symm.injective (Subtype.ext h)
theorem TaggedMatrixRank.exists_lam_eq {l : ℂ} (hl : l ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ) : ∃ i, TaggedMatrixRank.lam δ i = l :=
  ⟨(TaggedMatrixRank.WeightedSlTwoNormEstimate δ).equivFin ⟨l, hl⟩, by simp [TaggedMatrixRank.lam]⟩
theorem TaggedMatrixRank.sum_lam_eq_sum_nonOneRoots {V : Type} [AddCommMonoid V] (f : ℂ → V) : ∑ i, f (TaggedMatrixRank.lam δ i) = ∑ l ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ, f l := by
  rw [← Finset.sum_coe_sort (TaggedMatrixRank.WeightedSlTwoNormEstimate δ)]
  exact Fintype.sum_equiv (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).equivFin.symm _ _ (fun i => rfl)

theorem TaggedMatrixRank.complexMat_mulVec_eigenvec_lam (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) :
    TaggedMatrixRank.complexifiedMatrix δ *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) = TaggedMatrixRank.lam δ i • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) :=
  (TaggedMatrixRank.mem_eigenspace_iff2 δ).1 (TaggedMatrixRank.eigenvector_mem_eigenspace hs.hsep (TaggedMatrixRank.lam_mem_roots i))

theorem TaggedMatrixRank.exists_scaled_trace_projection (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) : RootSpaceDecomp L (TaggedMatrixRank.T 𝔱) (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card (fun i => TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i))
    (fun i => TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ i)) where
  exists_fourth_roots s h1 s' h2 := TaggedMatrixRank.exists_fourth_roots hs h1 h2
  lieCenter y hy := TaggedMatrixRank.lieCenter hs y hy
  norm_charpoly_root_le s h i := TaggedMatrixRank.ad_mulVec_eigenvec_eq_root_smul hs (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.lam_ne_one i) h
  height_bound_of_growth_and_placement y := by
    have hc : ∀ i, ∃ c : ℂ, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i) *ᵥ y = c • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) := fun i =>
      TaggedMatrixRank.exists_smul_eigenvec_of_mem hs (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.lam_ne_one i) (TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace δ hs.hsep (TaggedMatrixRank.lam_mem_roots i) y)
    choose c hc using hc
    refine ⟨c, ?_⟩
    have h1 : y = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) 1 *ᵥ y + ∑ l ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ y := by
      have := congrArg (· *ᵥ y) (TaggedMatrixRank.sum_spectralProj_eq_one (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.roots_nonempty δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      rw [← Finset.add_sum_erase _ _ (TaggedMatrixRank.one_mem_roots hs)] at this
      exact this.symm
    have h2 : ∑ i, c i • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) = ∑ l ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ y := by
      rw [← TaggedMatrixRank.sum_lam_eq_sum_nonOneRoots]
      exact Finset.sum_congr rfl fun i _ => (hc i).symm
    rw [h2, sub_eq_iff_eq_add.2 h1, ← TaggedMatrixRank.eigenspace_one_eq_torus hs]
    exact TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace δ hs.hsep (TaggedMatrixRank.one_mem_roots hs) y
  ind c hc := by
    funext j
    have e1 : TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ j) *ᵥ ∑ i, c i • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) = c j • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ j) := by
      rw [mulVec_sum, Finset.sum_eq_single j]
      · rw [mulVec_smul, TaggedMatrixRank.blockProjection_mulVec_eigenvector _ (TaggedMatrixRank.lam_mem_roots j) (TaggedMatrixRank.lam_mem_roots j) (TaggedMatrixRank.complexMat_mulVec_eigenvec_lam hs j), if_pos rfl]
      · intro i _ hij
        rw [mulVec_smul, TaggedMatrixRank.blockProjection_mulVec_eigenvector _ (TaggedMatrixRank.lam_mem_roots j) (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.complexMat_mulVec_eigenvec_lam hs i),
          if_neg (TaggedMatrixRank.lam_injective.ne hij), smul_zero]
      · simp
    have e2 := TaggedMatrixRank.spectralProj_mulVec_eq_zero_of_ne δ (TaggedMatrixRank.lam_mem_roots j) (TaggedMatrixRank.one_mem_roots hs) (Ne.symm (TaggedMatrixRank.lam_ne_one j))
      (by rw [TaggedMatrixRank.eigenspace_one_eq_torus hs]; exact hc)
    rw [e1, smul_eq_zero] at e2
    exact e2.resolve_right (TaggedMatrixRank.center_ne_zero (TaggedMatrixRank.lam_mem_roots j))

end isAdmissible

section Pos
open Complex
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.re_hermitian_form_eq_add (B : SquareMatrix n ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ B.map ofReal *ᵥ z).re = (fun i => (z i).re) ⬝ᵥ B *ᵥ (fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ B *ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, Matrix.map_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

theorem TaggedMatrixRank.posDef_re_quadForm_pos (B : SquareMatrix n ℝ) (hB : B.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ B.map ofReal *ᵥ z).re := by
  rw [TaggedMatrixRank.re_hermitian_form_eq_add]
  have key : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ B *ᵥ u ∧ (u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u) := by
    intro u
    have hp : u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u := fun hu => by simpa using hB.dotProduct_mulVec_pos hu
    refine ⟨?_, hp⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact (hp hu).le
  by_cases hu : (fun i => (z i).re) = 0
  · have hWitness : (fun i => (z i).im) ≠ 0 := by
      intro hWitness; apply hz; funext i
      have h1 := congrFun hu i; have h2 := congrFun hWitness i
      exact Complex.ext h1 h2
    linarith [(key (fun i => (z i).re)).1, (key _).2 hWitness]
  · linarith [(key _).2 hu, (key (fun i => (z i).im)).1]

theorem TaggedMatrixRank.norm_eigenvalue_eq_one_of_period (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) (x : Fin n → ℝ) (hx : x ∈ periodPoints2 L) (hfix : TaggedMatrixRank.complexifiedMatrix δ *ᵥ permutationTags x = permutationTags x)
    {l : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : TaggedMatrixRank.complexifiedMatrix δ *ᵥ z = l • z) : ‖l‖ = 1 := by
  set B : SquareMatrix n ℝ := -(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2))
  set Δ := TaggedMatrixRank.complexifiedMatrix δ
  set A := ad L ℂ (permutationTags x)
  have hBc : B.map ofReal = -(killingMatrix2 L ℂ * (1 + (2 : ℂ) • A ^ 2)) := by
    have e : B.map ofReal = (Complex.ofRealHom).mapMatrix B := rfl
    rw [e, two_smul]
    simp only [B, two_smul, map_neg, map_mul, map_add, map_one, map_pow, RingHom.mapMatrix_apply]
    rw [killing_complexify, show A = (ad L ℝ x).map ofReal from ad_complexify x]
    rfl
  have hDetNe28 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.hDetNe28
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hDetNe28)
  have hk : Δᵀ * killingMatrix2 L ℂ * Δ = killingMatrix2 L ℂ := harm.killingMatrix2 (fun v => TaggedMatrixRank.complexMat_mul_ad hs v) hinv
  have hA : Δ * A = A * Δ := by rw [TaggedMatrixRank.complexMat_mul_ad hs, hfix]
  have hA2 : Δ * (1 + (2 : ℂ) • A ^ 2) = (1 + (2 : ℂ) • A ^ 2) * Δ := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, ← mul_assoc, hA,
      mul_assoc, hA, ← mul_assoc]
  have hDeltaPreservesB : Δᵀ * B.map ofReal * Δ = B.map ofReal := by
    rw [hBc, Matrix.mul_neg, Matrix.neg_mul]
    simp only [mul_assoc]
    rw [← hA2]
    simp only [← mul_assoc]
    rw [hk]
  set Q : (Fin n → ℂ) → ℂ := fun w => star w ⬝ᵥ B.map ofReal *ᵥ w
  have hStarDeltaMulVec : ∀ w, star (Δ *ᵥ w) = Δ *ᵥ star w := by
    intro w; funext i
    simp [Δ, TaggedMatrixRank.complexifiedMatrix, mulVec, dotProduct, Matrix.map_apply]
  have hQ : Q (Δ *ᵥ z) = Q z := by
    simp only [Q]
    rw [hStarDeltaMulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hDeltaPreservesB]
  have hQl : Q (Δ *ᵥ z) = (starRingEnd ℂ l * l) * Q z := by
    simp only [Q]
    rw [h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc]
    rfl
  have hpos := TaggedMatrixRank.posDef_re_quadForm_pos B hx.2 hz
  have hQzNeZero : Q z ≠ 0 := fun h0 => by simp only [Q] at h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have e : starRingEnd ℂ l * l = 1 := by
    have := hQ.symm.trans hQl
    have := mul_right_cancel₀ hQzNeZero (this.symm.trans (one_mul (Q z)).symm)
    exact this
  have e2 : Complex.normSq l = 1 := by
    have := congrArg Complex.re e
    rw [mul_comm, Complex.mul_conj] at this
    exact_mod_cast this
  rw [← Real.sqrt_one, ← e2, Complex.norm_def]

end Pos



section Pair
open PureShimura2
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.galois_mem_roots (σ : ℂ →+* ℂ) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) : σ l ∈ TaggedMatrixRank.toFamily2 δ := by
  rw [TaggedMatrixRank.mem_roots_iff_aeval_minpoly] at hl ⊢
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom l (minpoly ℚ δ)
  rw [hl, map_zero] at this
  exact this

theorem TaggedMatrixRank.ne_zero_of_norm_eq_one {l : ℂ} (h : ‖l‖ = 1) : l ≠ 0 := by rintro rfl; simp at h

theorem TaggedMatrixRank.star_eq_inv_of_norm_eq_one {l : ℂ} (h : ‖l‖ = 1) : star l = l⁻¹ := by
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [show star l = (starRingEnd ℂ) l from rfl, Complex.conj_mul', h]; norm_num

structure TaggedMatrixRank.PointCountHypotheses (L : LieLattice2 n) (δ : SquareMatrix n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ)) : Prop where
  hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱
  hKillingDet : (killingMatrix2 L ℂ).det ≠ 0
  hu : ∀ l ∈ TaggedMatrixRank.toFamily2 δ, ‖l‖ = 1

theorem TaggedMatrixRank.star_lam_mem_nonOneRoots (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : star (TaggedMatrixRank.lam δ i) ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ := by
  refine Finset.mem_erase.2 ⟨fun h => TaggedMatrixRank.lam_ne_one i ?_, TaggedMatrixRank.galois_mem_roots (starRingEnd ℂ) (TaggedMatrixRank.lam_mem_roots i)⟩
  have := congrArg star h; rwa [star_star, star_one] at this

def TaggedMatrixRank.conjIndex2 (δ : SquareMatrix n ℚ) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card :=
  if h : star (TaggedMatrixRank.lam δ i) ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ then (TaggedMatrixRank.exists_lam_eq h).choose else i

theorem TaggedMatrixRank.lam_conjIdx (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i) = star (TaggedMatrixRank.lam δ i) := by
  rw [TaggedMatrixRank.conjIndex2, dif_pos (TaggedMatrixRank.star_lam_mem_nonOneRoots hy i)]; exact (TaggedMatrixRank.exists_lam_eq (TaggedMatrixRank.star_lam_mem_nonOneRoots hy i)).choose_spec

theorem TaggedMatrixRank.conjIdx_conjIdx (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.conjIndex2 δ (TaggedMatrixRank.conjIndex2 δ i) = i :=
  TaggedMatrixRank.lam_injective (by rw [TaggedMatrixRank.lam_conjIdx hy, TaggedMatrixRank.lam_conjIdx hy, star_star])

theorem TaggedMatrixRank.lam_mul_lam_conjIdx (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.lam δ i * TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i) = 1 := by
  have h := hy.hu _ (TaggedMatrixRank.lam_mem_roots i)
  rw [TaggedMatrixRank.lam_conjIdx hy, TaggedMatrixRank.star_eq_inv_of_norm_eq_one h, mul_inv_cancel₀ (TaggedMatrixRank.ne_zero_of_norm_eq_one h)]

theorem TaggedMatrixRank.inverse_index_eq (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) {i j : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card} (h : TaggedMatrixRank.lam δ i * TaggedMatrixRank.lam δ j = 1) : j = TaggedMatrixRank.conjIndex2 δ i :=
  TaggedMatrixRank.lam_injective (by rw [TaggedMatrixRank.lam_conjIdx hy, TaggedMatrixRank.star_eq_inv_of_norm_eq_one (hy.hu _ (TaggedMatrixRank.lam_mem_roots i))]; exact eq_inv_of_mul_eq_one_right h)

theorem TaggedMatrixRank.mul_killing_pairing_eq_self (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ TaggedMatrixRank.E δ a) (hw : w ∈ TaggedMatrixRank.E δ b) :
    (a * b) * (u ⬝ᵥ killingMatrix2 L ℂ *ᵥ w) = u ⬝ᵥ killingMatrix2 L ℂ *ᵥ w := by
  set Δ := TaggedMatrixRank.complexifiedMatrix δ
  have hDetNe28 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.hDetNe28
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hDetNe28)
  have hk : Δᵀ * killingMatrix2 L ℂ * Δ = killingMatrix2 L ℂ := harm.killingMatrix2 (fun v => TaggedMatrixRank.complexMat_mul_ad hs v) hinv
  rw [TaggedMatrixRank.mem_eigenspace_iff2] at hu hw
  calc (a * b) * (u ⬝ᵥ killingMatrix2 L ℂ *ᵥ w) = (Δ *ᵥ u) ⬝ᵥ killingMatrix2 L ℂ *ᵥ (Δ *ᵥ w) := by
        rw [hu, hw]; simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    _ = u ⬝ᵥ (Δᵀ * killingMatrix2 L ℂ * Δ) *ᵥ w := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    _ = _ := by rw [hk]

theorem TaggedMatrixRank.killing_pairing_eq_zero_of_mul_ne_one (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ TaggedMatrixRank.E δ a) (hw : w ∈ TaggedMatrixRank.E δ b)
    (h : a * b ≠ 1) : u ⬝ᵥ killingMatrix2 L ℂ *ᵥ w = 0 := by
  have := TaggedMatrixRank.mul_killing_pairing_eq_self hs hu hw
  by_contra h0
  exact h (mul_right_cancel₀ h0 (this.trans (one_mul _).symm))

theorem TaggedMatrixRank.bounded_generated_field_properties (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) :
    TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) ⬝ᵥ killingMatrix2 L ℂ *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i)) ≠ 0 := by
  intro h0
  have hd := TaggedMatrixRank.exists_scaled_trace_projection hy.hs
  have hAnnihilate : ∀ y, TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) ⬝ᵥ killingMatrix2 L ℂ *ᵥ y = 0 := by
    intro y
    obtain ⟨c, hc⟩ := hd.height_bound_of_growth_and_placement y
    have ht : TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) ⬝ᵥ killingMatrix2 L ℂ *ᵥ (y - ∑ j, c j • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ j)) = 0 := by
      apply TaggedMatrixRank.killing_pairing_eq_zero_of_mul_ne_one hy.hs (a := TaggedMatrixRank.lam δ i) (b := 1) (TaggedMatrixRank.eigenvector_mem_eigenspace hy.hs.hsep (TaggedMatrixRank.lam_mem_roots i))
      · rw [TaggedMatrixRank.eigenspace_one_eq_torus hy.hs]; exact hc
      · rw [mul_one]; exact TaggedMatrixRank.lam_ne_one i
    have hz : ∀ j, TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) ⬝ᵥ killingMatrix2 L ℂ *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ j) = 0 := by
      intro j
      by_cases hj : j = TaggedMatrixRank.conjIndex2 δ i
      · subst hj; exact h0
      · exact TaggedMatrixRank.killing_pairing_eq_zero_of_mul_ne_one hy.hs (TaggedMatrixRank.eigenvector_mem_eigenspace hy.hs.hsep (TaggedMatrixRank.lam_mem_roots i)) (TaggedMatrixRank.eigenvector_mem_eigenspace hy.hs.hsep (TaggedMatrixRank.lam_mem_roots j))
          (fun e => hj (TaggedMatrixRank.inverse_index_eq hy e))
    have e : y = (y - ∑ j, c j • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ j)) + ∑ j, c j • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ j) := by abel
    rw [e, mulVec_add, dotProduct_add, ht, zero_add, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, dotProduct_smul, hz, smul_zero]
  have hWitness : TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) ᵥ* killingMatrix2 L ℂ = 0 := by
    funext k; have := hAnnihilate (Pi.single k 1); rw [dotProduct_mulVec, dotProduct_single, mul_one] at this; exact this
  exact TaggedMatrixRank.center_ne_zero (TaggedMatrixRank.lam_mem_roots i) (Matrix.eq_zero_of_vecMul_eq_zero hy.hKillingDet hWitness)

theorem TaggedMatrixRank.eigenFunctional_conjIndex_eq_neg (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) :
    ∀ s ∈ TaggedMatrixRank.T 𝔱, TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i)) s = -TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ i) s := by
  intro s hs'
  have e := killing_ad_mulVec_left (L := L) s (TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i)) (TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i)))
  rw [TaggedMatrixRank.ad_mulVec_eigenvec_eq_root_smul hy.hs (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.lam_ne_one i) hs', TaggedMatrixRank.ad_mulVec_eigenvec_eq_root_smul hy.hs (TaggedMatrixRank.lam_mem_roots _) (TaggedMatrixRank.lam_ne_one _) hs',
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have hyAtI := TaggedMatrixRank.bounded_generated_field_properties hy i
  have : (TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i)) s + TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ i) s) *
      (TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) ⬝ᵥ killingMatrix2 L ℂ *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i))) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h hyAtI

end Pair

section FinitenessLemmas
open PureShimura2
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.conjIdx_ne_self (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.conjIndex2 δ i ≠ i := by
  intro h
  obtain ⟨s, hs', hNonzero⟩ := (TaggedMatrixRank.exists_scaled_trace_projection hy.hs).nz i
  have hne' : TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ i) s ≠ 0 := hNonzero
  have := TaggedMatrixRank.eigenFunctional_conjIndex_eq_neg hy i s hs'
  rw [h] at this
  exact hne' (by linear_combination this / 2)

def TaggedMatrixRank.conjugateEigenvectorBracket (L : LieLattice2 n) (δ : SquareMatrix n ℚ) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : Fin n → ℂ :=
  ad L ℂ (TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i)) *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i))
def TaggedMatrixRank.corootSelfPairing (L : LieLattice2 n) (δ : SquareMatrix n ℚ) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : ℂ := TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ i) (TaggedMatrixRank.conjugateEigenvectorBracket L δ i)

theorem TaggedMatrixRank.selfPairing_ne_zero_and_integral (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) :
    TaggedMatrixRank.corootSelfPairing L δ i ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ k) (TaggedMatrixRank.conjugateEigenvectorBracket L δ i) = a * TaggedMatrixRank.corootSelfPairing L δ i ∧ |a| ≤ n :=
  (TaggedMatrixRank.exists_scaled_trace_projection hy.hs).root_pairing_bound hy.hKillingDet i (TaggedMatrixRank.conjIndex2 δ i) (TaggedMatrixRank.eigenFunctional_conjIndex_eq_neg hy i) (TaggedMatrixRank.bounded_generated_field_properties hy i)

theorem TaggedMatrixRank.corootVec_mem_torus (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.conjugateEigenvectorBracket L δ i ∈ TaggedMatrixRank.T 𝔱 := by
  have := TaggedMatrixRank.ad_mulVec_mem_eigenspace_mul hy.hs (TaggedMatrixRank.eigenvector_mem_eigenspace hy.hs.hsep (TaggedMatrixRank.lam_mem_roots i)) (TaggedMatrixRank.eigenvector_mem_eigenspace hy.hs.hsep (TaggedMatrixRank.lam_mem_roots (TaggedMatrixRank.conjIndex2 δ i)))
  rw [TaggedMatrixRank.lam_mul_lam_conjIdx hy, TaggedMatrixRank.eigenspace_one_eq_torus hy.hs] at this; exact this

theorem TaggedMatrixRank.corootScale_conjIdx (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.corootSelfPairing L δ (TaggedMatrixRank.conjIndex2 δ i) = TaggedMatrixRank.corootSelfPairing L δ i := by
  have e : TaggedMatrixRank.conjugateEigenvectorBracket L δ (TaggedMatrixRank.conjIndex2 δ i) = -TaggedMatrixRank.conjugateEigenvectorBracket L δ i := by
    simp only [TaggedMatrixRank.conjugateEigenvectorBracket]; rw [TaggedMatrixRank.conjIdx_conjIdx hy, ad_mul_vec_antisymm]
  simp only [TaggedMatrixRank.corootSelfPairing]; rw [e, map_neg, TaggedMatrixRank.eigenFunctional_conjIndex_eq_neg hy i _ (TaggedMatrixRank.corootVec_mem_torus hy i), neg_neg]

def TaggedMatrixRank.rankWeight (L : LieLattice2 n) (δ : SquareMatrix n ℚ) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : ℂ :=
  if i < TaggedMatrixRank.conjIndex2 δ i then 2 / TaggedMatrixRank.corootSelfPairing L δ i else 1

theorem TaggedMatrixRank.degree_mul3 (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) :
    TaggedMatrixRank.rankWeight L δ i * TaggedMatrixRank.rankWeight L δ (TaggedMatrixRank.conjIndex2 δ i) * TaggedMatrixRank.corootSelfPairing L δ i = 2 := by
  have h0 := (TaggedMatrixRank.selfPairing_ne_zero_and_integral hy i).1
  by_cases h : i < TaggedMatrixRank.conjIndex2 δ i
  · have h' : ¬ TaggedMatrixRank.conjIndex2 δ i < TaggedMatrixRank.conjIndex2 δ (TaggedMatrixRank.conjIndex2 δ i) := by rw [TaggedMatrixRank.conjIdx_conjIdx hy]; exact lt_asymm h
    rw [TaggedMatrixRank.rankWeight, if_pos h, TaggedMatrixRank.rankWeight, if_neg h']; field_simp
  · have h' : TaggedMatrixRank.conjIndex2 δ i < TaggedMatrixRank.conjIndex2 δ (TaggedMatrixRank.conjIndex2 δ i) := by
      rw [TaggedMatrixRank.conjIdx_conjIdx hy]; exact lt_of_le_of_ne (not_lt.1 h) (TaggedMatrixRank.conjIdx_ne_self hy i)
    rw [TaggedMatrixRank.rankWeight, if_neg h, TaggedMatrixRank.rankWeight, if_pos h', TaggedMatrixRank.corootScale_conjIdx hy]; field_simp

theorem TaggedMatrixRank.scale_ne_zero5 (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.rankWeight L δ i ≠ 0 := by
  intro h; have := TaggedMatrixRank.degree_mul3 hy i; rw [h] at this; simp at this

def TaggedMatrixRank.z (L : LieLattice2 n) (δ : SquareMatrix n ℚ) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : Fin n → ℂ := TaggedMatrixRank.rankWeight L δ i • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i)

theorem TaggedMatrixRank.rootVector_mem_eigenspace (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.z L δ i ∈ TaggedMatrixRank.E δ (TaggedMatrixRank.lam δ i) :=
  Submodule.smul_mem _ _ (TaggedMatrixRank.eigenvector_mem_eigenspace hy.hs.hsep (TaggedMatrixRank.lam_mem_roots i))

theorem TaggedMatrixRank.ad_rootVector_conjIndex (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) :
    ad L ℂ (TaggedMatrixRank.z L δ i) *ᵥ TaggedMatrixRank.z L δ (TaggedMatrixRank.conjIndex2 δ i) = (TaggedMatrixRank.rankWeight L δ i * TaggedMatrixRank.rankWeight L δ (TaggedMatrixRank.conjIndex2 δ i)) • TaggedMatrixRank.conjugateEigenvectorBracket L δ i := by
  simp only [TaggedMatrixRank.z, TaggedMatrixRank.conjugateEigenvectorBracket, ad_smul, smul_mulVec, mulVec_smul, smul_smul]; rw [mul_comm]

def TaggedMatrixRank.A (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i j : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : ℤ := Classical.choose ((TaggedMatrixRank.selfPairing_ne_zero_and_integral hy i).2 j)

theorem TaggedMatrixRank.root_bracket_eq_cartan_and_abs_le (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i j : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) :
    TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ j) (ad L ℂ (TaggedMatrixRank.z L δ i) *ᵥ TaggedMatrixRank.z L δ (TaggedMatrixRank.conjIndex2 δ i)) = TaggedMatrixRank.A hy i j ∧ |TaggedMatrixRank.A hy i j| ≤ n := by
  obtain ⟨e, hb⟩ := Classical.choose_spec ((TaggedMatrixRank.selfPairing_ne_zero_and_integral hy i).2 j)
  refine ⟨?_, hb⟩
  rw [TaggedMatrixRank.ad_rootVector_conjIndex, map_smul, smul_eq_mul]
  have hm := TaggedMatrixRank.degree_mul3 hy i
  have h0 := (TaggedMatrixRank.selfPairing_ne_zero_and_integral hy i).1
  have e' : 2 * TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ j) (TaggedMatrixRank.conjugateEigenvectorBracket L δ i) = (TaggedMatrixRank.A hy i j : ℂ) * TaggedMatrixRank.corootSelfPairing L δ i := e
  linear_combination (TaggedMatrixRank.rankWeight L δ i * TaggedMatrixRank.rankWeight L δ (TaggedMatrixRank.conjIndex2 δ i) / 2) * e' + ((TaggedMatrixRank.A hy i j : ℂ) / 2) * hm

theorem TaggedMatrixRank.cartan_diag_eq_two3 (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.A hy i i = 2 := by
  obtain ⟨e, -⟩ := Classical.choose_spec ((TaggedMatrixRank.selfPairing_ne_zero_and_integral hy i).2 i)
  have h0 := (TaggedMatrixRank.selfPairing_ne_zero_and_integral hy i).1
  have : ((TaggedMatrixRank.A hy i i : ℤ) : ℂ) = 2 := by
    rw [TaggedMatrixRank.A]; apply mul_right_cancel₀ h0; rw [← e]; rfl
  exact_mod_cast this

def TaggedMatrixRank.R (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) : RootDecomposition L (K := ℂ) (TaggedMatrixRank.T 𝔱) where
  m := (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card
  z := TaggedMatrixRank.z L δ
  π i := TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)
  α i := TaggedMatrixRank.eigenvalueFunctional L δ (TaggedMatrixRank.lam δ i)
  conjIndex2 := TaggedMatrixRank.conjIndex2 δ
  A := TaggedMatrixRank.A hy
  dec y := by
    have hs := hy.hs
    refine ⟨?_, fun i => ?_⟩
    · have h1 : y = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) 1 *ᵥ y + ∑ l ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ y := by
        have := congrArg (· *ᵥ y) (TaggedMatrixRank.sum_spectralProj_eq_one (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.roots_nonempty δ hs.hsep hs.hn))
        simp only [one_mulVec, sum_mulVec] at this
        rw [← Finset.add_sum_erase _ _ (TaggedMatrixRank.one_mem_roots hs)] at this
        exact this.symm
      have h2 : ∑ i, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i) *ᵥ y = ∑ l ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ y :=
        TaggedMatrixRank.sum_lam_eq_sum_nonOneRoots (fun l => TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ y)
      rw [h2]
      have e : y - ∑ l ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ y = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) 1 *ᵥ y := by
        rw [sub_eq_iff_eq_add]; exact h1
      rw [e, ← TaggedMatrixRank.eigenspace_one_eq_torus hs]; exact TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace δ hs.hsep (TaggedMatrixRank.one_mem_roots hs) y
    · obtain ⟨c, hc⟩ := TaggedMatrixRank.exists_smul_eigenvec_of_mem hs (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.lam_ne_one i) (TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace δ hs.hsep (TaggedMatrixRank.lam_mem_roots i) y)
      rw [hc, show TaggedMatrixRank.z L δ i = TaggedMatrixRank.rankWeight L δ i • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) from rfl,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (TaggedMatrixRank.scale_ne_zero5 hy i))]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  consequence_of_common_and_shared i := by
    have hs := hy.hs
    refine ⟨smul_ne_zero (TaggedMatrixRank.scale_ne_zero5 hy i) (TaggedMatrixRank.center_ne_zero (TaggedMatrixRank.lam_mem_roots i)), TaggedMatrixRank.spectralProj_mulVec_eq_self δ (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.rootVector_mem_eigenspace hy i),
      fun j hj => TaggedMatrixRank.spectralProj_mulVec_eq_zero_of_ne δ (TaggedMatrixRank.lam_mem_roots j) (TaggedMatrixRank.lam_mem_roots i) (fun e => hj (TaggedMatrixRank.lam_injective e.symm)) (TaggedMatrixRank.rootVector_mem_eigenspace hy i),
      fun s h => TaggedMatrixRank.spectralProj_mulVec_eq_zero_of_ne δ (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.one_mem_roots hs) (TaggedMatrixRank.lam_ne_one i).symm (by rw [TaggedMatrixRank.eigenspace_one_eq_torus hs]; exact h)⟩
  norm_charpoly_root_le s h := by
    refine ⟨fun s' h' => TaggedMatrixRank.exists_fourth_roots hy.hs h h', fun i => ⟨?_, TaggedMatrixRank.eigenFunctional_conjIndex_eq_neg hy i s h⟩⟩
    simp only [TaggedMatrixRank.z, mulVec_smul]
    rw [TaggedMatrixRank.ad_mulVec_eigenvec_eq_root_smul hy.hs (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.lam_ne_one i) h, smul_comm]
  inj i j h := (TaggedMatrixRank.exists_scaled_trace_projection hy.hs).inj hy.hKillingDet i j h
  co i := ⟨by rw [TaggedMatrixRank.ad_rootVector_conjIndex]; exact Submodule.smul_mem _ _ (TaggedMatrixRank.corootVec_mem_torus hy i), TaggedMatrixRank.cartan_diag_eq_two3 hy i,
    fun j => TaggedMatrixRank.root_bracket_eq_cartan_and_abs_le hy i j⟩

end FinitenessLemmas

section Maps
open PureShimura2 Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.spectralProj_mem_adjoin (l : ℂ) : TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l ∈ Algebra.adjoin ℂ {SubdataAndModularForms.hMem8 δ} :=
  Polynomial.aeval_mem_adjoin_singleton ℂ (TaggedMatrixRank.complexifiedMatrix δ)

theorem TaggedMatrixRank.map_mulVec_comp4 (σ : ℂ →+* ℂ) (M : SquareMatrix n ℂ) (w : Fin n → ℂ) : M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec σ M w i).symm

theorem TaggedMatrixRank.complexMat_map_eq_self (σ : ℂ →+* ℂ) : (TaggedMatrixRank.complexifiedMatrix δ).map σ = TaggedMatrixRank.complexifiedMatrix δ := by
  ext i j; simp [TaggedMatrixRank.complexifiedMatrix]

theorem TaggedMatrixRank.comp_mem_eigenspace_map (σ : ℂ →+* ℂ) {l : ℂ} {w : Fin n → ℂ} (hw : w ∈ TaggedMatrixRank.E δ l) : σ ∘ w ∈ TaggedMatrixRank.E δ (σ l) := by
  rw [TaggedMatrixRank.mem_eigenspace_iff2] at hw ⊢
  rw [← TaggedMatrixRank.complexMat_map_eq_self (δ := δ) σ, TaggedMatrixRank.map_mulVec_comp4, hw]
  funext i; simp

theorem TaggedMatrixRank.eq_spectralProj_of_eigenspace_action (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) (M : SquareMatrix n ℂ) (h1 : ∀ v ∈ TaggedMatrixRank.E δ l, M *ᵥ v = v)
    (h0 : ∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ≠ l → ∀ v ∈ TaggedMatrixRank.E δ μ, M *ᵥ v = 0) : M = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l := by
  have key : ∀ N : SquareMatrix n ℂ, (∀ v ∈ TaggedMatrixRank.E δ l, N *ᵥ v = v) → (∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ≠ l → ∀ v ∈ TaggedMatrixRank.E δ μ, N *ᵥ v = 0) →
      ∀ y, N *ᵥ y = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l *ᵥ y := by
    intro N g1 hGiven y
    have hy : y = ∑ μ ∈ TaggedMatrixRank.toFamily2 δ, TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) μ *ᵥ y := by
      have := congrArg (· *ᵥ y) (TaggedMatrixRank.sum_spectralProj_eq_one (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.roots_nonempty δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      exact this.symm
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum, ← Finset.add_sum_erase _ _ hl, g1 _ (TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace δ hs.hsep hl y)]
    rw [Finset.sum_eq_zero fun μ hμ => hGiven μ (Finset.mem_of_mem_erase hμ) (Finset.ne_of_mem_erase hμ) _
      (TaggedMatrixRank.spectralProj_mulVec_mem_eigenspace δ hs.hsep (Finset.mem_of_mem_erase hμ) y), add_zero]
  have e := key M h1 h0
  ext i j
  have := congrFun (e (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem TaggedMatrixRank.spectralProj_map_equiv (hs : TaggedMatrixRank.HasLocalProductExpansion L δ 𝔱) (σ : ℂ ≃+* ℂ) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) :
    (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l).map σ = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (σ l) := by
  have hSigmaLMem : σ l ∈ TaggedMatrixRank.toFamily2 δ := TaggedMatrixRank.galois_mem_roots σ.toRingHom hl
  have back : ∀ {μ : ℂ} {v : Fin n → ℂ}, v ∈ TaggedMatrixRank.E δ μ → σ.symm ∘ v ∈ TaggedMatrixRank.E δ (σ.symm μ) ∧ v = σ ∘ (σ.symm ∘ v) :=
    fun hWitness => ⟨TaggedMatrixRank.comp_mem_eigenspace_map σ.symm.toRingHom hWitness, by funext i; simp⟩
  apply TaggedMatrixRank.eq_spectralProj_of_eigenspace_action hs hSigmaLMem
  · intro v hWitness
    obtain ⟨hw, e⟩ := back hWitness
    rw [σ.symm_apply_apply] at hw
    have h := TaggedMatrixRank.map_mulVec_comp4 σ.toRingHom (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l) (σ.symm ∘ v)
    rw [TaggedMatrixRank.spectralProj_mulVec_eq_self δ hl hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    rw [e2] at h; exact h
  · intro μ hμ hNonzero v hWitness
    obtain ⟨hw, e⟩ := back hWitness
    have h2 : σ.symm μ ≠ l := fun h => hNonzero (by rw [← h, σ.apply_symm_apply])
    have h := TaggedMatrixRank.map_mulVec_comp4 σ.toRingHom (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l) (σ.symm ∘ v)
    rw [TaggedMatrixRank.spectralProj_mulVec_eq_zero_of_ne δ hl (TaggedMatrixRank.galois_mem_roots σ.symm.toRingHom hμ) h2 hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    have hSigmaCompZero : (σ.toRingHom : ℂ → ℂ) ∘ (0 : Fin n → ℂ) = 0 := by funext i; simp
    rw [e2, hSigmaCompZero] at h; exact h

end Maps

section FinitenessSection
open PureShimura2 Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.aeval_entry_mem_subring (S : Subring ℂ) (M : SquareMatrix n ℂ) (hM : ∀ k i j, (M ^ k) i j ∈ S) (p : ℂ[X])
    (hp : ∀ k, p.coeff k ∈ S) (i j : Fin n) : aeval M p i j ∈ S := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact S.sum_mem fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact S.mul_mem (hp k) (hM k i j)

theorem TaggedMatrixRank.complexMat_pow_apply (k : ℕ) (i j : Fin n) : (TaggedMatrixRank.complexifiedMatrix δ ^ k) i j = ((δ ^ k) i j : ℂ) := by
  rw [show TaggedMatrixRank.complexifiedMatrix δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← map_pow]; rfl

theorem TaggedMatrixRank.coeff_mem5 (K : Subfield ℂ) {S : Finset ℂ} (hS : ∀ μ ∈ S, μ ∈ K) (l : ℂ) (hl : l ∈ K) (k : ℕ) :
    (Lagrange.basis S id l).coeff k ∈ K := by
  have hC : ∀ c ∈ K, C c ∈ liftsRing K.subtype := fun c hc => by
    rw [← lifts_iff_liftsRing]; exact ⟨C ⟨c, hc⟩, by simp⟩
  have hX : (X : ℂ[X]) ∈ liftsRing K.subtype := by rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
  have : Lagrange.basis S id l ∈ liftsRing K.subtype := by
    unfold Lagrange.basis
    refine Subring.prod_mem _ fun μ hμ => ?_
    have hμ' := hS μ (Finset.mem_of_mem_erase hμ)
    unfold Lagrange.basisDivisor
    exact Subring.mul_mem _ (hC _ (K.inv_mem (K.sub_mem hl hμ'))) (Subring.sub_mem _ hX (hC _ hμ'))
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem TaggedMatrixRank.spectralProj_entry_mem_subfield (K : Subfield ℂ) (hK : ∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ∈ K) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) (i j : Fin n) :
    TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l i j ∈ K :=
  TaggedMatrixRank.aeval_entry_mem_subring K.toSubring _ (fun k i j => by rw [TaggedMatrixRank.complexMat_pow_apply]; exact SubfieldClass.ratCast_mem K _) _
    (TaggedMatrixRank.coeff_mem5 K hK l (hK l hl)) i j

theorem TaggedMatrixRank.mulVec_mem_subfield (K : Subfield ℂ) {M : SquareMatrix n ℂ} {v : Fin n → ℂ} (hM : ∀ i j, M i j ∈ K) (hWitness : ∀ j, v j ∈ K)
    (i : Fin n) : (M *ᵥ v) i ∈ K := by
  simp only [mulVec, dotProduct]; exact K.sum_mem fun j _ => K.mul_mem (hM i j) (hWitness j)

theorem TaggedMatrixRank.eigenvec_entry_mem_subfield (K : Subfield ℂ) (hK : ∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ∈ K) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) (k : Fin n) :
    TaggedMatrixRank.traceOrthogonalCenter δ l k ∈ K := by
  unfold TaggedMatrixRank.traceOrthogonalCenter; split_ifs with h
  · exact TaggedMatrixRank.mulVec_mem_subfield K (TaggedMatrixRank.spectralProj_entry_mem_subfield K hK hl) (fun j => by rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]) k
  · exact K.zero_mem

theorem TaggedMatrixRank.ad_entry_mem_subfield (K : Subfield ℂ) {v : Fin n → ℂ} (hWitness : ∀ j, v j ∈ K) (i j : Fin n) : ad L ℂ v i j ∈ K := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact K.sum_mem fun k _ => K.mul_mem (hWitness k) (intCast_mem K _)

theorem TaggedMatrixRank.rootForm_mem_subfield (K : Subfield ℂ) (hK : ∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ∈ K) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) {y : Fin n → ℂ}
    (hy : ∀ j, y j ∈ K) : TaggedMatrixRank.eigenvalueFunctional L δ l y ∈ K := by
  unfold TaggedMatrixRank.eigenvalueFunctional; split_ifs with h
  · show (ad L ℂ y *ᵥ TaggedMatrixRank.traceOrthogonalCenter δ l) h.choose / TaggedMatrixRank.traceOrthogonalCenter δ l h.choose ∈ K
    exact K.div_mem (TaggedMatrixRank.mulVec_mem_subfield K (TaggedMatrixRank.ad_entry_mem_subfield K hy) (TaggedMatrixRank.eigenvec_entry_mem_subfield K hK hl) _) (TaggedMatrixRank.eigenvec_entry_mem_subfield K hK hl _)
  · simp only [LinearMap.zero_apply]; exact K.zero_mem

theorem TaggedMatrixRank.scaledRootVec_entry_mem_subfield (K : Subfield ℂ) (hK : ∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ∈ K) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) (k : Fin n) :
    TaggedMatrixRank.z L δ i k ∈ K := by
  have hz := fun j => TaggedMatrixRank.eigenvec_entry_mem_subfield K hK (TaggedMatrixRank.lam_mem_roots (δ := δ) j)
  have hElemMemK : TaggedMatrixRank.rankWeight L δ i ∈ K := by
    unfold TaggedMatrixRank.rankWeight; split_ifs
    · have h2 : (2 : ℂ) ∈ K := by simpa [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
      exact K.div_mem h2 (TaggedMatrixRank.rootForm_mem_subfield K hK (TaggedMatrixRank.lam_mem_roots i) (TaggedMatrixRank.mulVec_mem_subfield K (TaggedMatrixRank.ad_entry_mem_subfield K (hz i)) (hz (TaggedMatrixRank.conjIndex2 δ i))))
    · exact K.one_mem
  simp only [TaggedMatrixRank.z, Pi.smul_apply, smul_eq_mul]
  exact K.mul_mem hElemMemK (hz i k)

theorem TaggedMatrixRank.mem_splittingSubfield_of_mem_roots (μ : ℂ) (h : μ ∈ TaggedMatrixRank.toFamily2 δ) : μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
  IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).2 ⟨minpoly.ne_zero (TaggedMatrixRank.int δ), (TaggedMatrixRank.mem_roots_iff_aeval_minpoly δ).1 h⟩)

end FinitenessSection

section HeightBounds4
open PureShimura2 Polynomial
variable {n : ℕ} {δ : SquareMatrix n ℚ} {N : ℕ} {A : SquareMatrix n ℤ}

theorem TaggedMatrixRank.isIntegral_prod_X_sub_C_coeff {s : Finset ℂ} {r : ℂ → ℂ} (h : ∀ l ∈ s, IsIntegral ℤ (r l)) (k : ℕ) :
    IsIntegral ℤ ((∏ l ∈ s, (X - C (r l))).coeff k) := by
  have : (∏ l ∈ s, (X - C (r l))) ∈ liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
    refine Subring.prod_mem _ fun l hl => Subring.sub_mem _ ?_ ?_
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact ⟨C ⟨r l, h l hl⟩, by simp only [coe_mapRingHom, map_C]; rfl⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem TaggedMatrixRank.intCast_map_eq_smul_complexified (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) : A.map (Int.cast : ℤ → ℂ) = (N : ℂ) • TaggedMatrixRank.complexifiedMatrix δ := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [TaggedMatrixRank.complexifiedMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact_mod_cast this

theorem TaggedMatrixRank.isIntegral_natCast_mul_root (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) :
    IsIntegral ℤ ((N : ℂ) * l) := by
  obtain ⟨v, hvNe3, hWitness⟩ := TaggedMatrixRank.exists_eigenvector δ hl
  have hAv : A.map (Int.castRingHom ℂ) *ᵥ v = ((N : ℂ) * l) • v := by
    rw [show A.map (Int.castRingHom ℂ) = A.map (Int.cast : ℤ → ℂ) from rfl, TaggedMatrixRank.intCast_map_eq_smul_complexified hA, smul_mulVec, hWitness, smul_smul]
  have h1 := Matrix.aeval_self_charpoly (A.map (Int.castRingHom ℂ))
  rw [Matrix.charpoly_map] at h1
  have h2 := TaggedMatrixRank.aeval_mulVec_of_eigenvec _ (A.charpoly.map (Int.castRingHom ℂ)) hAv
  rw [h1, zero_mulVec] at h2
  have h3 : aeval ((N : ℂ) * l) (A.charpoly.map (Int.castRingHom ℂ)) = 0 := by
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact h
    · exact absurd h hvNe3
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [aeval_def, eval₂_map] at h3
  rw [← h3]; congr 1

theorem TaggedMatrixRank.minpoly_map_eq_prod_roots (hsep : (minpoly ℚ δ).Separable) :
    (minpoly ℚ δ).map (algebraMap ℚ ℂ) = ∏ l ∈ TaggedMatrixRank.toFamily2 δ, (X - C l) := by
  have hm : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Monic := (minpoly.monic (TaggedMatrixRank.int δ)).map _
  have hc := (splits_iff_card_roots).1 (TaggedMatrixRank.minpoly_map_splits δ)
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots (hsep.map)
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  rw [Finset.prod_eq_multiset_prod]
  congr 2
  rw [TaggedMatrixRank.toFamily2, aroots, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

theorem TaggedMatrixRank.g_eq (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∏ l ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * l)) =
      (C ((N : ℚ) ^ (TaggedMatrixRank.toFamily2 δ).card) * (minpoly ℚ δ).comp (C ((N : ℚ)⁻¹) * X)).map (algebraMap ℚ ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Polynomial.map_mul, map_C, Polynomial.map_comp, TaggedMatrixRank.minpoly_map_eq_prod_roots hsep, prod_comp, Polynomial.map_mul, map_C, map_X]
  simp only [sub_comp, X_comp, C_comp, map_pow, map_natCast, map_inv₀, C_pow]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [show ((N : ℂ[X])) = C (N : ℂ) from (map_natCast C N).symm, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hN', C_1, one_mul, ← C_mul]

theorem TaggedMatrixRank.exists_int_eq_scaled_minpoly_coeff (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) (k : ℕ) :
    ∃ z : ℤ, (∏ l ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * l))).coeff k = (z : ℂ) := by
  have hi := TaggedMatrixRank.isIntegral_prod_X_sub_C_coeff (r := fun l => (N : ℂ) * l) (fun l hl => TaggedMatrixRank.isIntegral_natCast_mul_root hA hl) k
  rw [TaggedMatrixRank.g_eq hN hsep, coeff_map] at hi ⊢
  have hq := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by rw [← hz]; simp⟩

theorem TaggedMatrixRank.exists_intPoly_scaled_minpoly (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∃ G : ℤ[X], G.map (Int.castRingHom ℂ) = ∏ l ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * l)) ∧
      G.natDegree = (TaggedMatrixRank.toFamily2 δ).card := by
  have hl : (∏ l ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * l))) ∈ lifts (Int.castRingHom ℂ) := by
    rw [lifts_iff_coeff_lifts]; intro k
    obtain ⟨z, hz⟩ := TaggedMatrixRank.exists_int_eq_scaled_minpoly_coeff hA hN hsep k
    exact ⟨z, by rw [hz]; simp⟩
  have hm : (∏ l ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  obtain ⟨G, hG, hd, -⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨G, hG, ?_⟩
  rw [hd, natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

end HeightBounds4

section Res
open PureShimura2 Polynomial
variable {n : ℕ} {δ : SquareMatrix n ℚ} {N : ℕ} {A : SquareMatrix n ℤ}

theorem TaggedMatrixRank.prod_mul3 (δ : SquareMatrix n ℚ) (N : ℕ) : ∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)) =
    (((TaggedMatrixRank.toFamily2 δ).val.map (fun μ => (N : ℂ) * μ)).map (fun a => X - C a)).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem TaggedMatrixRank.eval_derivative_scaled_minpoly (hN : 0 < N) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)))) =
      ∏ μ ∈ (TaggedMatrixRank.toFamily2 δ).erase l, ((N : ℂ) * l - N * μ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : Function.Injective (fun μ : ℂ => (N : ℂ) * μ) := mul_right_injective₀ hN'
  rw [TaggedMatrixRank.prod_mul3, eval_multiset_prod_X_sub_C_derivative (Multiset.mem_map_of_mem _ hl),
    ← Multiset.map_erase _ hinj, Multiset.map_map, Finset.prod_eq_multiset_prod, Finset.erase_val]
  rfl

theorem TaggedMatrixRank.eval_scaled_minpoly_eq_zero {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) : eval ((N : ℂ) * l) (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ))) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero hl (by simp)

theorem TaggedMatrixRank.derivation_ne_zero_of_transc (hN : 0 < N) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)))) ≠ 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [TaggedMatrixRank.eval_derivative_scaled_minpoly hN hl, Finset.prod_ne_zero_iff]
  intro μ hμ
  rw [sub_ne_zero]
  exact fun e => Finset.ne_of_mem_erase hμ (mul_left_cancel₀ hN' e).symm

theorem TaggedMatrixRank.norm_derivative_eval_le (hu : ∀ l ∈ TaggedMatrixRank.toFamily2 δ, ‖l‖ = 1) (hN : 0 < N) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) :
    ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ))))‖ ≤ (2 * N : ℝ) ^ (TaggedMatrixRank.toFamily2 δ).card := by
  rw [TaggedMatrixRank.eval_derivative_scaled_minpoly hN hl, norm_prod]
  have h1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc ∏ μ ∈ (TaggedMatrixRank.toFamily2 δ).erase l, ‖(N : ℂ) * l - N * μ‖ ≤ ∏ _μ ∈ (TaggedMatrixRank.toFamily2 δ).erase l, (2 * N : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ => ?_
        calc ‖(N : ℂ) * l - N * μ‖ ≤ ‖(N : ℂ) * l‖ + ‖(N : ℂ) * μ‖ := norm_sub_le _ _
          _ = 2 * N := by
            rw [norm_mul, norm_mul, hu l hl, hu μ (Finset.mem_of_mem_erase hμ), Complex.norm_natCast]; ring
    _ = (2 * N : ℝ) ^ ((TaggedMatrixRank.toFamily2 δ).erase l).card := Finset.prod_const _
    _ ≤ (2 * N : ℝ) ^ (TaggedMatrixRank.toFamily2 δ).card := pow_le_pow_right₀ h1 (Finset.card_erase_le)

theorem TaggedMatrixRank.spectralProj_eq_inv_deriv_smul_aeval (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) {l : ℂ} (hl : l ∈ TaggedMatrixRank.toFamily2 δ) :
    TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l = (eval ((N : ℂ) * l) (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)))))⁻¹ •
      aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (TaggedMatrixRank.toFamily2 δ).erase l, (X - C ((N : ℂ) * μ))) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S := (TaggedMatrixRank.toFamily2 δ).erase l
  have hb : Lagrange.basis (TaggedMatrixRank.toFamily2 δ) id l = C (∏ μ ∈ S, (l - μ))⁻¹ * ∏ μ ∈ S, (X - C μ) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib]; rfl
  have hc : (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) = C ((N : ℂ) ^ S.card) * ∏ μ ∈ S, (X - C μ) := by
    rw [prod_comp]; simp only [sub_comp, X_comp, C_comp]
    rw [C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [mul_sub, ← C_mul]
  have hd : eval ((N : ℂ) * l) (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)))) = (N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ) := by
    rw [TaggedMatrixRank.eval_derivative_scaled_minpoly hN hl, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun μ _ => by ring
  have hP : ∏ μ ∈ S, (l - μ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun μ hμ => sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hq : aeval (TaggedMatrixRank.complexifiedMatrix δ) (C (N : ℂ) * X) = A.map (Int.cast : ℤ → ℂ) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, TaggedMatrixRank.intCast_map_eq_smul_complexified hA]
  have hbasis : Lagrange.basis (TaggedMatrixRank.toFamily2 δ) id l = C ((N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ))⁻¹ *
      (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) := by
    rw [hb, hc, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_inv, mul_comm ((N : ℂ) ^ S.card)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN'), mul_one]
  rw [TaggedMatrixRank.blockProjectionMatrix, hbasis, map_mul, aeval_C, aeval_comp, hq, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem TaggedMatrixRank.isIntegral_aeval_erased_scaled_poly (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (i j : Fin n) :
    IsIntegral ℤ (aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (TaggedMatrixRank.toFamily2 δ).erase l, (X - C ((N : ℂ) * μ))) i j) :=
  TaggedMatrixRank.aeval_entry_mem_subring (integralClosure ℤ ℂ).toSubring _
    (fun k i j => by
      rw [show A.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix A from rfl, ← map_pow]
      exact isIntegral_algebraMap)
    _ (TaggedMatrixRank.isIntegral_prod_X_sub_C_coeff (r := fun μ => (N : ℂ) * μ) fun μ hμ => TaggedMatrixRank.isIntegral_natCast_mul_root hA (Finset.mem_of_mem_erase hμ)) i j

end Res

section AlgebraicEstimates
open PureShimura2 Polynomial
variable {n : ℕ} {δ : SquareMatrix n ℚ} {N : ℕ} {A : SquareMatrix n ℤ}

theorem TaggedMatrixRank.upper_companion (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable)
    (hn : 0 < n) (hu : ∀ l ∈ TaggedMatrixRank.toFamily2 δ, ‖l‖ = 1) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ (2 * N : ℝ) ^ ((TaggedMatrixRank.toFamily2 δ).card * (TaggedMatrixRank.toFamily2 δ).card) ∧
      ∀ l ∈ TaggedMatrixRank.toFamily2 δ, ∀ i j, IsIntegral ℤ ((r : ℂ) * TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l i j) := by
  obtain ⟨G, hG, hGSpec⟩ := TaggedMatrixRank.exists_intPoly_scaled_minpoly hA hN hsep
  have hCardNeZero : (TaggedMatrixRank.toFamily2 δ).card ≠ 0 := (Finset.card_pos.2 (TaggedMatrixRank.roots_nonempty δ hsep hn)).ne'
  have hG' : (derivative G).natDegree ≤ (TaggedMatrixRank.toFamily2 δ).card - 1 := by rw [← hGSpec]; exact natDegree_derivative_le G
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) hGSpec.le hG' (Or.inl hCardNeZero)
  have hMapCastEq := congrArg (Polynomial.map (Int.castRingHom ℂ)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map, hG] at hMapCastEq
  have hResultantEq : ∀ l ∈ TaggedMatrixRank.toFamily2 δ, ((G.resultant (derivative G) (TaggedMatrixRank.toFamily2 δ).card ((TaggedMatrixRank.toFamily2 δ).card - 1) : ℤ) : ℂ) =
      eval ((N : ℂ) * l) (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)))) *
        eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ)) := by
    intro l hl
    have := congrArg (eval ((N : ℂ) * l)) hMapCastEq
    rw [eval_add, eval_mul, eval_mul, TaggedMatrixRank.eval_scaled_minpoly_eq_zero hl, zero_mul, zero_add, eval_C] at this
    rw [this, eq_intCast]
  have hMonic29 : (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hgd : (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ))).natDegree = (TaggedMatrixRank.toFamily2 δ).card := by
    rw [natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hProdEq25 : ((G.resultant (derivative G) (TaggedMatrixRank.toFamily2 δ).card ((TaggedMatrixRank.toFamily2 δ).card - 1) : ℤ) : ℂ) =
      ∏ l ∈ TaggedMatrixRank.toFamily2 δ, eval ((N : ℂ) * l) (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)))) := by
    have e1 := resultant_map_map G (derivative G) (TaggedMatrixRank.toFamily2 δ).card ((TaggedMatrixRank.toFamily2 δ).card - 1) (Int.castRingHom ℂ)
    rw [← derivative_map, hG, eq_intCast] at e1
    have e2 := resultant_eq_prod_eval (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)))
      (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ)))) ((TaggedMatrixRank.toFamily2 δ).card - 1)
      (by have := natDegree_derivative_le (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ))); rwa [hgd] at this)
      (IsAlgClosed.splits _)
    rw [hgd, hMonic29.leadingCoeff, one_pow, one_mul] at e2
    rw [← e1, e2]
    have hroots : (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ))).roots = (TaggedMatrixRank.toFamily2 δ).val.map (fun μ => (N : ℂ) * μ) := by
      rw [TaggedMatrixRank.prod_mul3, roots_multiset_prod_X_sub_C]
    rw [hroots, Multiset.map_map]
    exact Finset.prod_map_val _ _
  set Res := G.resultant (derivative G) (TaggedMatrixRank.toFamily2 δ).card ((TaggedMatrixRank.toFamily2 δ).card - 1)
  have hResNeZero : (Res : ℂ) ≠ 0 := by
    rw [hProdEq25, Finset.prod_ne_zero_iff]; exact fun l hl => TaggedMatrixRank.derivation_ne_zero_of_transc hN hl
  refine ⟨Res.natAbs, Int.natAbs_pos.2 (by exact_mod_cast hResNeZero), ?_, ?_⟩
  · have e : (Res.natAbs : ℝ) = ‖(Res : ℂ)‖ := by rw [Complex.norm_intCast]; push_cast [Nat.cast_natAbs]; rfl
    rw [e, hProdEq25, norm_prod, pow_mul]
    calc ∏ l ∈ TaggedMatrixRank.toFamily2 δ, ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ TaggedMatrixRank.toFamily2 δ, (X - C ((N : ℂ) * μ))))‖
        ≤ ∏ _l ∈ TaggedMatrixRank.toFamily2 δ, (2 * N : ℝ) ^ (TaggedMatrixRank.toFamily2 δ).card :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => TaggedMatrixRank.norm_derivative_eval_le hu hN hl
      _ = _ := Finset.prod_const _
  · intro l hl i j
    have hQ : IsIntegral ℤ (eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ))) := by
      have h : IsIntegral ℤ ((integralClosure ℤ ℂ).val (aeval (⟨_, TaggedMatrixRank.isIntegral_natCast_mul_root hA hl⟩ : integralClosure ℤ ℂ) q)) :=
        (aeval (⟨_, TaggedMatrixRank.isIntegral_natCast_mul_root hA hl⟩ : integralClosure ℤ ℂ) q).2
      rw [← algebraMap_int_eq, eval_map_algebraMap]
      have e := Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val (⟨_, TaggedMatrixRank.isIntegral_natCast_mul_root hA hl⟩ : integralClosure ℤ ℂ) q
      rw [← e] at h
      exact h
    have hResMulIntegral : IsIntegral ℤ ((Res : ℂ) * TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) l i j) := by
      have key : ∀ a b c : ℂ, a ≠ 0 → a * b * (a⁻¹ * c) = b * c := fun a b c ha => by field_simp
      rw [TaggedMatrixRank.spectralProj_eq_inv_deriv_smul_aeval hA hN hl, Matrix.smul_apply, smul_eq_mul, hResultantEq l hl, key _ _ _ (TaggedMatrixRank.derivation_ne_zero_of_transc hN hl)]
      exact hQ.mul (TaggedMatrixRank.isIntegral_aeval_erased_scaled_poly hA i j)
    have e : ((Res.natAbs : ℕ) : ℂ) = ((|Res| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
    rcases abs_choice Res with h | h
    · rw [e, h]; exact hResMulIntegral
    · rw [e, h, Int.cast_neg, neg_mul]; exact hResMulIntegral.neg

end AlgebraicEstimates

section LieLatticeRootSpaces
open PureShimura2
variable {n : ℕ} {L : LieLattice2 n} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.exists_integrable (R : RootDecomposition L (K := ℂ) (TaggedMatrixRank.T 𝔱)) {c : ℕ} {a : Fin n → ℂ} (ha : a ∈ TaggedMatrixRank.T 𝔱) (hz : residualTerm2 L c a)
    (i : Fin R.m) : ∃ k : ℤ, R.α i a = k := by
  by_contra h
  push_neg at h
  have hWitness : R.z i ∈ Module.End.eigenspace (ad L ℂ a).mulVecLin (R.α i a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]; exact ((R.norm_charpoly_root_le a ha).2 i).1
  have htop : R.z i ∈ ⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k := by rw [hz]; exact Submodule.mem_top
  have hle : (⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k) ≤
      ⨆ μ, ⨆ (_ : μ ≠ R.α i a), Module.End.eigenspace (ad L ℂ a).mulVecLin μ :=
    iSup₂_le fun k _ => le_iSup₂_of_le (k : ℂ) (fun e => h k e.symm) le_rfl
  have hdis := Module.End.eigenspaces_iSupIndep (ad L ℂ a).mulVecLin (R.α i a)
  exact (R.consequence_of_common_and_shared i).1 (Submodule.disjoint_def.1 hdis _ hWitness (hle htop))

theorem TaggedMatrixRank.ad_mulVec_eq_conj (R : RootDecomposition L (K := ℂ) (TaggedMatrixRank.T 𝔱)) {a : Fin n → ℂ} (ha : a ∈ TaggedMatrixRank.T 𝔱) :
    ad L ℂ a = ∑ i, R.α i a • R.π i := by
  have key : ∀ y, ad L ℂ a *ᵥ y = (∑ i, R.α i a • R.π i) *ᵥ y := by
    intro y
    obtain ⟨ht, hs⟩ := R.dec y
    have e : y = (y - ∑ i, R.π i *ᵥ y) + ∑ i, R.π i *ᵥ y := by abel
    rw [sum_mulVec]
    conv_lhs => rw [e]
    rw [mulVec_add, (R.norm_charpoly_root_le a ha).1 _ ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hs i)
    rw [smul_mulVec, ← hb, mulVec_smul, ((R.norm_charpoly_root_le a ha).2 i).1, smul_comm]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem TaggedMatrixRank.ad_star (a : Fin n → ℂ) : ad L ℂ (star a) = (ad L ℂ a).map star := by
  ext i j
  simp [ad, Matrix.sum_apply]

theorem TaggedMatrixRank.killingMatrix_inv_eq_map (hp : (killingMatrix2 L ℚ).det ≠ 0) : (killingMatrix2 L ℂ)⁻¹ = ((killingMatrix2 L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) := by
  apply Matrix.inv_eq_right_inv
  have hk : killingMatrix2 L ℂ = (Rat.castHom ℂ).mapMatrix (killingMatrix2 L ℚ) := by ext i j; simp [killingMatrix2]
  rw [hk, show ((killingMatrix2 L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) = (Rat.castHom ℂ).mapMatrix (killingMatrix2 L ℚ)⁻¹ from rfl, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hp), map_one]

theorem TaggedMatrixRank.inducedMap (R : RootDecomposition L (K := ℂ) (TaggedMatrixRank.T 𝔱)) {J : Fin n → ℝ} (hp : J ∈ periodPoints2 L) (hinv : Function.Involutive R.conjIndex2)
    (hst : ∀ i, (R.π i).map star = R.π (R.conjIndex2 i)) (K : Subfield ℂ) (hK : ∀ i j k, R.π i j k ∈ K)
    (c : ℕ) (a : Fin n → ℂ) (ha : a ∈ TaggedMatrixRank.T 𝔱) (hz : residualTerm2 L c a) : star a = -a ∧ ∀ j, a j ∈ K := by
  choose k hk using TaggedMatrixRank.exists_integrable R ha hz
  have hAdMem2 : ∀ p r, ad L ℂ a p r ∈ K := by
    intro p r
    rw [TaggedMatrixRank.ad_mulVec_eq_conj R ha, Matrix.sum_apply]
    exact K.sum_mem fun i _ => by rw [Matrix.smul_apply, smul_eq_mul, hk]; exact K.mul_mem (intCast_mem K _) (hK i p r)
  refine ⟨?_, ?_⟩
  · apply ad_injective hp
    rw [TaggedMatrixRank.ad_star, ad_neg, TaggedMatrixRank.ad_mulVec_eq_conj R ha]
    have e2 : ∀ i, ((k (R.conjIndex2 i) : ℤ) : ℂ) = -(k i : ℂ) := fun i => by
      rw [← hk, ← hk, ((R.norm_charpoly_root_le a ha).2 i).2]
    have term : ∀ i, (starRingEnd ℂ).mapMatrix (R.α i a • R.π i) = ((k i : ℤ) : ℂ) • R.π (R.conjIndex2 i) := by
      intro i; rw [← hst i, hk i]; ext p r
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        smul_eq_mul, map_mul, map_intCast]; rfl
    have rhs : -(∑ i, R.α i a • R.π i) = ∑ i, ((k i : ℤ) : ℂ) • R.π (R.conjIndex2 i) := by
      simp_rw [hk]
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.Involutive.coe_toPerm, e2, neg_smul, neg_neg]
    rw [rhs, show (∑ i, R.α i a • R.π i).map star = (starRingEnd ℂ).mapMatrix (∑ i, R.α i a • R.π i) from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => term i
  · have hDetNe28 : (killingMatrix2 L ℚ).det ≠ 0 := killing_det_ne_zero hp
    have hC : (killingMatrix2 L ℂ).det ≠ 0 := killing_det_ne_zero hp
    have e : a = (killingMatrix2 L ℂ)⁻¹ *ᵥ (killingMatrix2 L ℂ *ᵥ a) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC), one_mulVec]
    have hWitness : ∀ q, (killingMatrix2 L ℂ *ᵥ a) q ∈ K := by
      intro q
      have h1 : (killingMatrix2 L ℂ *ᵥ a) q = Pi.single q 1 ⬝ᵥ killingMatrix2 L ℂ *ᵥ a := by rw [single_dotProduct, one_mul]
      rw [h1, killing_eq_trace_ad_mul, Matrix.trace]
      refine K.sum_mem fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine K.sum_mem fun k _ => K.mul_mem (TaggedMatrixRank.ad_entry_mem_subfield K (fun m => ?_) j k) (hAdMem2 k j)
      rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]
    intro j
    rw [e]
    refine TaggedMatrixRank.mulVec_mem_subfield K (fun p r => ?_) hWitness j
    rw [TaggedMatrixRank.killingMatrix_inv_eq_map hDetNe28, Matrix.map_apply]; exact SubfieldClass.ratCast_mem K _

end LieLatticeRootSpaces

section IsSpecialPoint
open PureShimura2 Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem TaggedMatrixRank.minpoly_rootSet_eq_coe_roots (δ : SquareMatrix n ℚ) : (minpoly ℚ δ).rootSet ℂ = ↑(TaggedMatrixRank.toFamily2 δ) := by
  ext l; rw [Finset.mem_coe, TaggedMatrixRank.mem_roots_iff_aeval_minpoly, mem_rootSet]
  exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero (TaggedMatrixRank.int δ), h⟩⟩

theorem TaggedMatrixRank.card_roots_pos (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ periodPoints2 L) : 0 < (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card := by
  by_contra h0
  have hm : (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card = 0 := by omega
  have hd := TaggedMatrixRank.exists_scaled_trace_projection hy.hs
  have hAnnihilate : ∀ y, y ∈ TaggedMatrixRank.T 𝔱 := by
    intro y
    obtain ⟨c, hc⟩ := hd.height_bound_of_growth_and_placement y
    have : ∑ i, c i • TaggedMatrixRank.traceOrthogonalCenter δ (TaggedMatrixRank.lam δ i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
    rwa [this, sub_zero] at hc
  have hn := hy.hs.hn
  have h1 : ad L ℂ (Pi.single ⟨0, hn⟩ 1) = 0 := by
    ext i j
    have := congrFun (TaggedMatrixRank.exists_fourth_roots hy.hs (hAnnihilate (Pi.single ⟨0, hn⟩ 1)) (hAnnihilate (Pi.single j 1))) i
    simpa [mulVec_single] using this
  have := congrFun (eq_zero_of_ad_eq_zero hp h1) ⟨0, hn⟩
  simp at this

theorem TaggedMatrixRank.lam_ne_neg_one (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : TaggedMatrixRank.lam δ i ≠ -1 := by
  intro h
  apply TaggedMatrixRank.conjIdx_ne_self hy i
  apply TaggedMatrixRank.lam_injective
  rw [TaggedMatrixRank.lam_conjIdx hy, h, star_neg, star_one]

theorem TaggedMatrixRank.im_ne_zero2 (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) (i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card) : (TaggedMatrixRank.lam δ i).im ≠ 0 := by
  intro h0
  have hn := hy.hu _ (TaggedMatrixRank.lam_mem_roots i)
  have h2 := Complex.normSq_eq_norm_sq (TaggedMatrixRank.lam δ i)
  rw [hn, Complex.normSq_apply, h0, mul_zero, add_zero, one_pow] at h2
  have : (TaggedMatrixRank.lam δ i).re = 1 ∨ (TaggedMatrixRank.lam δ i).re = -1 := by
    have : ((TaggedMatrixRank.lam δ i).re - 1) * ((TaggedMatrixRank.lam δ i).re + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact TaggedMatrixRank.lam_ne_one i (Complex.ext (by simpa using h) (by simpa using h0))
  · exact TaggedMatrixRank.lam_ne_neg_one hy i (Complex.ext (by simpa using h) (by simpa using h0))

theorem TaggedMatrixRank.genericFiberMap (hy : TaggedMatrixRank.PointCountHypotheses L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ periodPoints2 L) :
    Lie.IsSpecialPoint (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rw [mem_rootSet] at hx
    exact ⟨minpoly ℚ δ, minpoly.monic (TaggedMatrixRank.int δ), by rw [← aeval_def]; exact hx.2⟩
  · obtain i : Fin (TaggedMatrixRank.WeightedSlTwoNormEstimate δ).card := ⟨0, TaggedMatrixRank.card_roots_pos hy hp⟩
    exact ⟨TaggedMatrixRank.lam δ i, TaggedMatrixRank.mem_splittingSubfield_of_mem_roots _ (TaggedMatrixRank.lam_mem_roots i), TaggedMatrixRank.im_ne_zero2 hy i⟩
  · intro σ a ha
    refine ⟨?_, ?_⟩
    · have hle : IntermediateField.map σ.toRingHom.toRatAlgHom (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) ≤
          IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) := by
        rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨l, hl, rfl⟩
        apply IntermediateField.subset_adjoin
        rw [TaggedMatrixRank.minpoly_rootSet_eq_coe_roots] at hl ⊢
        exact TaggedMatrixRank.galois_mem_roots σ.toRingHom hl
      exact hle ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
    · let E : Subfield ℂ := (σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)
      have hE : IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ E.toIntermediateField (fun q => by
          show σ (star (q : ℂ)) = star (σ (q : ℂ)); simp) := by
        rw [IntermediateField.adjoin_le_iff]
        intro l hl
        rw [TaggedMatrixRank.minpoly_rootSet_eq_coe_roots] at hl
        have h1 := hy.hu l hl
        have h2 := hy.hu _ (TaggedMatrixRank.galois_mem_roots σ.toRingHom hl)
        show σ (star l) = star (σ l)
        rw [TaggedMatrixRank.star_eq_inv_of_norm_eq_one h1, map_inv₀]
        exact (TaggedMatrixRank.star_eq_inv_of_norm_eq_one h2).symm
      exact hE ha

end IsSpecialPoint

section Main
open PureShimura2 Polynomial

theorem TaggedMatrixRank.ofRealVec_add {n : ℕ} (u v : Fin n → ℝ) : permutationTags (u + v) = permutationTags u + permutationTags v := by funext i; simp [permutationTags]
theorem TaggedMatrixRank.ofRealVec_smul {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : permutationTags (a • v) = (a : ℂ) • permutationTags v := by funext i; simp [permutationTags]

theorem TaggedMatrixRank.perm_apply_eq_of_fixes_torsion {n : ℕ} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)} (ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a)
    {x : Fin n → ℝ} (hx : x ∈ project2 𝔱) : TaggedMatrixRank.complexifiedMatrix δ *ᵥ permutationTags x = permutationTags x := by
  induction hx using Submodule.span_induction with
  | mem v hWitness =>
    obtain ⟨a, ha, rfl⟩ := hWitness
    have e : permutationTags (countable_algebraicClosure_rat a) = TaggedMatrixRank.ratVecToComplex a := rfl
    rw [e, TaggedMatrixRank.complexMat_mulVec_ratVecToComplex, (ht a).1 ha]
  | zero =>
    have e : permutationTags (0 : Fin n → ℝ) = 0 := by funext i; simp [permutationTags]
    rw [e, mulVec_zero]
  | add u v _ _ hu hWitness => rw [TaggedMatrixRank.ofRealVec_add, mulVec_add, hu, hWitness]
  | smul a v _ hWitness => rw [TaggedMatrixRank.ofRealVec_smul, mulVec_smul, hWitness]

theorem exists_bounded_root_decomp : BoundedDenominatorStatement := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, hInvariant, hAdmissibleAux⟩, ⟨hhom, ⟨N, hNoCurve, hSumBound⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (killingMatrix2 D.L ℚ).det ≠ 0 := killing_det_ne_zero D.mem
  have hKillingDet : (killingMatrix2 D.L ℂ).det ≠ 0 := killing_det_ne_zero D.mem
  obtain ⟨hNBound, hDetNe28, A, -, hA, -⟩ := hSumBound
  have hs : TaggedMatrixRank.HasLocalProductExpansion D.L δ 𝔱 := ⟨hk, hhom.1, hDetNe28, hAdmissibleAux, hInvariant, hsep, hreg, hn⟩
  have hxp : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := TaggedMatrixRank.perm_apply_eq_of_fixes_torsion hAdmissibleAux hadm.2.2
  have hu : ∀ l ∈ TaggedMatrixRank.toFamily2 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, hvNe3, hWitness⟩ := TaggedMatrixRank.exists_eigenvector δ hl
    exact TaggedMatrixRank.norm_eigenvalue_eq_one_of_period hs x hxp hfix hvNe3 hWitness
  have hy : TaggedMatrixRank.PointCountHypotheses D.L δ 𝔱 := ⟨hs, hKillingDet, hu⟩
  obtain ⟨r, hr0, hRBound2, hRProperty⟩ := TaggedMatrixRank.upper_companion hA hNBound hsep hn hu
  have hMinpolyDegreeLe : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => TaggedMatrixRank.mem_splittingSubfield_of_mem_roots μ h
  have hst : ∀ i, (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map star =
      TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i)) := by
    intro i
    rw [show (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map star =
      (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, TaggedMatrixRank.spectralProj_map_equiv hs _ (TaggedMatrixRank.lam_mem_roots i),
      TaggedMatrixRank.lam_conjIdx hy]
    rfl
  refine ⟨TaggedMatrixRank.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos hNBound hr0, TaggedMatrixRank.genericFiberMap hy D.mem⟩, fun i => ?_, ?_⟩, hMinpolyDegreeLe, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((TaggedMatrixRank.toFamily2 δ).card * (TaggedMatrixRank.toFamily2 δ).card) := by exact_mod_cast hRBound2
    have hd : (TaggedMatrixRank.toFamily2 δ).card ≤ D.n := by rw [TaggedMatrixRank.card_roots_eq_natDegree2 δ hsep]; exact     hMinpolyDegreeLe
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((TaggedMatrixRank.toFamily2 δ).card * (TaggedMatrixRank.toFamily2 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨TaggedMatrixRank.spectralProj_mem_adjoin _, fun p j => ?_, fun p j => TaggedMatrixRank.spectralProj_entry_mem_subfield _ hK (TaggedMatrixRank.lam_mem_roots i) p j, fun j => TaggedMatrixRank.scaledRootVec_entry_mem_subfield _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have hCastNIntegral : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact hCastNIntegral.mul (hRProperty _ (TaggedMatrixRank.lam_mem_roots i) p j)
    · have hσ : σ (TaggedMatrixRank.lam δ i) ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ := by
        refine Finset.mem_erase.2 ⟨fun h => TaggedMatrixRank.lam_ne_one i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact TaggedMatrixRank.galois_mem_roots σ.toRingHom (TaggedMatrixRank.lam_mem_roots i)
      obtain ⟨j, hj⟩ := TaggedMatrixRank.exists_lam_eq hσ
      refine ⟨j, ?_⟩
      show (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map σ = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ j)
      rw [TaggedMatrixRank.spectralProj_map_equiv hs σ (TaggedMatrixRank.lam_mem_roots i), ← hj]
  · intro c a ha hz
    exact TaggedMatrixRank.inducedMap (TaggedMatrixRank.R hy) D.mem (fun i => TaggedMatrixRank.conjIdx_conjIdx hy i) hst _ (fun i p j => TaggedMatrixRank.spectralProj_entry_mem_subfield _ hK (TaggedMatrixRank.lam_mem_roots i) p j) c a ha hz
  · intro χ hχ
    rw [TaggedMatrixRank.minpoly_rootSet_eq_coe_roots, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (TaggedMatrixRank.isIntegral_natCast_mul_root hA hχ)

end Main

end PureShimura2.PadicLevelBounds
