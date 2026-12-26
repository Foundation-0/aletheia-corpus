/- Reading edition
Builds the complex Lie algebra of a structure-constant lattice, its fixed block subalgebra
and Cartan subalgebra, then uses nilpotent exponentials and coroot reflections to bound
the Weyl-type symmetries by nⁿ.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix LieModule LieAlgebra PureShimura2.L
open PadicLevelBounds (Condition RootDecomposition)
open GeometricPointStabilizers (centralizerSet lieNormalizer)
open LieAlgebra.IsKilling

section SectionK
variable {n : ℕ} (L : LieLattice2 n)

def ComplexLieModel (_L : LieLattice2 n) : Type := Fin n → ℂ
instance ComplexLieModel.addCommGroup3 : AddCommGroup (ComplexLieModel L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance ComplexLieModel.nat_mod2 : Module ℂ (ComplexLieModel L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance ComplexLieModel.finiteDimensional2 : FiniteDimensional ℂ (ComplexLieModel L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def ComplexLieModel.v : ComplexLieModel L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance ComplexLieModel.hModLoc : LieRing (ComplexLieModel L) :=
  { ComplexLieModel.addCommGroup3 L with
    bracket := fun x y => (ComplexLieModel.v L).symm (ad L ℂ (ComplexLieModel.v L x) *ᵥ ComplexLieModel.v L y)
    add_lie := fun x y z => by
      apply (ComplexLieModel.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, ad_add, add_mulVec]
    lie_add := fun x y z => by
      apply (ComplexLieModel.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (ComplexLieModel.v L).injective
      simp only [map_zero, ad_mulVec_self]
    leibniz_lie := fun x y z => by
      apply (ComplexLieModel.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact base_scale_input (L := L) _ _ _ }
instance ComplexLieModel.la : LieAlgebra ℂ (ComplexLieModel L) :=
  { ComplexLieModel.nat_mod2 L with
    lie_smul := fun c x y => by
      apply (ComplexLieModel.v L).injective
      show ComplexLieModel.v L ((ComplexLieModel.v L).symm (ad L ℂ (ComplexLieModel.v L x) *ᵥ ComplexLieModel.v L (c • y))) =
        ComplexLieModel.v L (c • (ComplexLieModel.v L).symm (ad L ℂ (ComplexLieModel.v L x) *ᵥ ComplexLieModel.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem ComplexLieModel.monoElt (x y : ComplexLieModel L) : ComplexLieModel.v L ⁅x, y⁆ = ad L ℂ (ComplexLieModel.v L x) *ᵥ ComplexLieModel.v L y :=
  LinearEquiv.apply_symm_apply _ _

variable {L}
def fixedSubalgebra (e : SquareMatrix n ℂ) (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) : LieSubalgebra ℂ (ComplexLieModel L) where
  carrier := {x | e *ᵥ ComplexLieModel.v L x = ComplexLieModel.v L x}
  add_mem' := fun {a b} ha hb => by
    show e *ᵥ ComplexLieModel.v L (a + b) = ComplexLieModel.v L (a + b)
    rw [map_add, mulVec_add, ha, hb]
  zero_mem' := by
    show e *ᵥ ComplexLieModel.v L 0 = ComplexLieModel.v L 0
    rw [map_zero, mulVec_zero]
  smul_mem' := fun c x hx => by
    show e *ᵥ ComplexLieModel.v L (c • x) = ComplexLieModel.v L (c • x)
    rw [map_smul, mulVec_smul, hx]
  lie_mem' := fun {a b} ha hb => by
    show e *ᵥ ComplexLieModel.v L ⁅a, b⁆ = ComplexLieModel.v L ⁅a, b⁆
    rw [ComplexLieModel.monoElt, mulVec_mulVec, ← he _ ha, ← mulVec_mulVec, hb]

theorem fixedSubalgebra.mem_iff4 {e : SquareMatrix n ℂ} (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) (x : ComplexLieModel L) :
    x ∈ fixedSubalgebra e he ↔ e *ᵥ ComplexLieModel.v L x = ComplexLieModel.v L x := Iff.rfl

theorem WellFormed.mulVec_eq_self_of_mem_range {e : SquareMatrix n ℂ} (h2 : e * e = e) {x : Fin n → ℂ} (hx : x ∈ LinearMap.range e.mulVecLin) :
    e *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, h2]

theorem WellFormed.mem_range_of_mulVec_eq_self {e : SquareMatrix n ℂ} {x : Fin n → ℂ} (hx : e *ᵥ x = x) : x ∈ LinearMap.range e.mulVecLin :=
  ⟨x, hx⟩

theorem fixedSubalgebra.isSimple {e : SquareMatrix n ℂ} (hs : Condition L e) : LieAlgebra.IsSimple ℂ (fixedSubalgebra e hs.2.2.1) := by
  obtain ⟨h1, -, h3, ⟨a, ha⟩, h5⟩ := hs
  refine ⟨fun I => ?_, ?_⟩
  · let V : Submodule ℂ (Fin n → ℂ) := (I : Submodule ℂ (fixedSubalgebra e h3)).map ((ComplexLieModel.v L).toLinearMap ∘ₗ (fixedSubalgebra e h3).toSubmodule.subtype)
    have hV : V ≤ LinearMap.range e.mulVecLin := by
      rintro _ ⟨x, -, rfl⟩
      exact WellFormed.mem_range_of_mulVec_eq_self x.2
    have hinv : ∀ b, ∀ y ∈ V, ad L ℂ (e *ᵥ b) *ᵥ y ∈ V := by
      rintro b _ ⟨x, hx, rfl⟩
      have hb : (ComplexLieModel.v L).symm (e *ᵥ b) ∈ fixedSubalgebra e h3 := by
        show e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm (e *ᵥ b)) = ComplexLieModel.v L ((ComplexLieModel.v L).symm (e *ᵥ b))
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      refine ⟨⁅(⟨_, hb⟩ : fixedSubalgebra e h3), x⁆, I.lie_mem hx, ?_⟩
      show ComplexLieModel.v L ⁅(ComplexLieModel.v L).symm (e *ᵥ b), (x : ComplexLieModel L)⁆ = _
      rw [ComplexLieModel.monoElt, LinearEquiv.apply_symm_apply]
      rfl
    rcases h5 V hV hinv with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : ComplexLieModel.v L x.1 ∈ V := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext ((ComplexLieModel.v L).injective (by simpa using this))
    · right
      rw [eq_top_iff]
      intro x _
      have : ComplexLieModel.v L x.1 ∈ V := by rw [h]; exact WellFormed.mem_range_of_mulVec_eq_self x.2
      obtain ⟨y, hy, hxy⟩ := this
      have : y = x := Subtype.ext ((ComplexLieModel.v L).injective hxy)
      exact this ▸ hy
  · intro hab
    apply ha
    have key : ∀ u : Fin n → ℂ, ad L ℂ (e *ᵥ a) *ᵥ (e *ᵥ u) = 0 := by
      intro u
      have hx : (ComplexLieModel.v L).symm (e *ᵥ a) ∈ fixedSubalgebra e h3 := by
        show e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm (e *ᵥ a)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have hy : (ComplexLieModel.v L).symm (e *ᵥ u) ∈ fixedSubalgebra e h3 := by
        show e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm (e *ᵥ u)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have := congrArg (fun z : fixedSubalgebra e h3 => ComplexLieModel.v L z.1) (hab.trivial ⟨_, hx⟩ ⟨_, hy⟩)
      simp only [LieSubalgebra.coe_bracket, ComplexLieModel.monoElt, LinearEquiv.apply_symm_apply] at this
      simpa using this
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, key u, zero_mulVec]

theorem WellFormed.hSignSq {A : SquareMatrix n ℂ} (hA : (minpoly ℂ A).Separable) {x : Fin n → ℂ} (h : A *ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hf : Module.End.IsSemisimple (Matrix.toLin' A) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.squarefree
    have := minpoly.aeval ℂ (Matrix.toLin' A)
    rwa [Matrix.minpoly_toLin'] at this
  have hx : x ∈ Module.End.genEigenspace (Matrix.toLin' A) 0 ((2 : ℕ) : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat]
    simpa [pow_two, Matrix.toLin'_apply] using h
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by exact_mod_cast (two_pos : 0 < 2)), Module.End.mem_eigenspace_iff] at hx
  simpa [Matrix.toLin'_apply] using hx

end SectionK

section SectionL
variable {n : ℕ} {L : LieLattice2 n} {e : SquareMatrix n ℂ} {𝔰 : centralizerSet n ℂ}

abbrev blockSubalgebra (hs : Condition L e) : LieSubalgebra ℂ (ComplexLieModel L) := fixedSubalgebra e hs.2.2.1

theorem WellFormed.mulVec_eq_self_of_mem_cartan (hc : eligible L e 𝔰) {b : Fin n → ℂ} (hb : b ∈ 𝔰) : e *ᵥ b = b := ((hc.1 b).1 hb).1

def cartanSubalgebra (hs : Condition L e) (hc : eligible L e 𝔰) : LieSubalgebra ℂ (blockSubalgebra hs) where
  carrier := {x | ComplexLieModel.v L x.1 ∈ 𝔰}
  add_mem' := fun {a b} ha hb => by
    change ComplexLieModel.v L (a.1 + b.1) ∈ 𝔰
    rw [map_add]; exact 𝔰.add_mem ha hb
  zero_mem' := by
    change ComplexLieModel.v L (0 : ComplexLieModel L) ∈ 𝔰
    rw [map_zero]; exact 𝔰.zero_mem
  smul_mem' := fun c x hx => by
    change ComplexLieModel.v L (c • x.1) ∈ 𝔰
    rw [map_smul]; exact 𝔰.smul_mem c hx
  lie_mem' := fun {a b} ha hb => by
    change ComplexLieModel.v L ⁅a.1, b.1⁆ ∈ 𝔰
    rw [ComplexLieModel.monoElt, ((hc.1 _).1 hb).2 _ ha]; exact 𝔰.zero_mem

theorem cartanSubalgebra.mem_iff4 (hs : Condition L e) (hc : eligible L e 𝔰) (x : blockSubalgebra hs) : x ∈ cartanSubalgebra hs hc ↔ ComplexLieModel.v L x.1 ∈ 𝔰 := Iff.rfl

instance cartanSubalgebra.exists_fourth_roots (hs : Condition L e) (hc : eligible L e 𝔰) : IsLieAbelian (cartanSubalgebra hs hc) :=
  ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext
    change ⁅a.1.1, b.1.1⁆ = (0 : ComplexLieModel L)
    apply (ComplexLieModel.v L).injective
    rw [ComplexLieModel.monoElt, ((hc.1 _).1 (show ComplexLieModel.v L b.1.1 ∈ 𝔰 from b.2)).2 _ (show ComplexLieModel.v L a.1.1 ∈ 𝔰 from a.2), map_zero]⟩

theorem cartanSubalgebra.isCartan (hs : Condition L e) (hc : eligible L e 𝔰) : (cartanSubalgebra hs hc).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  change ComplexLieModel.v L x.1 ∈ 𝔰
  have hxf : e *ᵥ ComplexLieModel.v L x.1 = ComplexLieModel.v L x.1 := x.2
  refine (hc.1 _).2 ⟨hxf, fun s hs' => ?_⟩
  have hMulVecFixed : e *ᵥ s = s := WellFormed.mulVec_eq_self_of_mem_cartan hc hs'
  let y : blockSubalgebra hs := ⟨(ComplexLieModel.v L).symm s, by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm s) = ComplexLieModel.v L ((ComplexLieModel.v L).symm s)
    rw [LinearEquiv.apply_symm_apply]; exact hMulVecFixed⟩
  have hy : y ∈ cartanSubalgebra hs hc := by
    change ComplexLieModel.v L ((ComplexLieModel.v L).symm s) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hs'
  have h1 : ad L ℂ s *ᵥ ComplexLieModel.v L x.1 ∈ 𝔰 := by
    have := hx y hy
    change ComplexLieModel.v L ⁅x.1, (ComplexLieModel.v L).symm s⁆ ∈ 𝔰 at this
    rw [ComplexLieModel.monoElt, LinearEquiv.apply_symm_apply, ad_mul_vec_antisymm] at this
    simpa using 𝔰.neg_mem this
  have hA : ∀ v, (ad L ℂ s * e) *ᵥ v = ad L ℂ s *ᵥ (e *ᵥ v) := fun v => (mulVec_mulVec _ _ _).symm
  have h2 : (ad L ℂ s * e) *ᵥ ((ad L ℂ s * e) *ᵥ ComplexLieModel.v L x.1) = 0 := by
    rw [hA, hA, hxf, WellFormed.mulVec_eq_self_of_mem_cartan hc h1, ((hc.1 _).1 h1).2 s hs']
  have h3 := WellFormed.hSignSq (hc.2 s hs') h2
  rwa [hA, hxf] at h3

theorem WellFormed.norm_charpoly_root_le (hs : Condition L e) (hc : eligible L e 𝔰) (h : cartanSubalgebra hs hc) (z : ℂ) (W : blockSubalgebra hs) (hW : W ≠ 0)
    (hz : ⁅(h : blockSubalgebra hs), W⁆ = z • W) : ∃ χ : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs), χ h = z := by
  haveI := fixedSubalgebra.isSimple hs
  haveI := cartanSubalgebra.isCartan hs hc
  by_contra hNonzero
  push Not at hNonzero
  have hmem : W ∈ genWeightSpaceOf (blockSubalgebra hs) z h := by
    rw [mem_genWeightSpaceOf]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieSubalgebra.coe_bracket_of_module, hz, sub_self]
  have htop : (⊤ : LieSubmodule ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) ≤
      ⨆ μ, ⨆ (_ : μ ≠ z), genWeightSpaceOf (blockSubalgebra hs) μ h := by
    rw [← iSup_genWeightSpace_eq_top']
    exact iSup_le fun χ => le_trans (genWeightSpace_le_genWeightSpaceOf (blockSubalgebra hs) h χ)
      (le_iSup₂_of_le (χ h) (hNonzero χ) le_rfl)
  have hd := iSupIndep_genWeightSpaceOf (R := ℂ) (L := cartanSubalgebra hs hc) (M := blockSubalgebra hs) h z
  have h0 : W ∈ (⊥ : LieSubmodule ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) :=
    hd.le_bot ((LieSubmodule.mem_inf _ _ _).2 ⟨hmem, htop (LieSubmodule.mem_top W)⟩)
  exact hW ((LieSubmodule.mem_bot W).1 h0)

theorem WellFormed.coroot_mem_rationalSpectrumSet (hs : Condition L e) (hc : eligible L e 𝔰) [LieAlgebra.IsSimple ℂ (blockSubalgebra hs)] [(cartanSubalgebra hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) :
    ComplexLieModel.v L ((coroot α : cartanSubalgebra hs hc) : blockSubalgebra hs).1 ∈ exists_lattice_matrix_factorization L e 𝔰 := by
  refine ⟨(coroot α).2, fun z hz => ?_⟩
  have hcf : e *ᵥ ComplexLieModel.v L ((coroot α : cartanSubalgebra hs hc) : blockSubalgebra hs).1 = ComplexLieModel.v L ((coroot α : cartanSubalgebra hs hc) : blockSubalgebra hs).1 :=
    ((coroot α : cartanSubalgebra hs hc) : blockSubalgebra hs).2
  set c := ComplexLieModel.v L ((coroot α : cartanSubalgebra hs hc) : blockSubalgebra hs).1 with hcEq
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 : (ad L ℂ c * e) *ᵥ w = z • w := by simpa [Matrix.toLin'_apply] using hw.apply_eq_smul
  by_cases hzZero4 : z = 0
  · exact ⟨0, by simp [hzZero4]⟩
  have hwe : e *ᵥ w = w := by
    have hww : w = z⁻¹ • ((ad L ℂ c * e) *ᵥ w) := by rw [hw1, smul_smul, inv_mul_cancel₀ hzZero4, one_smul]
    rw [hww, mulVec_smul, mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 c hcf, mul_assoc, hs.1]
  let W : blockSubalgebra hs := ⟨(ComplexLieModel.v L).symm w, by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm w) = ComplexLieModel.v L ((ComplexLieModel.v L).symm w)
    rw [LinearEquiv.apply_symm_apply]; exact hwe⟩
  have hW : W ≠ 0 := by
    intro h0
    apply hw.2
    have := congrArg (fun x : blockSubalgebra hs => ComplexLieModel.v L x.1) h0
    simpa [W] using this
  have hb : ⁅((coroot α : cartanSubalgebra hs hc) : blockSubalgebra hs), W⁆ = z • W := by
    apply Subtype.ext
    apply (ComplexLieModel.v L).injective
    change ComplexLieModel.v L ⁅((coroot α : cartanSubalgebra hs hc) : blockSubalgebra hs).1, (ComplexLieModel.v L).symm w⁆ = ComplexLieModel.v L (z • (ComplexLieModel.v L).symm w)
    rw [ComplexLieModel.monoElt, map_smul, LinearEquiv.apply_symm_apply, ← hcEq, ← hw1, ← mulVec_mulVec, hwe]
  obtain ⟨χ, hχ⟩ := WellFormed.norm_charpoly_root_le hs hc (coroot α) z W hW hb
  refine ⟨(chainLength α χ - 2 * chainTopCoeff α χ : ℤ), ?_⟩
  rw [← hχ, apply_coroot_eq_cast']
  push_cast; rfl

theorem WellFormed.span_bounded_elements_eq_top (hs : Condition L e) (hc : eligible L e 𝔰) : 𝔰 ≤ Submodule.span ℂ (exists_lattice_matrix_factorization L e 𝔰) := by
  haveI := fixedSubalgebra.isSimple hs
  haveI := cartanSubalgebra.isCartan hs hc
  intro t ht
  have htf : e *ᵥ t = t := WellFormed.mulVec_eq_self_of_mem_cartan hc ht
  let t' : cartanSubalgebra hs hc := ⟨⟨(ComplexLieModel.v L).symm t, by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm t) = ComplexLieModel.v L ((ComplexLieModel.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change ComplexLieModel.v L ((ComplexLieModel.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have h1 : t' ∈ Submodule.span ℂ (Set.range (rootSystem (cartanSubalgebra hs hc)).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]; exact Submodule.mem_top
  let f : cartanSubalgebra hs hc →ₗ[ℂ] Fin n → ℂ :=
    (ComplexLieModel.v L).toLinearMap ∘ₗ (blockSubalgebra hs).toSubmodule.subtype ∘ₗ (cartanSubalgebra hs hc).toSubmodule.subtype
  have h2 := Submodule.apply_mem_span_image_of_mem_span f h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  exact WellFormed.coroot_mem_rationalSpectrumSet hs hc α.1

end SectionL

section SectionM
variable {n : ℕ} {L : LieLattice2 n} {e : SquareMatrix n ℂ} {𝔰 : centralizerSet n ℂ}

def IsBlockAutomorphism (L : LieLattice2 n) (e g : SquareMatrix n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧
  ∀ a b : Fin n → ℂ, e *ᵥ a = a → e *ᵥ b = b → g *ᵥ (ad L ℂ a *ᵥ b) = ad L ℂ (g *ᵥ a) *ᵥ (g *ᵥ b)

theorem IsBlockAutomorphism.of_adjointConjugation {g : SquareMatrix n ℂ} (hg : boundFn L e g) : IsBlockAutomorphism L e g := by
  refine ⟨hg.1, hg.2.1, fun a b ha hb => ?_⟩
  have := congrArg (· *ᵥ b) (hg.2.2 a)
  simp only [← mulVec_mulVec] at this
  rwa [ha, hb] at this

theorem IsBlockAutomorphism.one2 : IsBlockAutomorphism L e 1 := ⟨isUnit_one, by rw [one_mul, mul_one], fun a b _ _ => by simp only [one_mulVec]⟩

theorem IsBlockAutomorphism.mul {g g' : SquareMatrix n ℂ} (h : IsBlockAutomorphism L e g) (h' : IsBlockAutomorphism L e g') : IsBlockAutomorphism L e (g * g') := by
  refine ⟨h.1.mul h'.1, by rw [mul_assoc, h'.2.1, ← mul_assoc, h.2.1, mul_assoc], fun a b ha hb => ?_⟩
  have ha' : e *ᵥ (g' *ᵥ a) = g' *ᵥ a := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, ha]
  have hb' : e *ᵥ (g' *ᵥ b) = g' *ᵥ b := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, hb]
  calc (g * g') *ᵥ (ad L ℂ a *ᵥ b) = g *ᵥ (g' *ᵥ (ad L ℂ a *ᵥ b)) := (mulVec_mulVec _ _ _).symm
    _ = g *ᵥ (ad L ℂ (g' *ᵥ a) *ᵥ (g' *ᵥ b)) := by rw [h'.2.2 a b ha hb]
    _ = ad L ℂ (g *ᵥ (g' *ᵥ a)) *ᵥ (g *ᵥ (g' *ᵥ b)) := h.2.2 _ _ ha' hb'
    _ = ad L ℂ ((g * g') *ᵥ a) *ᵥ ((g * g') *ᵥ b) := by
      rw [← mulVec_mulVec (M := g) (N := g') a, ← mulVec_mulVec (M := g) (N := g') b]

theorem IsBlockAutomorphism.of_mem_closure {g : SquareMatrix n ℂ} (hg : g ∈ neatCompatibleMonoid L e) : IsBlockAutomorphism L e g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact IsBlockAutomorphism.of_adjointConjugation hx.1
  | one => exact IsBlockAutomorphism.one2
  | mul x y _ _ hx hy => exact hx.mul hy

theorem IsBlockAutomorphism.inv2 {g : SquareMatrix n ℂ} (h : IsBlockAutomorphism L e g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ * e = e * g⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det g).1 h.1
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨h1, h2, ?_⟩
  calc g⁻¹ * e = g⁻¹ * e * (g * g⁻¹) := by rw [h1, mul_one]
    _ = g⁻¹ * (g * e) * g⁻¹ := by rw [h.2.1]; simp only [mul_assoc]
    _ = e * g⁻¹ := by rw [← mul_assoc g⁻¹ g e, h2, one_mul]

theorem WellFormed.change_support_weight_bound {g : SquareMatrix n ℂ} (hp : IsBlockAutomorphism L e g) {a b : Fin n → ℂ} (ha : e *ᵥ a = a) (hb : e *ᵥ b = b) :
    ad L ℂ a *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ (ad L ℂ (g *ᵥ a) *ᵥ b) := by
  obtain ⟨h1, h2, h3⟩ := hp.inv2
  have hb' : e *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ b := by rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, hb]
  have := hp.2.2 a _ ha hb'
  rw [mulVec_mulVec (M := g) (N := g⁻¹), h1, one_mulVec] at this
  rw [← this, mulVec_mulVec (M := g⁻¹) (N := g), h2, one_mulVec]

def WellFormed.restrictToCartan (hs : Condition L e) (hc : eligible L e 𝔰) (ω : SquareMatrix n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : cartanSubalgebra hs hc) : cartanSubalgebra hs hc :=
  ⟨⟨(ComplexLieModel.v L).symm (ω *ᵥ ComplexLieModel.v L h.1.1), by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm (ω *ᵥ ComplexLieModel.v L h.1.1)) = ComplexLieModel.v L ((ComplexLieModel.v L).symm (ω *ᵥ ComplexLieModel.v L h.1.1))
    rw [LinearEquiv.apply_symm_apply]; exact WellFormed.mulVec_eq_self_of_mem_cartan hc (hω _ h.2)⟩, by
    change ComplexLieModel.v L ((ComplexLieModel.v L).symm (ω *ᵥ ComplexLieModel.v L h.1.1)) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hω _ h.2⟩

theorem WellFormed.cartanAction_coe (hs : Condition L e) (hc : eligible L e 𝔰) (ω : SquareMatrix n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : cartanSubalgebra hs hc) :
    ComplexLieModel.v L (WellFormed.restrictToCartan hs hc ω hω h).1.1 = ω *ᵥ ComplexLieModel.v L h.1.1 := LinearEquiv.apply_symm_apply _ _

def WellFormed.commutingAction (hs : Condition L e) (g : SquareMatrix n ℂ) (hg : g * e = e * g) : blockSubalgebra hs →ₗ[ℂ] blockSubalgebra hs where
  toFun x := ⟨(ComplexLieModel.v L).symm (g *ᵥ ComplexLieModel.v L x.1), by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm (g *ᵥ ComplexLieModel.v L x.1)) = ComplexLieModel.v L ((ComplexLieModel.v L).symm (g *ᵥ ComplexLieModel.v L x.1))
    rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, ← hg, ← mulVec_mulVec,
      (show e *ᵥ ComplexLieModel.v L x.1 = ComplexLieModel.v L x.1 from x.2)]⟩
  map_add' x y := by
    apply Subtype.ext
    change (ComplexLieModel.v L).symm (g *ᵥ ComplexLieModel.v L (x.1 + y.1)) =
      (ComplexLieModel.v L).symm (g *ᵥ ComplexLieModel.v L x.1) + (ComplexLieModel.v L).symm (g *ᵥ ComplexLieModel.v L y.1)
    rw [map_add, mulVec_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (ComplexLieModel.v L).symm (g *ᵥ ComplexLieModel.v L (c • x.1)) = c • (ComplexLieModel.v L).symm (g *ᵥ ComplexLieModel.v L x.1)
    rw [map_smul, mulVec_smul, map_smul]

theorem WellFormed.matrixAction_coe (hs : Condition L e) (g : SquareMatrix n ℂ) (hg : g * e = e * g) (x : blockSubalgebra hs) :
    ComplexLieModel.v L (WellFormed.commutingAction hs g hg x).1 = g *ᵥ ComplexLieModel.v L x.1 := LinearEquiv.apply_symm_apply _ _

def WellFormed.conjMem (hs : Condition L e) (hc : eligible L e 𝔰) [(cartanSubalgebra hs hc).IsCartanSubalgebra] (g : SquareMatrix n ℂ) (hp : IsBlockAutomorphism L e g)
    (hω : ∀ t ∈ 𝔰, g *ᵥ t ∈ 𝔰) (χ : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs) where
  toFun h := χ (WellFormed.restrictToCartan hs hc g hω h)
  genWeightSpace_ne_bot' := by
    obtain ⟨v, hWitness, hvNeZero⟩ := χ.exists_ne_zero
    obtain ⟨h1, h2, h3⟩ := hp.inv2
    intro hbot
    have hmem : WellFormed.commutingAction hs g⁻¹ h3 v ∈ genWeightSpace (blockSubalgebra hs) (fun h => χ (WellFormed.restrictToCartan hs hc g hω h)) := by
      rw [mem_genWeightSpace]
      intro h
      obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).1 hWitness (WellFormed.restrictToCartan hs hc g hω h)
      refine ⟨k, ?_⟩
      have hcomm : (toEnd ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs) h - χ (WellFormed.restrictToCartan hs hc g hω h) • 1) ∘ₗ WellFormed.commutingAction hs g⁻¹ h3 =
          WellFormed.commutingAction hs g⁻¹ h3 ∘ₗ (toEnd ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs) (WellFormed.restrictToCartan hs hc g hω h) - χ (WellFormed.restrictToCartan hs hc g hω h) • 1) := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change ad L ℂ (ComplexLieModel.v L h.1.1) *ᵥ (g⁻¹ *ᵥ ComplexLieModel.v L x.1) - χ (WellFormed.restrictToCartan hs hc g hω h) • (g⁻¹ *ᵥ ComplexLieModel.v L x.1) =
          g⁻¹ *ᵥ (ad L ℂ (g *ᵥ ComplexLieModel.v L h.1.1) *ᵥ ComplexLieModel.v L x.1 - χ (WellFormed.restrictToCartan hs hc g hω h) • ComplexLieModel.v L x.1)
        rw [mulVec_sub, mulVec_smul, WellFormed.change_support_weight_bound hp (show e *ᵥ ComplexLieModel.v L h.1.1 = ComplexLieModel.v L h.1.1 from h.1.2)
          (show e *ᵥ ComplexLieModel.v L x.1 = ComplexLieModel.v L x.1 from x.2)]
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm k) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at this
      exact this
    rw [hbot, LieSubmodule.mem_bot] at hmem
    apply hvNeZero
    have hh : g *ᵥ ComplexLieModel.v L (WellFormed.commutingAction hs g⁻¹ h3 v).1 = g *ᵥ ComplexLieModel.v L (0 : blockSubalgebra hs).1 := by rw [hmem]
    rw [WellFormed.matrixAction_coe, mulVec_mulVec, h1, one_mulVec] at hh
    apply Subtype.ext
    apply (ComplexLieModel.v L).injective
    rw [hh]
    change g *ᵥ ComplexLieModel.v L (0 : ComplexLieModel L) = ComplexLieModel.v L (0 : ComplexLieModel L)
    rw [map_zero, mulVec_zero]

theorem WellFormed.det (hs : Condition L e) (hc : eligible L e 𝔰) [LieAlgebra.IsSimple ℂ (blockSubalgebra hs)] [(cartanSubalgebra hs hc).IsCartanSubalgebra]
    (ω₁ ω₂ : SquareMatrix n ℂ) (h₁ : ∀ t ∈ 𝔰, ω₁ *ᵥ t ∈ 𝔰) (h₂ : ∀ t ∈ 𝔰, ω₂ *ᵥ t ∈ 𝔰)
    (h : ∀ (χ : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) (t : cartanSubalgebra hs hc), χ (WellFormed.restrictToCartan hs hc ω₁ h₁ t) = χ (WellFormed.restrictToCartan hs hc ω₂ h₂ t)) :
    ∀ b ∈ 𝔰, ω₁ *ᵥ b = ω₂ *ᵥ b := by
  intro b hb
  have hbf : e *ᵥ b = b := WellFormed.mulVec_eq_self_of_mem_cartan hc hb
  let t : cartanSubalgebra hs hc := ⟨⟨(ComplexLieModel.v L).symm b, by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm b) = ComplexLieModel.v L ((ComplexLieModel.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hbf⟩, by
    change ComplexLieModel.v L ((ComplexLieModel.v L).symm b) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have hDualSubZero : ∀ f : Module.Dual ℂ (cartanSubalgebra hs hc), f (WellFormed.restrictToCartan hs hc ω₁ h₁ t - WellFormed.restrictToCartan hs hc ω₂ h₂ t) = 0 := by
    intro f
    have hf : f ∈ Submodule.span ℂ (Set.range (Weight.toLinear ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs))) := by
      rw [span_weight_eq_top]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [map_sub, Weight.toLinear_apply, Weight.toLinear_apply, h χ t, sub_self]
    | zero => exact LinearMap.zero_apply _
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  have hd := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 hDualSubZero
  have := congrArg (fun x : cartanSubalgebra hs hc => ComplexLieModel.v L x.1.1) (sub_eq_zero.1 hd)
  simp only [WellFormed.cartanAction_coe] at this
  rwa [show ComplexLieModel.v L t.1.1 = b from LinearEquiv.apply_symm_apply _ _] at this

theorem WellFormed.self_pow_self_le {k m : ℕ} (h : k ≤ m) : k ^ k ≤ m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.le_zero.1 h]
  · exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right hm h)

theorem WellFormed.card (hs : Condition L e) (hc : eligible L e 𝔰) [LieAlgebra.IsSimple ℂ (blockSubalgebra hs)] [(cartanSubalgebra hs hc).IsCartanSubalgebra] :
    Fintype.card (Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) ≤ n := by
  classical
  have hind : iSupIndep fun χ : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs) =>
      (genWeightSpace (blockSubalgebra hs) χ : Submodule ℂ (blockSubalgebra hs)) :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs))
  have h1 := hind.subtype_ne_bot_le_finrank
  have h2 : Fintype.card (Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) ≤
      Fintype.card {χ : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs) // (genWeightSpace (blockSubalgebra hs) χ : Submodule ℂ (blockSubalgebra hs)) ≠ ⊥} :=
    Fintype.card_le_of_injective (fun χ => ⟨χ, by simpa using χ.genWeightSpace_ne_bot⟩)
      (fun a b hab => by simpa using congrArg Subtype.val hab)
  have h3 : Module.finrank ℂ (blockSubalgebra hs) ≤ n :=
    calc Module.finrank ℂ (blockSubalgebra hs) ≤ Module.finrank ℂ (ComplexLieModel L) := Submodule.finrank_le (blockSubalgebra hs).toSubmodule
      _ = n := Module.finrank_fin_fun ℂ
  omega

theorem WellFormed.fin (hs : Condition L e) (hc : eligible L e 𝔰) : ∃ s : Finset (SquareMatrix n ℂ), s.card ≤ n ^ n ∧ ↑s ⊆ goodSet4 L e 𝔰 ∧
    ∀ ω ∈ goodSet4 L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b := by
  classical
  haveI := fixedSubalgebra.isSimple hs
  haveI := cartanSubalgebra.isCartan hs hc
  have hmaps : ∀ ω ∈ goodSet4 L e 𝔰, ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰 := fun ω hω t ht => by
    rw [← hω.2]; exact Submodule.mem_map_of_mem ht
  let R : {ω // ω ∈ goodSet4 L e 𝔰} → (Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs) → Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) := fun ω =>
    WellFormed.conjMem hs hc ω.1 (IsBlockAutomorphism.of_mem_closure ω.2.1) (hmaps ω.1 ω.2)
  let pick : (Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs) → Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) → SquareMatrix n ℂ := fun τ =>
    if hτ : ∃ ω, R ω = τ then hτ.choose.1 else 1
  have h1 : (1 : SquareMatrix n ℂ) ∈ goodSet4 L e 𝔰 := ⟨(neatCompatibleMonoid L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hPickMem : ∀ τ, pick τ ∈ goodSet4 L e 𝔰 := fun τ => by
    simp only [pick]
    split_ifs with hτ
    exacts [hτ.choose.2, h1]
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · calc (Finset.univ.image pick).card
        ≤ (Finset.univ : Finset (Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs) → Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs))).card :=
          Finset.card_image_le
      _ = Fintype.card (Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) ^ Fintype.card (Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) := by
          rw [Finset.card_univ, Fintype.card_fun]
      _ ≤ n ^ n := WellFormed.self_pow_self_le (WellFormed.card hs hc)
  · intro ω hω
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hω
    exact hPickMem τ
  · intro ω hω
    refine ⟨pick (R ⟨ω, hω⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hex : ∃ ω', R ω' = R ⟨ω, hω⟩ := ⟨⟨ω, hω⟩, rfl⟩
    have hp : pick (R ⟨ω, hω⟩) = hex.choose.1 := by
      simp only [pick]
      rw [dif_pos hex]
    have hR : R hex.choose = R ⟨ω, hω⟩ := hex.choose_spec
    rw [hp]
    exact WellFormed.det hs hc ω hex.choose.1 (hmaps ω hω) (hmaps _ hex.choose.2)
      (fun χ t => (congrArg (fun f => (f χ : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) t) hR).symm)

end SectionM

section SectionN
variable {n : ℕ} {L : LieLattice2 n} {e : SquareMatrix n ℂ}

instance ComplexLieModel.moduleRat (L : LieLattice2 n) : Module ℚ (ComplexLieModel L) := inferInstanceAs (Module ℚ (Fin n → ℂ))
instance ComplexLieModel.tow (L : LieLattice2 n) : IsScalarTower ℚ ℂ (ComplexLieModel L) := inferInstanceAs (IsScalarTower ℚ ℂ (Fin n → ℂ))

theorem WellFormed.exp_mulVec_eq_partial_sum {N : SquareMatrix n ℂ} {k j : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (hWitness : (N ^ j) *ᵥ v = 0) :
    IsNilpotent.exp N *ᵥ v = ∑ i ∈ Finset.range j, ((i.factorial : ℚ)⁻¹ • (N ^ i *ᵥ v)) := by
  have hK : N ^ (k + j) = 0 := by rw [pow_add, hN, zero_mul]
  rw [IsNilpotent.exp_eq_sum hK, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left j k)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [← Nat.sub_add_cancel hi, pow_add, ← mulVec_mulVec, hWitness, mulVec_zero, smul_zero]

theorem WellFormed.exp_mulVec_of_sq_zero {N : SquareMatrix n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (hWitness : N *ᵥ (N *ᵥ v) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v := by
  rw [WellFormed.exp_mulVec_eq_partial_sum hN (j := 2) (by rw [pow_two, ← mulVec_mulVec, hWitness])]
  simp [Finset.sum_range_succ]

theorem WellFormed.cellsFromWires (x : Fin n → ℂ) : ((2 : ℚ)⁻¹) • x = (1 / 2 : ℂ) • x := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]; norm_num

theorem WellFormed.exp_mulVec_of_cube_zero {N : SquareMatrix n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (hWitness : N *ᵥ (N *ᵥ (N *ᵥ v)) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v + (1 / 2 : ℂ) • (N *ᵥ (N *ᵥ v)) := by
  rw [WellFormed.exp_mulVec_eq_partial_sum hN (j := 3) (by rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, hWitness])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mulVec, pow_two,
    ← mulVec_mulVec]
  rw [← WellFormed.cellsFromWires]
  norm_num [Nat.factorial]

theorem WellFormed.exp_commute_of_commute {N : SquareMatrix n ℂ} (h : N * e = e * N) : IsNilpotent.exp N * e = e * IsNilpotent.exp N := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_left h i).eq]

theorem WellFormed.exp_isUnipotent {N : SquareMatrix n ℂ} (hN : IsNilpotent N) : IsNeat (IsNilpotent.exp N) := by
  have hSpectrumOne : ∀ z ∈ spectrum ℂ (IsNilpotent.exp N), z = 1 := by
    intro z hz
    by_contra h1
    rw [spectrum.mem_iff] at hz
    apply hz
    have hn : IsNilpotent (-(IsNilpotent.exp N - 1)) := (IsNilpotent.isNilpotent_exp_sub_one hN).neg
    have heq : algebraMap ℂ (SquareMatrix n ℂ) z - IsNilpotent.exp N =
        algebraMap ℂ (SquareMatrix n ℂ) (z - 1) + -(IsNilpotent.exp N - 1) := by
      rw [map_sub, map_one]; abel
    rw [heq]
    exact hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 h1)).map _)
      (Algebra.commutes (z - 1) _).symm
  intro z hz _
  have hle : Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ (IsNilpotent.exp N)} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    intro u hu
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    exact Units.ext (by simpa using hSpectrumOne _ hu)
  exact Subgroup.mem_bot.1 (hle hz)

theorem WellFormed.adjointConjugation_of_isBlockAutomorphism {g : SquareMatrix n ℂ} (he : e * e = e) (hp : IsBlockAutomorphism L e g) : boundFn L e g := by
  refine ⟨hp.1, hp.2.1, fun x => ?_⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have h2 : e *ᵥ (e *ᵥ u) = e *ᵥ u := by rw [mulVec_mulVec, he]
  exact hp.2.2 _ _ h1 h2

end SectionN

section SectionO
variable {n : ℕ} {L : LieLattice2 n} {e : SquareMatrix n ℂ}

def WellFormed.shiftDerivation (hs : Condition L e) (x : blockSubalgebra hs) : LieDerivation ℂ (blockSubalgebra hs) (blockSubalgebra hs) :=
  { toLinearMap := LieAlgebra.ad ℂ (blockSubalgebra hs) x
    leibniz' := fun a b => by
      simp only [LieAlgebra.ad_apply]
      rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
      abel }

theorem WellFormed.scale2 (hs : Condition L e) (x w : blockSubalgebra hs) (i : ℕ) :
    (ad L ℂ (ComplexLieModel.v L x.1) * e) ^ i *ᵥ ComplexLieModel.v L w.1 = ComplexLieModel.v L (((LieAlgebra.ad ℂ (blockSubalgebra hs) x) ^ i) w).1 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    have h1 : (ad L ℂ (ComplexLieModel.v L x.1) * e) *ᵥ ComplexLieModel.v L w.1 = ComplexLieModel.v L ((LieAlgebra.ad ℂ (blockSubalgebra hs) x) w).1 := by
      rw [← mulVec_mulVec, (show e *ᵥ ComplexLieModel.v L w.1 = ComplexLieModel.v L w.1 from w.2), LieAlgebra.ad_apply]
      exact (ComplexLieModel.monoElt L x.1 w.1).symm
    rw [pow_succ, ← mulVec_mulVec, h1, ih, pow_succ, Module.End.mul_apply]

theorem WellFormed.isNilpotent_ad_mul_of_isNilpotent (hs : Condition L e) (x : blockSubalgebra hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (blockSubalgebra hs) x)) :
    IsNilpotent (ad L ℂ (ComplexLieModel.v L x.1) * e) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k + 1, Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec, pow_succ, ← mulVec_mulVec]
  have hmem : e *ᵥ ((ad L ℂ (ComplexLieModel.v L x.1) * e) *ᵥ u) = (ad L ℂ (ComplexLieModel.v L x.1) * e) *ᵥ u := by
    rw [mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  let w : blockSubalgebra hs := ⟨(ComplexLieModel.v L).symm ((ad L ℂ (ComplexLieModel.v L x.1) * e) *ᵥ u), by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm _) = ComplexLieModel.v L ((ComplexLieModel.v L).symm _)
    rw [LinearEquiv.apply_symm_apply]; exact hmem⟩
  have := WellFormed.scale2 hs x w k
  rw [hk, LinearMap.zero_apply,
    show ComplexLieModel.v L w.1 = (ad L ℂ (ComplexLieModel.v L x.1) * e) *ᵥ u from LinearEquiv.apply_symm_apply _ _] at this
  rw [this]
  change ComplexLieModel.v L (0 : ComplexLieModel L) = 0
  exact map_zero _

theorem WellFormed.exp_properties (hs : Condition L e) (x w : blockSubalgebra hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (blockSubalgebra hs) x)) :
    IsNilpotent.exp (ad L ℂ (ComplexLieModel.v L x.1) * e) *ᵥ ComplexLieModel.v L w.1 =
      ComplexLieModel.v L ((IsNilpotent.exp (LieAlgebra.ad ℂ (blockSubalgebra hs) x)) w).1 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := WellFormed.isNilpotent_ad_mul_of_isNilpotent hs x ⟨k, hk⟩
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m k) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m k) hk), Matrix.sum_mulVec, LinearMap.sum_apply]
  let ι : blockSubalgebra hs →ₗ[ℂ] Fin n → ℂ := (ComplexLieModel.v L).toLinearMap ∘ₗ (blockSubalgebra hs).toSubmodule.subtype
  change _ = ι _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, WellFormed.scale2, LinearMap.smul_apply, map_rat_smul]
  rfl

theorem WellFormed.isBlockAutomorphism_exp_ad (hs : Condition L e) (x : blockSubalgebra hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (blockSubalgebra hs) x)) :
    IsBlockAutomorphism L e (IsNilpotent.exp (ad L ℂ (ComplexLieModel.v L x.1) * e)) := by
  have hN := WellFormed.isNilpotent_ad_mul_of_isNilpotent hs x hx
  have hc : (ad L ℂ (ComplexLieModel.v L x.1) * e) * e = e * (ad L ℂ (ComplexLieModel.v L x.1) * e) := by
    rw [mul_assoc, hs.1, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  refine ⟨IsNilpotent.isUnit_exp hN, WellFormed.exp_commute_of_commute hc, fun a b ha hb => ?_⟩
  let a' : blockSubalgebra hs := ⟨(ComplexLieModel.v L).symm a, by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm a) = ComplexLieModel.v L ((ComplexLieModel.v L).symm a)
    rw [LinearEquiv.apply_symm_apply]; exact ha⟩
  let b' : blockSubalgebra hs := ⟨(ComplexLieModel.v L).symm b, by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm b) = ComplexLieModel.v L ((ComplexLieModel.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have hAPreimage : ComplexLieModel.v L a'.1 = a := LinearEquiv.apply_symm_apply _ _
  have hBPreimage : ComplexLieModel.v L b'.1 = b := LinearEquiv.apply_symm_apply _ _
  have e1 : ad L ℂ a *ᵥ b = ComplexLieModel.v L ⁅a', b'⁆.1 := by
    rw [← hAPreimage, ← hBPreimage]; exact (ComplexLieModel.monoElt L a'.1 b'.1).symm
  have key : IsNilpotent.exp (LieAlgebra.ad ℂ (blockSubalgebra hs) x) ⁅a', b'⁆ =
      ⁅IsNilpotent.exp (LieAlgebra.ad ℂ (blockSubalgebra hs) x) a', IsNilpotent.exp (LieAlgebra.ad ℂ (blockSubalgebra hs) x) b'⁆ := by
    have := (LieDerivation.exp (WellFormed.shiftDerivation hs x) hx).map_lie a' b'
    exact this
  rw [e1, WellFormed.exp_properties hs x _ hx, key]
  conv_rhs => rw [← hAPreimage, ← hBPreimage, WellFormed.exp_properties hs x _ hx, WellFormed.exp_properties hs x _ hx]
  exact ComplexLieModel.monoElt L _ _

end SectionO

section SectionP
variable {n : ℕ} {L : LieLattice2 n} {e : SquareMatrix n ℂ} {𝔰 : centralizerSet n ℂ}

theorem WellFormed.exp_triple_mulVec_reflection {N₁ N₂ : SquareMatrix n ℂ} {k₁ k₂ : ℕ} (h₁ : N₁ ^ k₁ = 0) (h₂ : N₂ ^ k₂ = 0) {t E F h : Fin n → ℂ} (a : ℂ)
    (p₁ : N₁ *ᵥ t = -(a • E)) (p₂ : N₁ *ᵥ E = 0) (p₃ : N₁ *ᵥ h = -(2 • E))
    (q₁ : N₂ *ᵥ t = -(a • F)) (q₂ : N₂ *ᵥ F = 0) (q₃ : N₂ *ᵥ E = h) (hNhEq : N₂ *ᵥ h = -(2 • F)) :
    (IsNilpotent.exp N₁ * IsNilpotent.exp N₂ * IsNilpotent.exp N₁) *ᵥ t = t - a • h := by
  rw [two_nsmul] at p₃ hNhEq
  have hExpT : IsNilpotent.exp N₁ *ᵥ t = t - a • E := by
    rw [WellFormed.exp_mulVec_of_sq_zero h₁ (by rw [p₁, mulVec_neg, mulVec_smul, p₂, smul_zero, neg_zero]), p₁]; module
  have hExpE : IsNilpotent.exp N₁ *ᵥ E = E := by
    rw [WellFormed.exp_mulVec_of_sq_zero h₁ (by rw [p₂, mulVec_zero]), p₂, add_zero]
  have hExpH : IsNilpotent.exp N₁ *ᵥ h = h - 2 • E := by
    rw [WellFormed.exp_mulVec_of_sq_zero h₁ (by rw [p₃, mulVec_neg, mulVec_add, p₂, add_zero, neg_zero]), p₃]; module
  have hExpT2 : IsNilpotent.exp N₂ *ᵥ t = t - a • F := by
    rw [WellFormed.exp_mulVec_of_sq_zero h₂ (by rw [q₁, mulVec_neg, mulVec_smul, q₂, smul_zero, neg_zero]), q₁]; module
  have hExpN2E : IsNilpotent.exp N₂ *ᵥ E = E + h - F := by
    rw [WellFormed.exp_mulVec_of_cube_zero h₂ (by rw [q₃, hNhEq, mulVec_neg, mulVec_add, q₂, add_zero, neg_zero]), q₃, hNhEq]; module
  rw [← mulVec_mulVec, ← mulVec_mulVec, hExpT, mulVec_sub, mulVec_smul, hExpT2, hExpN2E]
  have : t - a • F - a • (E + h - F) = t - a • E - a • h := by module
  rw [this, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, hExpT, hExpE, hExpH]
  module

theorem WellFormed.exists_reflection_mem_goodSet (hs : Condition L e) (hc : eligible L e 𝔰) [LieAlgebra.IsSimple ℂ (blockSubalgebra hs)] [(cartanSubalgebra hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) (hα : α.IsNonZero) :
    ∃ g ∈ goodSet4 L e 𝔰, ∀ t' : cartanSubalgebra hs hc, g *ᵥ ComplexLieModel.v L t'.1.1 =
      ComplexLieModel.v L (t' - α t' • coroot α : cartanSubalgebra hs hc).1.1 := by
  obtain ⟨h, E, F, ht, hE, hF⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have hHEqCoroot : h = ((coroot α : cartanSubalgebra hs hc) : blockSubalgebra hs) := ht.h_eq_coroot hα hE hF
  have hα0 : (α : cartanSubalgebra hs hc → ℂ) ≠ 0 := hα
  have hα1 : ((-α : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) : cartanSubalgebra hs hc → ℂ) ≠ 0 := by
    intro h0; apply hα0; funext x; have := congrFun h0 x; simpa using this
  have hAdENilp : IsNilpotent (LieAlgebra.ad ℂ (blockSubalgebra hs) E) := isNilpotent_ad_of_mem_rootSpace (cartanSubalgebra hs hc) hα0 hE
  have hF' : -F ∈ rootSpace (cartanSubalgebra hs hc) (-α : Weight ℂ (cartanSubalgebra hs hc) (blockSubalgebra hs)) := neg_mem hF
  have hAdNegFNilp : IsNilpotent (LieAlgebra.ad ℂ (blockSubalgebra hs) (-F)) := isNilpotent_ad_of_mem_rootSpace (cartanSubalgebra hs hc) hα1 hF'
  let ι : blockSubalgebra hs →ₗ[ℂ] Fin n → ℂ := (ComplexLieModel.v L).toLinearMap ∘ₗ (blockSubalgebra hs).toSubmodule.subtype
  have hN : ∀ x y : blockSubalgebra hs, (ad L ℂ (ComplexLieModel.v L x.1) * e) *ᵥ ι y = ι ⁅x, y⁆ := fun x y => by
    have := WellFormed.scale2 hs x y 1
    rw [pow_one, pow_one, LieAlgebra.ad_apply] at this
    exact this
  have hg₁ : IsNilpotent.exp (ad L ℂ (ComplexLieModel.v L E.1) * e) ∈ neatCompatibleMonoid L e :=
    Submonoid.subset_closure ⟨WellFormed.adjointConjugation_of_isBlockAutomorphism hs.1 (WellFormed.isBlockAutomorphism_exp_ad hs E hAdENilp), WellFormed.exp_isUnipotent (WellFormed.isNilpotent_ad_mul_of_isNilpotent hs E hAdENilp)⟩
  have hg₂ : IsNilpotent.exp (ad L ℂ (ComplexLieModel.v L (-F).1) * e) ∈ neatCompatibleMonoid L e :=
    Submonoid.subset_closure ⟨WellFormed.adjointConjugation_of_isBlockAutomorphism hs.1 (WellFormed.isBlockAutomorphism_exp_ad hs (-F) hAdNegFNilp), WellFormed.exp_isUnipotent (WellFormed.isNilpotent_ad_mul_of_isNilpotent hs (-F) hAdNegFNilp)⟩
  obtain ⟨k₁, hk₁⟩ := WellFormed.isNilpotent_ad_mul_of_isNilpotent hs E hAdENilp
  obtain ⟨k₂, hk₂⟩ := WellFormed.isNilpotent_ad_mul_of_isNilpotent hs (-F) hAdNegFNilp
  have hact : ∀ t' : cartanSubalgebra hs hc, (IsNilpotent.exp (ad L ℂ (ComplexLieModel.v L E.1) * e) *
      IsNilpotent.exp (ad L ℂ (ComplexLieModel.v L (-F).1) * e) * IsNilpotent.exp (ad L ℂ (ComplexLieModel.v L E.1) * e)) *ᵥ
        ComplexLieModel.v L t'.1.1 = ComplexLieModel.v L (t' - α t' • coroot α : cartanSubalgebra hs hc).1.1 := by
    intro t'
    have hres := WellFormed.exp_triple_mulVec_reflection hk₁ hk₂ (t := ι (t' : blockSubalgebra hs)) (E := ι E) (F := ι F) (h := ι h) (α t')
      (by rw [hN, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hE t',
        map_neg, map_smul])
      (by rw [hN, lie_self, map_zero])
      (by rw [hN, ← lie_skew, ht.lie_h_e_nsmul, map_neg, map_nsmul])
      (by
        rw [hN]
        have : ⁅-F, (t' : blockSubalgebra hs)⁆ = -(α t' • F) := by
          rw [neg_lie, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hF t']
          simp
        rw [this, map_neg, map_smul])
      (by rw [hN, neg_lie, lie_self, neg_zero, map_zero])
      (by rw [hN, neg_lie, lie_skew, ht.lie_e_f])
      (by rw [hN, neg_lie, lie_skew, ht.lie_h_f_nsmul, map_neg, map_nsmul])
    refine hres.trans ?_
    rw [hHEqCoroot]
    rfl
  refine ⟨_, ⟨mul_mem (mul_mem hg₁ hg₂) hg₁, ?_⟩, hact⟩
  have hRootCoroot : (α : cartanSubalgebra hs hc → ℂ) (coroot α) = 2 := root_apply_coroot hα
  have hmem : ∀ t' : cartanSubalgebra hs hc, ComplexLieModel.v L t'.1.1 ∈ 𝔰 := fun t' => t'.2
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htf : e *ᵥ t = t := WellFormed.mulVec_eq_self_of_mem_cartan hc ht
    let t' : cartanSubalgebra hs hc := ⟨⟨(ComplexLieModel.v L).symm t, by
      change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm t) = ComplexLieModel.v L ((ComplexLieModel.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change ComplexLieModel.v L ((ComplexLieModel.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    have := hact t'
    rw [show ComplexLieModel.v L t'.1.1 = t from LinearEquiv.apply_symm_apply _ _] at this
    change _ *ᵥ t ∈ 𝔰
    rw [this]
    exact hmem _
  · intro t ht
    have htf : e *ᵥ t = t := WellFormed.mulVec_eq_self_of_mem_cartan hc ht
    let t' : cartanSubalgebra hs hc := ⟨⟨(ComplexLieModel.v L).symm t, by
      change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm t) = ComplexLieModel.v L ((ComplexLieModel.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change ComplexLieModel.v L ((ComplexLieModel.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    let t₂ : cartanSubalgebra hs hc := t' - α t' • coroot α
    refine ⟨ComplexLieModel.v L t₂.1.1, hmem t₂, ?_⟩
    change _ *ᵥ ComplexLieModel.v L t₂.1.1 = t
    rw [hact t₂]
    have h2 : t₂ - α t₂ • coroot α = t' := by
      have : α t₂ = -(α t') := by
        simp only [t₂, map_sub, map_smul, hRootCoroot, smul_eq_mul]
        ring
      rw [this]
      simp only [t₂]
      module
    rw [h2]
    exact LinearEquiv.apply_symm_apply _ _

theorem WellFormed.le_span_mulVec_image (hs : Condition L e) (hc : eligible L e 𝔰) : ∀ ν ∈ 𝔰, ν ≠ 0 →
    𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' goodSet4 L e 𝔰) := by
  haveI := fixedSubalgebra.isSimple hs
  haveI := cartanSubalgebra.isCartan hs hc
  intro ν hν hNuCond
  set Q := Submodule.span ℂ ((· *ᵥ ν) '' goodSet4 L e 𝔰) with hQDef
  let restrictMap : cartanSubalgebra hs hc →ₗ[ℂ] Fin n → ℂ :=
    (ComplexLieModel.v L).toLinearMap ∘ₗ (blockSubalgebra hs).toSubmodule.subtype ∘ₗ (cartanSubalgebra hs hc).toSubmodule.subtype
  let q : Submodule ℂ (cartanSubalgebra hs hc) := Q.comap restrictMap
  have h1 : (1 : SquareMatrix n ℂ) ∈ goodSet4 L e 𝔰 := ⟨(neatCompatibleMonoid L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hmul : ∀ g ∈ goodSet4 L e 𝔰, ∀ ω ∈ goodSet4 L e 𝔰, g * ω ∈ goodSet4 L e 𝔰 := fun g hg ω hω =>
    ⟨mul_mem hg.1 hω.1, by rw [Matrix.mulVecLin_mul, Submodule.map_comp, hω.2, hg.2]⟩
  have hQ : ∀ g ∈ goodSet4 L e 𝔰, ∀ y ∈ Q, g *ᵥ y ∈ Q := by
    intro g hg y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * ω, hmul g hg ω hω, (mulVec_mulVec _ _ _).symm⟩
    | zero => rw [mulVec_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [mulVec_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Q.smul_mem a hx
  have hνf : e *ᵥ ν = ν := WellFormed.mulVec_eq_self_of_mem_cartan hc hν
  let ν' : cartanSubalgebra hs hc := ⟨⟨(ComplexLieModel.v L).symm ν, by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm ν) = ComplexLieModel.v L ((ComplexLieModel.v L).symm ν)
    rw [LinearEquiv.apply_symm_apply]; exact hνf⟩, by
    change ComplexLieModel.v L ((ComplexLieModel.v L).symm ν) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hν⟩
  have hq : q = ⊤ := by
    refine RootPairing.IsIrreducible.eq_top_of_invtSubmodule_coreflection (P := rootSystem (cartanSubalgebra hs hc)) q
      (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro t' ht'
      obtain ⟨g, hg, hact⟩ := WellFormed.exists_reflection_mem_goodSet hs hc i.1 (LieSubalgebra.isNonZero_coe_root i)
      change restrictMap (t' - i.1 t' • coroot i.1) ∈ Q
      have := hact t'
      change g *ᵥ restrictMap t' = restrictMap (t' - i.1 t' • coroot i.1) at this
      rw [← this]
      exact hQ g hg _ ht'
    · intro hbot
      have hNuMemQ : ν' ∈ q := by
        change restrictMap ν' ∈ Q
        rw [show restrictMap ν' = ν from LinearEquiv.apply_symm_apply (ComplexLieModel.v L) ν]
        exact Submodule.subset_span ⟨1, h1, one_mulVec ν⟩
      rw [hbot, Submodule.mem_bot] at hNuMemQ
      apply hNuCond
      have := congrArg restrictMap hNuMemQ
      rwa [map_zero, show restrictMap ν' = ν from LinearEquiv.apply_symm_apply (ComplexLieModel.v L) ν] at this
  intro t ht
  have htf : e *ᵥ t = t := WellFormed.mulVec_eq_self_of_mem_cartan hc ht
  let t' : cartanSubalgebra hs hc := ⟨⟨(ComplexLieModel.v L).symm t, by
    change e *ᵥ ComplexLieModel.v L ((ComplexLieModel.v L).symm t) = ComplexLieModel.v L ((ComplexLieModel.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change ComplexLieModel.v L ((ComplexLieModel.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have : t' ∈ q := hq ▸ Submodule.mem_top
  have h2 : restrictMap t' ∈ Q := this
  rwa [show restrictMap t' = t from LinearEquiv.apply_symm_apply (ComplexLieModel.v L) t] at h2

end SectionP

theorem wellFormed_holds : WellFormed := by
  intro n
  exact ⟨n ^ n, fun L e 𝔰 _ hs hc => ⟨WellFormed.fin hs hc, WellFormed.le_span_mulVec_image hs hc, WellFormed.span_bounded_elements_eq_top hs hc⟩⟩

end PureShimura2.EffectiveLieBound
