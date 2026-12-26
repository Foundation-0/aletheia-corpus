/- Reading edition
Relates complexified adjoint actions to complex conjugation and real coordinate subspaces,
then deduces from the grading input that invariant subspaces admit complements for the
relevant derivation families.
-/

import P.PureShimura.R.ReductionInterfacesForLieGaloisBounds
import P.PureShimura.C.CompactFormComplementArguments
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity.CoordinatePair
open Matrix Finset PureShimura2.L Module
open scoped ComplexOrder

variable {n : ℕ} {L : LieLattice2 n}
theorem intStep (z u : Vec2 n ℂ) : star (ad L ℂ z *ᵥ u) = ad L ℂ (star z) *ᵥ star u := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem star_ofReal_vec2 (y : Vec2 n ℝ) : star (permutationTags y) = permutationTags y := funext fun i => Complex.conj_ofReal (y i)
theorem exceptionRateNNReal (y : Vec2 n ℂ) (w : Vec2 n ℂ) : twistMatrix L y *ᵥ w = w + (2 : ℂ) • ad L ℂ y *ᵥ ad L ℂ y *ᵥ w := by
  rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem star_involution_mulVec (y : Vec2 n ℝ) (w : Vec2 n ℂ) : star (twistMatrix L (permutationTags y) *ᵥ w) = twistMatrix L (permutationTags y) *ᵥ star w := by
  rw [exceptionRateNNReal, exceptionRateNNReal, star_add, star_smul, intStep, intStep, star_ofReal_vec2, star_ofNat]
variable (L) in
def adEnd : Vec2 n ℂ →ₗ[ℂ] End ℂ (Vec2 n ℂ) := toLin'.toLinearMap ∘ₗ adLinear L ℂ
theorem monoElt (x v : Vec2 n ℂ) : adEnd L x v = ad L ℂ x *ᵥ v := rfl
theorem span_le_of_real_mem {U : RationalSubspace n} {W : Submodule ℂ (Vec2 n ℂ)} (h : ∀ x ∈ U, permutationTags (countable_algebraicClosure_rat x) ∈ W) : degreeBlock U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem lieCenter {D : Datum2} {U : RationalSubspace D.n} {c : Vec2 D.n ℂ} : IsAnnihilated (adEnd D.L) (degreeBlock U) c ↔ c ∈ degreeBlock (D.lieCenter U) := by
  refine ⟨fun h => mem_rationalSpan_iff_forall_functional.2 fun φ => mem_centralizer_iff2.2 fun x a => funext fun i => ?_, fun h => span_le_of_real_mem (W := LinearMap.ker ((adEnd D.L).flip c))
    fun x a => span_le_of_real_mem (W := LinearMap.ker (adEnd D.L (permutationTags (countable_algebraicClosure_rat x)))) (fun z b => ?_) h⟩
  · have := congrArg φ (congrFun (h _ (Submodule.subset_span ⟨x, a, rfl⟩)) i)
    rw [monoElt, ad_complexify, ad_rat_cast_real] at this
    simpa [realMatrix, mulVec, dotProduct, ← Rat.smul_def] using this
  · rw [LinearMap.mem_ker, monoElt, ad_complexify, ← complexify_mulVec2, ad_cast_mulVec_cast, mem_centralizer_iff2.1 b x a]
    exact funext fun _ => by simp [permutationTags, countable_algebraicClosure_rat]

theorem change_support_weight_bound (o : GradingDecompositionStatement) {𝔥 : Set (SquareMatrix n ℂ)} {U : RationalSubspace n} {V : Submodule ℂ (Vec2 n ℂ)} (i : ∀ x ∈ 𝔥, ∃ a ∈ V, x = ad L ℂ a)
    (H : ∀ T P, respectsWeights L T P → (∀ x ∈ 𝔥, Filtration2 P x) → VanishesBelowZero P U) (h : Vec2 n ℂ) (hEigenTop : ⨆ t : ℝ, End.eigenspace (adEnd L h) t = ⊤)
    (v : V ≤ nonnegEigenspan (adEnd L h)) : ∀ a ∈ degreeBlock U, a ∈ nonnegEigenspan (adEnd L h) ∧ (a ∈ nonnegEigenspan (adEnd L (-h)) → adEnd L h a = 0) := by
  obtain ⟨T, P, t, g, m, t0, e⟩ := o n L (ad L ℂ h) (fun x => (ad_bracket_eq_commutator h x).symm) hEigenTop
  have hProjSum : ∀ a, ∑ k ∈ T, P k *ᵥ a = a := fun a => by rw [← sum_mulVec, g.sum, one_mulVec]
  have ev : ∀ k a, ad L ℂ h *ᵥ P k *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by rw [mulVec_mulVec, e, smul_mulVec]
  have hProjAd : ∀ k a, P k *ᵥ ad L ℂ h *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by
    rw [← hProjSum a, mulVec_sum, mulVec_sum, mulVec_sum, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [ev, mulVec_smul]
    by_cases q : k = l
    · rw [q]
    · rw [mulVec_mulVec, g.kernel_iff_of_simple_factors k l q, zero_mulVec, smul_zero, smul_zero]
  have kl : ∀ k (s : ℝ) a, ad L ℂ h *ᵥ a = (s : ℂ) • a → (k ∈ T → t k ≠ s) → P k *ᵥ a = 0 := fun k s a q z => by
    by_cases c : k ∈ T
    · have := hProjAd k a
      rw [q, mulVec_smul, ← sub_eq_zero, ← sub_smul] at this
      exact (smul_eq_zero.1 this).resolve_left fun w => z c (Complex.ofReal_injective (sub_eq_zero.1 w)).symm
    · rw [g.off k c, zero_mulVec]
  have hNegKer : ∀ k < 0, nonnegEigenspan (adEnd L h) ≤ LinearMap.ker (P k).mulVecLin := fun k hNeg6 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k s a q fun c => ((m (Or.inr c) (Or.inl rfl) hNeg6).trans_le (t0.trans_le s0)).ne
  have hPosKer : ∀ k > 0, nonnegEigenspan (adEnd L (-h)) ≤ LinearMap.ker (P k).mulVecLin := fun k hNeg6 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k (-s) a (by rw [Complex.ofReal_neg, neg_smul, ← q, monoElt, ad_neg, neg_mulVec, neg_neg])
      fun c => (((neg_nonpos.2 s0).trans t0.ge).trans_lt (m (Or.inl rfl) (Or.inr c) hNeg6)).ne'
  have hResult := H T P g fun x hx k l kl => by
    obtain ⟨a, b, rfl⟩ := i x hx
    rw [← hProjSum a, ad_sum, mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    by_cases q : l = j + k
    · rw [show P j *ᵥ a = 0 from hNegKer j (by omega) (v b), ad_zero, mul_zero, zero_mul]
    · exact g.monoElt j k l a q
  intro a ha
  have z : ∀ k < 0, P k *ᵥ a = 0 := fun k hNeg6 => span_le_of_real_mem (W := LinearMap.ker (P k).mulVecLin) (fun x b =>
    (congrArg (P k *ᵥ ·) (funext fun i => Complex.ofReal_ratCast (x i))).trans (hResult x b k hNeg6)) ha
  refine ⟨hProjSum a ▸ Submodule.sum_mem _ fun k c => ?_, fun w => ?_⟩
  · rcases lt_or_ge k 0 with q | q
    · rw [z k q]; exact zero_mem _
    · exact Submodule.subset_span ⟨t k, t0.ge.trans (m.monotoneOn (Or.inl rfl) (Or.inr c) q), ev k a⟩
  · rw [monoElt, ← hProjSum a, mulVec_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_trichotomy k 0 with q | rfl | q
    · rw [z k q, mulVec_zero]
    · rw [ev, t0, Complex.ofReal_zero, zero_smul]
    · rw [show P k *ᵥ a = 0 from hPosKer k q w, mulVec_zero]

theorem grading_implies_complements : gradingImpliesComplements := fun o D y hy 𝔥 h1 h2 => by
  have h := mem_periods_of_mem_domain hy
  have i : ∀ x ∈ 𝔥, ∃ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, x = ad D.L ℂ a := fun x m => by
    obtain ⟨a, rfl⟩ := exists_ad_of_derivation h fun a => ((h1 x m).1 a).symm
    exact ⟨a, Submodule.subset_span m, rfl⟩
  have sp : ∀ (W : Submodule ℂ (Vec2 D.n ℂ)) w, (∀ x ∈ 𝔥, x *ᵥ w ∈ W) → ∀ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, adEnd D.L a w ∈ W :=
    fun W w k => Submodule.span_le (p := W.comap ((adEnd D.L).flip w)) |>.2 fun a m => k _ m
  obtain ⟨Q, q, e⟩ : ∃ Q : SquareMatrix D.n ℂ, Q.PosDef ∧ Q = -(killingMatrix2 D.L ℂ * twistMatrix D.L (permutationTags y)) := ⟨_, pos_coeff h.2, by
    rw [twistMatrix, killing_complexify, ad_complexify]
    ext a b
    simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite]⟩
  have ay : ∀ a ∈ degreeBlock (D.partner y), ad D.L ℂ (permutationTags y) *ᵥ a ∈ degreeBlock (D.partner y) :=
    span_le_of_real_mem (W := (degreeBlock (D.partner y)).comap (adEnd D.L (permutationTags y))) fun x b => by
      rw [Submodule.mem_comap, monoElt, ad_complexify, ← complexify_mulVec2]
      exact mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 ((compatible_of_admissible (admissible_minimal_subspace hy)).2.2 x b) (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)
  obtain ⟨σ, hσ⟩ : ∃ σ : Vec2 D.n ℂ →ₛₗ[starRingEnd ℂ] Vec2 D.n ℂ, ∀ a, σ a = -(twistMatrix D.L (permutationTags y) *ᵥ star a) :=
    ⟨⟨⟨fun a => -(twistMatrix D.L (permutationTags y) *ᵥ star a), fun a b => by rw [star_add, mulVec_add, neg_add]⟩, fun c a => by
      simp only [star_smul, mulVec_smul, smul_neg, starRingEnd_apply]⟩, fun _ => rfl⟩
  obtain ⟨A, B⟩ := invariant_of_adjoint (σ := σ)
    { inner := fun u v => star u ⬝ᵥ Q *ᵥ v
      conj_inner_symm := fun u v => by
        rw [star_dotProduct v, starRingEnd_apply, star_star, star_mulVec, q.1.eq, ← dotProduct_mulVec]
      re_inner_nonneg := fun u => q.posSemidef.re_dotProduct_nonneg u
      add_left := fun u v w => by rw [star_add, add_dotProduct]
      smul_left := fun u v c => by rw [star_smul, smul_dotProduct]; rfl
      definite := fun u z => by_contra fun k => (q.dotProduct_mulVec_pos k).ne' z }
    ⟨ad_mul_vec_antisymm, fun a b => LinearMap.ext fun v => by
      simp only [monoElt, ad_bracket_eq_commutator, LinearMap.sub_apply, End.mul_apply, sub_mulVec, mulVec_mulVec], toLin'.injective.comp (ad_injective h), fun d k => by
        obtain ⟨δ, rfl⟩ := toLin'.surjective d
        obtain ⟨a, rfl⟩ := exists_ad_of_derivation (δ := δ) h fun x => toLin'.injective (by rw [map_sub, toLin'_mul, toLin'_mul]; exact k x)
        exact ⟨a, rfl⟩, fun a m c k => sp ⊥ c (fun x b => (h1 x b).2 c (lieCenter.1 k)) a m, change_support_weight_bound o i h2⟩
    (fun a u v => by
      show star (ad D.L ℂ (σ a) *ᵥ u) ⬝ᵥ Q *ᵥ v = star u ⬝ᵥ Q *ᵥ ad D.L ℂ a *ᵥ v
      rw [intStep, hσ, star_neg, star_involution_mulVec, star_star, e, ad_neg, neg_mulVec, neg_mulVec, neg_mulVec, neg_dotProduct_neg, ← mulVec_mulVec,
        ← mulVec_mulVec, killing_ad_mulVec_left, (isAut_involution (ad_complex_cube h)).monoElt, dotProduct_neg])
    (span_le_of_real_mem (W := (degreeBlock (D.partner y)).comap σ) fun x b => by
      have m : permutationTags (countable_algebraicClosure_rat x) ∈ degreeBlock (D.partner y) := Submodule.subset_span ⟨x, b, rfl⟩
      rw [Submodule.mem_comap, hσ, star_ofReal_vec2, exceptionRateNNReal]
      exact neg_mem (add_mem m (Submodule.smul_mem _ _ (ay _ (ay _ m)))))
  refine ⟨fun a k => lieCenter.1 (A a (sp ⊥ a k)), fun W k => (B W fun a m w b => sp W w (fun x c => k x c w b) a m).imp fun W' c =>
    ⟨c.1, fun x m w b => ?_⟩⟩
  obtain ⟨a, d, rfl⟩ := i x m
  exact c.2 a d w b

end PureShimura2.baseMultiplicity.CoordinatePair
