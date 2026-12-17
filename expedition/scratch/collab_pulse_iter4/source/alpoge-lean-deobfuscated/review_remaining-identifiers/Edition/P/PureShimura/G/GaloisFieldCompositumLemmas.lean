/- Reading edition
Proves that elements fixed by all automorphisms agreeing on a number field lie in it, and
that compositums with special point fields preserve the special property and real
elements.
-/

import P.PureShimura.A.ArithmeticGroupCellStatements
import P.PureShimura.C.ComplexEmbeddingsAndHeightBounds
import P.Siegel.C.ComplexAutomorphismToolkit

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CayleyChart
open E (ComplexSubfield)
open scoped IntermediateField
variable {F L : ComplexSubfield} {σ τ : ℂ ≃+* ℂ} {z θ : ℂ}

theorem hPartitionFixed [FiniteDimensional ℚ F] (h : ∀ σ : ℂ ≃+* ℂ, IsRelated2 F σ (.refl ℂ) → σ z = z) : z ∈ F := by
  have : NumberField F := ⟨⟩
  have c : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have a : IsAlgebraic F z := (Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence F.toSubfield c).2.1 z
    ((Set.countable_singleton z).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := NumberField.of_module_finite F F⟮z⟯
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 (by
    rw [← AlgHom.card F F⟮z⟯ ℂ]
    refine Fintype.card_eq_one_iff.2 ⟨F⟮z⟯.val, fun φ => IntermediateField.adjoin_algHom_ext F ?_⟩
    rintro _ rfl
    obtain ⟨s, hs⟩ := GeometricPointStabilizers.HasBoundedProjectiveCoords.exists_complex_auto_extending F⟮_⟯.val.toRingHom φ.toRingHom
    exact (hs _).symm.trans (h s fun x m => (hs (algebraMap F _ ⟨x, m⟩)).trans (φ.commutes _))) : z ∈ (⊥ : IntermediateField F ℂ))
  exact y.2
theorem charactersAgreeOn_sup (a : IsRelated2 L σ τ) (b : IsRelated2 F σ τ) : IsRelated2 (L ⊔ F) σ τ :=
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun x =>
    (map_ratCast σ x).trans (map_ratCast τ x).symm) a b
theorem sup_stable_of_stable (a : ∀ z ∈ L, σ z ∈ L) (b : ∀ z ∈ F, σ z ∈ F) : ∀ z ∈ L ⊔ F, σ z ∈ L ⊔ F :=
  sup_le (c := (L ⊔ F).comap σ.toRingHom.toRatAlgHom) (fun z m => (le_sup_left : L ≤ _) (a z m))
    fun z m => (le_sup_right : F ≤ _) (b z m)
theorem agreesOn_of_imaginary_fixed (c : Lie.IsSpecialPoint L) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : θ ∈ L) (hThetaNe4 : θ ≠ 0) (st : star θ = -θ)
    (hAgree10 : IsRelated2 F σ (.refl ℂ)) (k : σ θ = θ) : IsRelated2 L σ (.refl ℂ) := fun z hz => by
  have hStarMem : star z ∈ L := (c.2.2 starRingAut z hz).1
  have h1 : σ (z + star z) = z + star z := hAgree10 _ (r _ (add_mem hz hStarMem) (by rw [star_add, star_star, add_comm]))
  have h2 : σ ((z - star z) * θ) = (z - star z) * θ := hAgree10 _ (r _ (mul_mem (sub_mem hz hStarMem) m) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' hThetaNe4, map_sub] at h2
  rw [map_add] at h1
  show σ z = z
  linear_combination (h1 + h2) / 2
theorem real_mem_of_mem_sup (c : Lie.IsSpecialPoint L) (t : IsTotallyRealGaloisNumberField F) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : z ∈ L ⊔ F) (e : star z = z) : z ∈ F := by
  have := t.1
  obtain ⟨a, ha, a0⟩ := c.2.1
  have m' := sub_mem ha (c.2.2 starRingAut a ha).1
  change a - star a ∈ L at m'
  have st : star (a - star a) = -(a - star a) := by rw [star_sub, star_star, neg_sub]
  have hThetaNe4 : a - star a ≠ 0 := fun h => a0 (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  refine hPartitionFixed fun σ hAgree10 => ?_
  have k : σ (_ * _) = _ * _ := hAgree10 _ (r _ (mul_mem m' m') (by rw [star_mul', st, neg_mul_neg]))
  rw [map_mul] at k
  rcases mul_self_eq_mul_self_iff.1 k with k | k
  · exact charactersAgreeOn_sup (agreesOn_of_imaginary_fixed c r m' hThetaNe4 st hAgree10 k) hAgree10 z m
  have hConjCompat : IsRelated2 F (σ.trans starRingAut) (.refl ℂ) := fun x hx => (congrArg star (hAgree10 x hx)).trans (t.2 x hx σ).2
  have : star (σ z) = z := charactersAgreeOn_sup (agreesOn_of_imaginary_fixed c r m' hThetaNe4 st hConjCompat ((congrArg star k).trans (by rw [star_neg, st, neg_neg]))) hConjCompat z m
  exact (star_star _).symm.trans ((congrArg star this).trans e)
theorem specialPoint_sup (c : Lie.IsSpecialPoint L) (t : IsTotallyRealGaloisNumberField F) : Lie.IsSpecialPoint (L ⊔ F) :=
  have := c.1
  have := t.1
  ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m =>
    ⟨sup_stable_of_stable (fun z m => (c.2.2 σ z m).1) (fun z m => (t.2 z m σ).1) z m,
      charactersAgreeOn_sup (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2)
        (fun z m => (congrArg σ (t.2 z m σ).2).trans (t.2 _ (t.2 z m σ).1 σ).2.symm) z m⟩⟩

end PureShimura2.PadicLevelBounds.CayleyChart
