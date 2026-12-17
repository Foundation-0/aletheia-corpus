/- Reading edition
Defines statements realizing elliptic curves and products as abelian varieties and a
predicate for good reduction away from t(16t−1). Builds a dimension-one witness from an
explicit Weierstrass curve and combines results for all dimensions.
-/

import P.AbelianHeights.E.ExplicitFamilyHeightIngredients

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semiabelian2
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain WeierstrassCurve
open IntermediateField MonObj

def EllipticCurveAsAbelianVariety : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (W : WeierstrassCurve K)
  [W.IsElliptic], ∃ (A : AbelianVariety2 K) (c : ∀ {F : Type} [Field F], (Spec (.of F) ⟶ A.toOver.left) → (Fin 3 → F) → Prop)
    (θ : A.geometricPoints2 ≃+ (W.baseChange (AlgebraicClosure ℚ)).toProjective.Point), A.dim = 1 ∧
    (∀ P, ∃ y, c P.toMul.left y ∧ (θ P).point = ⟦y⟧) ∧ ∀ (F : Type) [Field F] (P : Spec (.of F) ⟶ A.toOver.left),
      (∃ x, c P x) ∧ ∀ x, c P x → (∃ j, IsUnit (x j)) ∧ (∀ y, c P y ↔ ∃ a : Fˣ, y = a • x) ∧
        (∀ σ : F →+* F, c (Spec.map (CommRingCat.ofHom σ) ≫ P) fun i => σ (x i)) ∧
        ∀ (E : Type) [Field E] (e : K →+* E) (i : E →+* F),
          P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (i.comp e)) → W.toProjective.polynomial.eval₂ (i.comp e) x = 0 ∧
            ∀ v : Fin 3 → E, (x = fun j => i (v j)) → ∃ Q, Spec.map (CommRingCat.ofHom i) ≫ Q = P

def ProductsOfAbelianVarieties : Prop := ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ),
  (∃ A : AbelianVariety2 K, A.dim = 0 ∧ IsIso A.toOver.hom) ∧ ∀ A B : AbelianVariety2 K, ∃ (C : AbelianVariety2 K)
    (p : C.toOver ⟶ A.toOver) (q : C.toOver ⟶ B.toOver), C.dim = A.dim + B.dim ∧ IsIso (lift p q) ∧
      IsMonHom p ∧ IsMonHom q

namespace Presentation4

theorem toAffine_map_point {k : Type} [Field k] [DecidableEq k] {W : WeierstrassCurve.Projective k} (σ : k →+* k) {Q : W.Point}
    {z : Fin 3 → k} {x y : k} {h : W.toAffine.Nonsingular x y}
    (hz : ((WeierstrassCurve.Projective.Point.toAffineAddEquiv W).symm (.some x y h)).point = ⟦z⟧) (hQ : Q.point = ⟦fun i => σ (z i)⟧) :
    ∃ h', WeierstrassCurve.Projective.Point.toAffineAddEquiv W Q = .some (σ x) (σ y) h' := by
  obtain ⟨u, rfl⟩ : ∃ u : kˣ, u • ![x, y, 1] = z := Quotient.eq.1 hz.symm
  obtain @⟨Q, n⟩ := Q
  obtain rfl : Q = ⟦![σ x, σ y, 1]⟧ := hQ.trans (Quotient.eq.2 ⟨Units.map σ u, funext fun i => by
    fin_cases i <;> simp [Units.smul_def]⟩)
  exact ⟨_, WeierstrassCurve.Projective.Point.toAffineLift_some n⟩

theorem generic_point_structure_map {K : Type} [Field K] (A : AbelianVariety2 K) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.functionField2)) := by
  change _ = Spec.map (_ ≫ _ ≫ A.toOver.left.presheaf.germ ⊤ _ trivial)
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc, Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc]
  simp

variable (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t : ℕ)

def isGoodFamilyMember (g : ℕ) (A : AbelianVariety2 K) : Prop := A.dim = g ∧ (∃ x y : Fin g → A.functionField2, IsGeneratingRelationPair K t x y) ∧
  ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.HasGoodReductionAt2 w

theorem exists_of_pos (hAbelian : EllipticCurveAsAbelianVariety) (good : TorsionIntegralSeparation) (gen : GenericPointSurjective) (ht : 0 < t) : ∃ A, isGoodFamilyMember K t 1 A := by
  classical
  let W : WeierstrassCurve ℤ := ⟨1, 4 * t, 0, t, 0⟩
  have hΔ : W.Δ = ((t * (16 * t - 1) : ℕ) : ℤ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    push_cast
    ring
  have : (W.baseChange K).IsElliptic := ⟨by
    rw [WeierstrassCurve.baseChange, map_Δ, hΔ, isUnit_iff_ne_zero, map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.mul_pos ht (by omega)).ne')⟩
  obtain ⟨B, c, θ, dim, hθ, hc⟩ := hAbelian K (W.baseChange K)
  refine ⟨B, dim, ?_, fun w hw σ hσ ⟨p, _, e, above, inertia_of_ringOfIntegers_congr⟩ n P hn hP => ?_⟩
  · obtain ⟨⟨z, hz⟩, hc⟩ := hc B.functionField2 (B.toOver.left.fromSpecStalk (genericPoint _))
    obtain ⟨unit, smul, -, eq⟩ := hc z hz
    have top (E : IntermediateField K B.functionField2) (v : Fin 3 → E)
        (h : ∃ a : B.functionField2ˣ, (fun i => (v i).1) = a • z) : E = ⊤ := by
      obtain ⟨Q, hQ⟩ := ((hc _ ((smul _).2 h)).2.2.2 E (algebraMap K E) (algebraMap E _) (generic_point_structure_map B)).2 v rfl
      exact eq_top_iff.2 fun x _ => (gen _ E _ _ hQ x).elim fun y e => e ▸ y.2
    replace eq := (eq K (RingHom.id K) (algebraMap K _) (generic_point_structure_map B)).1
    simp only [WeierstrassCurve.Projective.polynomial, W, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_X', map_sub, map_add, map_pow, map_one, map_zero, map_mul,
      map_natCast, map_ofNat] at eq
    by_cases h : z 2 = 0
    · have h₀ : z 0 = 0 := by simpa [h] using eq
      obtain ⟨u, hu⟩ : IsUnit (z 1) := unit.elim fun j => by fin_cases j <;> simp [h, h₀]
      refine ⟨0, 0, fun _ => by simp [isOnFamilyCurve], top _ ![0, 1, 0] ⟨u⁻¹, funext fun i => ?_⟩⟩
      fin_cases i <;> simp [h, h₀, ← hu, Units.smul_def]
    · refine ⟨fun _ => z 0 / z 2, fun _ => z 1 / z 2, fun _ => ?_, top _ ![⟨z 0 / z 2, subset_adjoin _ _ (by simp)⟩,
        ⟨z 1 / z 2, subset_adjoin _ _ (by simp)⟩, 1] ⟨(Units.mk0 _ h)⁻¹, funext fun i => ?_⟩⟩
      · unfold isOnFamilyCurve
        field_simp
        linear_combination eq
      · fin_cases i <;> simp [h, Units.smul_def, div_eq_inv_mul]
  · let v := (NormedField.valuation (K := PadicAlgCl p)).comap e
    have one (m : ℕ) (h : (m : 𝓞 K) ∉ w.asIdeal) : v m = 1 := le_antisymm
      (show ‖e m‖ ≤ 1 from map_natCast e m ▸ IsUltrametricDist.norm_natCast_le_one _ m)
      (show 1 ≤ ‖e m‖ by simpa using (above m).not.1 h)
    have sep := good _ v W n
    rw [show @WeierstrassCurve.baseChange _ _ W _ _ (Ring.toIntAlgebra _) = (W.baseChange K).baseChange _ from
      (congrArg W.map (RingHom.ext_int _ _)).trans (W.map_map _ _).symm] at sep
    let ϑ := θ.trans (WeierstrassCurve.Projective.Point.toAffineAddEquiv _)
    obtain ⟨R, rfl⟩ := ϑ.symm.surjective P
    have hR : n • R = 0 := ϑ.symm.injective (by rw [map_nsmul, map_zero]; exact hP)
    obtain _ | ⟨x, y, h⟩ := R
    · exact (congrArg _ ϑ.symm.map_zero).trans ((map_zero _).trans ϑ.symm.map_zero.symm)
    obtain ⟨z, hz, hzSpec⟩ := hθ (ϑ.symm (.some x y h))
    obtain ⟨z', hz', hzConjSpec⟩ := hθ (B.galoisActionOnPoints σ hσ (ϑ.symm (.some x y h)))
    obtain ⟨u, hu⟩ := (((hc _ _).2 _ (((hc _ _).2 z hz).2.2.1 σ)).2.1 z').1 hz'
    obtain ⟨h', e'⟩ := toAffine_map_point (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
      ((congrArg _ (θ.apply_symm_apply _).symm).trans hzSpec) (hzConjSpec.trans (Quotient.eq.2 ⟨u, hu.symm⟩))
    obtain ⟨⟨hx, hy⟩, k⟩ := sep x y _ _ h h' (by rw [hΔ, Int.cast_pow, map_pow, Int.cast_natCast, one _ hw, one_pow])
      (one n hn) hR
    obtain ⟨ex, hex⟩ := k (by
      rw [← e']
      exact (map_nsmul ϑ n _).symm.trans ((congrArg ϑ ((map_nsmul (B.galoisActionOnPoints σ hσ) n _).symm.trans
        ((congrArg _ hP).trans (map_zero _)))).trans (map_zero ϑ))) (inertia_of_ringOfIntegers_congr x hx) (inertia_of_ringOfIntegers_congr y hy)
    refine ϑ.injective (e'.trans (.trans ?_ (ϑ.apply_symm_apply _).symm))
    simp only [ex, hex]

end Presentation4

open Presentation4 in
theorem exists_family_member_of_parts (hAbelian : EllipticCurveAsAbelianVariety) (prods : ProductsOfAbelianVarieties) (good : TorsionIntegralSeparation) (gen : GenericPointSurjective)
    (hProdFuncFieldGen : ProductFunctionFieldGeneration) : ExistsGoodFamilyVariety := by
  intro K _ t g ht
  obtain ⟨E, dimE, ⟨a, b, hPair, top⟩, hE⟩ := exists_of_pos K t hAbelian good gen ht
  suffices ∃ A, isGoodFamilyMember K t g A by
    obtain ⟨A, rfl, ⟨x, y, h⟩, k⟩ := this
    exact ⟨A, x, y, rfl, h, k⟩
  induction g with
  | zero =>
    obtain ⟨A, d, iso⟩ := (prods K).1
    refine ⟨A, d, ⟨0, 0, nofun, eq_top_iff.2 fun x _ => ?_⟩, fun _ _ _ _ _ _ _ _ _ => Over.OverMorphism.ext
      ((cancel_mono A.toOver.hom).1 ((Over.w _).trans (Over.w _).symm))⟩
    obtain ⟨c, rfl⟩ := gen _ K (algebraMap K A.functionField2) (inv A.toOver.hom) (by simp [← generic_point_structure_map]) x
    exact IntermediateField.algebraMap_mem _ c
  | succ g ih =>
    obtain ⟨A, dA, ⟨x, y, hxy, top'⟩, hA⟩ := ih
    obtain ⟨C, p, q, d, iso, _, _⟩ := (prods K).2 E A
    obtain ⟨i, j, hij⟩ := hProdFuncFieldGen K E A C p q iso
    refine ⟨C, by omega, ⟨Fin.cons (i (a 0)) (j ∘ x), Fin.cons (i (b 0)) (j ∘ y),
      Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩, eq_top_iff.2 (hij.ge.trans (adjoin_le_iff.2 ?_))⟩,
      fun w hw σ hσ s n P hn hP => ?_⟩
    · simpa [isOnFamilyCurve, map_ofNat] using congrArg i (hPair 0)
    · simpa [isOnFamilyCurve, map_ofNat] using congrArg j (hxy l)
    · have key {F : Type} [Field F] [Algebra K F] (f : F →ₐ[K] C.functionField2) {s : Set F} (h : adjoin K s = ⊤) {s'}
          (le : f '' s ⊆ s') (z : F) : f z ∈ adjoin K s' :=
        adjoin.mono _ _ _ le ((adjoin_map K s f).le ⟨z, h.ge trivial, rfl⟩)
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · refine key i top ?_ z
        rintro _ ⟨_, ⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩ <;> obtain rfl := Subsingleton.elim l 0
        exacts [.inl ⟨0, rfl⟩, .inr ⟨0, rfl⟩]
      · refine key j top' ?_ z
        rintro _ ⟨_, ⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩
        exacts [.inl ⟨l.succ, rfl⟩, .inr ⟨l.succ, rfl⟩]
    · have z {X : AbelianVariety2 K} (f : C.toOver ⟶ X.toOver) [IsMonHom f] : (P.toMul ≫ f) ^ n = 1 := by
        rw [← pow_comp, show P.toMul ^ n = 1 from hP, one_comp]
      refine (cancel_mono (CartesianMonoidalCategory.lift p q)).1 (.trans (comp_lift _ _ _) (.trans ?_ (comp_lift _ _ _).symm))
      exact congrArg₂ CartesianMonoidalCategory.lift ((Category.assoc _ _ _).trans (hE w hw σ hσ s n (.ofMul _) hn (z p)))
        ((Category.assoc _ _ _).trans (hA w hw σ hσ s n (.ofMul _) hn (z q)))

end ArithmeticCore.AbelianHeights2.Semiabelian2
