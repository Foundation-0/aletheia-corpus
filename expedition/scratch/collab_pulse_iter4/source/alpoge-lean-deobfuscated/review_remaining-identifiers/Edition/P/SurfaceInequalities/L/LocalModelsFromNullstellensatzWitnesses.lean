/- Reading edition
Transfer étale hypersurface charts and smooth or nodal fibre charts along residue
maps. For a proper flat curve model with the specified generic fibre and base-change
data, smooth or nodal geometric fibres give an affine chart around every point.
-/

import P.SurfaceInequalities.L.LocalNodalOrSmoothApproximation
import P.SurfaceInequalities.E.EtaleLocalNodeAndReducedness
import P.SurfaceInequalities.C.ChartDifferentialsOnIntegralModels

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.fibre_identities_of_node_criteria
open CategoryTheory AlgebraicGeometry SmoothCurveData Limits MvPolynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false

section
variable {A k B : Type} [CommRing A] [Field k] [CommRing B] [Algebra A k] [Algebra A B]

theorem HasEtaleHypersurfaceChart.controlled_approx_of_same_point {q : Ideal (k ⊗[A] B)} {n : ℕ} {φ : MvPolynomial (Fin n) k} {G : Fin 2 → MvPolynomial (Fin n) k}
    (h : HasEtaleHypersurfaceChart q φ G) (hG : ∀ j, ∃ l, pderiv j φ = G l)
    (H : ∀ (B' K : Type) [CommRing B'] [Field K] [Algebra A B'] [Algebra k B'] [Algebra B B'] [IsScalarTower A k B']
      [IsScalarTower A B B'] [Algebra B' K] (v : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] B'), SingularEtaleHypersurfaceChart A B K v →
      (∀ j, algebraMap B' K (v (Ideal.Quotient.mk _ (G j))) = 0) → LocalCondition2 A ((algebraMap B' K).comp (algebraMap B B'))) :
    ∃ (K : Type) (_ : Field K) (ρ : B →+* K), (∀ b, (1 : k) ⊗ₜ[A] b ∈ q → ρ b = 0) ∧ LocalCondition2 A ρ := by
  obtain ⟨B', _, u, v, q', hu, hV, e, _, rfl, h0⟩ := h
  let : Algebra k B' := (u.comp (algebraMap k _)).toAlgebra
  let : Algebra A B' := (u.comp (algebraMap A _)).toAlgebra
  let : Algebra B B' := (u.comp (Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B).toRingHom).toAlgebra
  have : IsScalarTower A k B' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B B' := .of_algebraMap_eq fun a =>
    congrArg u ((Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B).commutes a).symm
  let v' : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] B' :=
    { v with commutes' := fun c => (RingHom.congr_fun e c).symm }
  have h1 : ∀ j, algebraMap B' q'.ResidueField (v' (Ideal.Quotient.mk _ (G j))) = 0 := fun j =>
    Ideal.algebraMap_residueField_eq_zero.mpr (h0 j)
  have h2 : (tensorProductMap2 A k B B').toRingHom = u := RingHom.ext fun z => by
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c x =>
      change u (c ⊗ₜ 1) * u (1 ⊗ₜ x) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h3 : ∀ {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}, f.Etale → f.FormallyEtale ∧ f.FiniteType :=
    fun {R S} _ _ f hf => by
      algebraize [f]
      exact ⟨RingHom.formallyEtale_algebraMap.mpr inferInstance, RingHom.finiteType_algebraMap.mpr inferInstance⟩
  have h4 : (u.comp (algebraMap k _)).FiniteType :=
    e ▸ (h3 hV).2.comp (RingHom.finiteType_algebraMap.mpr inferInstance)
  refine ⟨q'.ResidueField, inferInstance, _, fun b hb => (Ideal.algebraMap_residueField_eq_zero (I := q')).mpr hb,
    H B' q'.ResidueField v' ⟨h2 ▸ (h3 hu).1, (h3 hV).1, h4, fun j => ?_⟩ h1⟩
  obtain ⟨l, hl⟩ := hG j
  rw [hl]
  exact h1 l

theorem HasSmoothOrNodalFibreChart.controlled_approx_of_same_point (hW : JacobianDerivationExistenceAndSpan) [IsNoetherianRing A] [Module.Flat A B] [Algebra.FiniteType A B]
    {q : Ideal (k ⊗[A] B)} (h : HasSmoothOrNodalFibreChart k q) :
    ∃ (K : Type) (_ : Field K) (ρ : B →+* K), (∀ b, (1 : k) ⊗ₜ[A] b ∈ q → ρ b = 0) ∧ LocalCondition2 A ρ := by
  rcases h with ⟨n, h⟩ | h
  · exact h.controlled_approx_of_same_point (fun _ => ⟨0, map_zero _⟩) fun _ _ _ _ _ _ _ _ _ _ _ h _ => h.smooth_chart_consequence
  · exact h.controlled_approx_of_same_point (Fin.forall_fin_two.mpr ⟨⟨1, by simp [pderiv_X]⟩, ⟨0, by simp [pderiv_X]⟩⟩)
      fun _ _ _ _ _ _ _ _ _ _ _ h h' => h.controlled_approx_of_node_at_origin hW h'

theorem transfer (hW : JacobianDerivationExistenceAndSpan) {A' B' : Type} [CommRing A'] [CommRing B'] [Algebra A' B'] (α : A →+* A')
    (β : B →+* B') (hα : Function.Bijective α) (hβ : Function.Bijective β)
    (h : ∀ a, algebraMap A' B' (α a) = β (algebraMap A B a)) (δ : Derivation A B B) (h1 : IsDualising2 δ)
    (h2 : IsNodal2 δ) : ∃ δ' : Derivation A' B' B', IsDualising2 δ' ∧ IsNodal2 δ' := by
  algebraize [α, β, (algebraMap A' B').comp α]
  have : IsScalarTower A B B' := .of_algebraMap_eq h
  have : IsLocalization.Away (1 : A) A' := IsLocalization.away_of_isUnit_of_bijective A' isUnit_one hα
  have : IsLocalization.Away (1 : B) B' := IsLocalization.away_of_isUnit_of_bijective B' isUnit_one hβ
  have := h2.subsingleton_kaehlerDifferential
  exact exists_dualising_nodal_deriv_localization hW A' B' (1 : A) (1 : B) δ h1 fun _ => Subsingleton.elim _ _

theorem exists_alg_closed_point_of_prime (p : Ideal B) [p.IsPrime] :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (χ : B →+* k), ∀ b ∈ p, χ b = 0 :=
  ⟨AlgebraicClosure p.ResidueField, inferInstance, inferInstance,
    (algebraMap p.ResidueField _).comp (algebraMap B _), fun b hb => by
      rw [RingHom.comp_apply, Ideal.algebraMap_residueField_eq_zero.mpr hb, map_zero]⟩
end

variable {E A : Type} [Field E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E]
  {C : SmoothCurveData E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)} {i : C.X ⟶ 𝒳}

theorem Good.chart2 (hBaseChange23 : GaloisBasis) (hp : IsPullback i C.hom f (spec (algebraMap A E))) {B : Type} [CommRing B]
    [Algebra A B] [Nontrivial B] [Module.Flat A B] (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a]
    (ha : a ≫ f = spec (algebraMap A B)) (h : Good A B) : ∃ δ : Derivation A B B, IsDualising2 δ ∧ IsNodal2 δ := by
  rcases h with h | ⟨n, h⟩
  · exact h
  obtain ⟨j, _, hj, -⟩ := exists_open_immersion_spec_base_change hp a ha
  have : Nontrivial (E ⊗[A] B) :=
    (Algebra.TensorProduct.includeRight_injective (B := B) (IsFractionRing.injective A E)).nontrivial
  have := C.smooth
  have h1 : SmoothOfRelativeDimension (0 + 1) (j ≫ C.hom) := inferInstance
  obtain rfl : n = 1 := dim2 (k := E) (R := E ⊗[A] B) (hj ▸ h1)
  obtain ⟨δ, h2, h3⟩ := hBaseChange23.derivationExists A B h
  refine ⟨δ, h2, ?_⟩
  have : Subsingleton (B ⧸ Ideal.span (Set.range δ)) := Ideal.Quotient.subsingleton_iff.mpr h3
  exact ⟨Module.subsingleton (B ⧸ Ideal.span (Set.range δ)) _⟩

theorem toImportedCharts (hBaseChange23 : GaloisBasis) (hp : IsPullback i C.hom f (spec (algebraMap A E))) [IsProper f] [Flat f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(pullback f o)),
      ((pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode2 (pullback.snd f o) y 0) (y : 𝒳) :
    ∃ U δ, y ∈ U ∧ IsAffineChart f U δ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ := 𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  replace hU : IsAffineOpen U := hU
  let : Algebra A Γ(𝒳, U) := (ChartDifferentials.baseToSections2 f U).toAlgebra
  have ha : hU.fromSpec ≫ f = spec (algebraMap A Γ(𝒳, U)) := (ChartDifferentials.spec_constMap_eq f U hU).symm
  have : Algebra.FiniteType A Γ(𝒳, U) := ChartDifferentials.constMap_finiteType f U hU
  have : Module.Flat A Γ(𝒳, U) := by
    have h1 : Flat (hU.fromSpec ≫ f) := inferInstance
    rw [ha, HasRingHomProperty.Spec_iff (P := @Flat)] at h1
    exact RingHom.flat_algebraMap_iff.mp h1
  obtain ⟨k, _, _, χ, hχ⟩ := exists_alg_closed_point_of_prime (hU.primeIdealOf ⟨y, hy⟩).asIdeal
  algebraize [χ, χ.comp (algebraMap A Γ(𝒳, U))]
  obtain ⟨j, _, hj, -⟩ := exists_open_immersion_spec_base_change (B := Γ(𝒳, U)) (IsPullback.of_hasPullback f (spec (algebraMap A k))) hU.fromSpec ha
  obtain ⟨K, _, ρ, hρ, g, hg, D, _, _, _, _, _, hD⟩ := (has_fibre_chart_of_smooth_or_node _ j hj
    (⟨RingHom.ker (tensorProductMap2 A k Γ(𝒳, U) k), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) (h k _ _)).controlled_approx_of_same_point hBaseChange23.nodeInput
  have hg' : g ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := fun h0 => hg (hρ g (by
    change tensorProductMap2 A k Γ(𝒳, U) k (1 ⊗ₜ g) = 0
    rw [tensor_product_map_tmul]
    exact mul_eq_zero_of_right _ (hχ g h0)))
  have hyg : y ∈ 𝒳.basicOpen g := by
    have : hU.primeIdealOf ⟨y, hy⟩ ∈ hU.fromSpec ⁻¹ᵁ 𝒳.basicOpen g := by
      rw [hU.fromSpec_preimage_basicOpen]
      exact hg'
    change hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ 𝒳.basicOpen g at this
    rwa [hU.fromSpec_primeIdealOf] at this
  have : Nontrivial D := (IsLocalization.Away.lift (S := D) g (g := ρ) (IsUnit.mk0 _ hg)).domain_nontrivial
  have : Module.Flat Γ(𝒳, U) D := IsLocalization.flat D (.powers g)
  have : Module.Flat A D := .trans A Γ(𝒳, U) D
  have : IsOpenImmersion (spec (algebraMap Γ(𝒳, U) D)) := IsOpenImmersion.of_isLocalization g
  obtain ⟨δ, d1, d2⟩ := hD.chart2 hBaseChange23 hp (spec (algebraMap Γ(𝒳, U) D) ≫ hU.fromSpec) (by
    rw [Category.assoc, ha, ← Spec.map_comp, IsScalarTower.algebraMap_eq A Γ(𝒳, U) D]
    rfl)
  have := hU.isLocalization_basicOpen g
  let β := IsLocalization.algEquiv (.powers g) D Γ(𝒳, 𝒳.basicOpen g)
  let := (f.appLE ⊤ (𝒳.basicOpen g) le_top).hom.toAlgebra
  obtain ⟨δ', d3, hTransfer⟩ := transfer hBaseChange23.nodeInput (Scheme.ΓSpecIso (.of A)).inv.hom β.toRingEquiv.toRingHom
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.bijective β.bijective (fun a => by
      rw [IsScalarTower.algebraMap_apply A Γ(𝒳, U) D]
      refine Eq.trans ?_ (β.commutes _).symm
      exact (ConcreteCategory.congr_hom (f.appLE_map (U := ⊤) (V := U) le_top (homOfLE (𝒳.basicOpen_le g)).op) _).symm)
    δ d1 d2
  exact ⟨𝒳.basicOpen g, δ', hyg, ⊤, le_top, hU.basicOpen g, isAffineOpen_top _, δ', fun _ => rfl, d3, hTransfer⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.fibre_identities_of_node_criteria
