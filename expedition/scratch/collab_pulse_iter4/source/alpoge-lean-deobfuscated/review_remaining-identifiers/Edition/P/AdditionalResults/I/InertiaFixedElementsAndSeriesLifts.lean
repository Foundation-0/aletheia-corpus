/- Reading edition
Studies roots of monic polynomials with unit derivative under valuations, power series
lifts along lines, and separability bounds, combining them to show elements fixed by
inertia groups under specialisation.
-/

import P.AdditionalResults.G.GenericPointsAndValuationCenters

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.pairs
open MvPolynomial IntermediateField ArithmeticBackground
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def specializePolynomial4 (t : ι → Ω) (χ : Polynomial (MvPolynomial ι k)) : Polynomial Ω :=
  χ.map (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom
def IsMonicRootWithUnitDerivative (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (t : ι → Ω) (θ : Ω) : Prop :=
  ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧ (specializePolynomial4 t χ).eval θ = 0 ∧ O.valuation ((specializePolynomial4 t χ).derivative.eval θ) = 1
def directionalSeriesMap (t : ι → Ω) (u : ι → k) : MvPolynomial ι k →+* PowerSeries Ω :=
  (aeval fun i => PowerSeries.C (t i) + PowerSeries.C (algebraMap k Ω (u i)) * PowerSeries.X :
    MvPolynomial ι k →ₐ[k] PowerSeries Ω).toRingHom

variable {t : ι → Ω} {O : ValuationSubring Ω}

theorem aeval_mem_adjoin_range4 (t : ι → Ω) (P : MvPolynomial ι k) : aeval t P ∈ hFlatRep k t := by
  rw [hFlatRep, Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩

theorem isIntegral_of_mem_adjoin3 {b : Ω} (hb : b ∈ hFlatRep k t) : IsIntegral (hFlatRep k t) b :=
  isIntegral_algebraMap (R := hFlatRep k t) (x := ⟨b, hb⟩)

theorem exists_monic_lift_of_monic {p : Polynomial (hFlatRep k t)} (hp : p.Monic) : ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧
    specializePolynomial4 t χ = p.map (algebraMap (hFlatRep k t) Ω) := by
  let f : MvPolynomial ι k →+* hFlatRep k t :=
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (hFlatRep k t) (aeval_mem_adjoin_range4 t)
  have hf : Function.Surjective f := by
    rintro ⟨a, ha⟩
    rw [hFlatRep, Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact ⟨P, rfl⟩
  obtain ⟨χ, h2, -, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f hf p)) hp
  refine ⟨χ, h3, ?_⟩
  rw [← h2, Polynomial.map_map]; rfl

theorem isIntegral_of_root_of_monic_lift {χ : Polynomial (MvPolynomial ι k)} (hm : χ.Monic) {θ : Ω} (h : (specializePolynomial4 t χ).eval θ = 0) :
    IsIntegral (hFlatRep k t) θ := by
  let f : MvPolynomial ι k →+* hFlatRep k t :=
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (hFlatRep k t) (aeval_mem_adjoin_range4 t)
  refine ⟨χ.map f, hm.map f, ?_⟩
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_eval_map]; exact h

theorem isSeparable_of_le {E E' : IntermediateField k Ω} (h : E ≤ E') {a : Ω} (ha : IsSeparable E a) : IsSeparable E' a := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ha.tower_top E'

theorem isAlgebraic_of_le {E E' : IntermediateField k Ω} (h : E ≤ E') (ha : Algebra.IsAlgebraic E Ω) :
    Algebra.IsAlgebraic E' Ω := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := E) E'

theorem coord_mem_adjoin_field (t : ι → Ω) (i : ι) : t i ∈ coordinateField2 k t := subset_adjoin _ _ ⟨i, rfl⟩

theorem mem_of_fixed_by_automorphisms [IsAlgClosed Ω] (E : IntermediateField k Ω) (hE : Algebra.IsAlgebraic E Ω) {a : Ω}
    (hs : IsSeparable E a) (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, τ x = x) → τ a = a) : a ∈ E := by
  have hi := hs.isIntegral
  have h1 : ((minpoly E a).map (algebraMap E Ω)).roots ≤ {a} := by
    rw [Multiset.le_iff_subset (Polynomial.nodup_roots (Polynomial.Separable.map hs))]
    intro b hb
    have := (Polynomial.mem_roots'.1 hb).2
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
    obtain ⟨τ, h1, h2⟩ := exists_alg_equiv_fix_and_map_root E hE this
    rw [← h2, h τ h1]; simp
  have h2 := Multiset.card_le_card h1
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map, Multiset.card_singleton] at h2
  obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 (le_antisymm h2 (minpoly.natDegree_pos hi))
  rw [← hx]; exact x.2

theorem exists_monic_lift_minpoly (hn : IsIntegrallyClosed (hFlatRep k t)) {a : Ω} (ha : IsIntegral (hFlatRep k t) a) :
    ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧ specializePolynomial4 t χ = (minpoly (coordinateField2 k t) a).map (algebraMap (coordinateField2 k t) Ω) := by
  open scoped algebraAdjoinAdjoin in
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (R := hFlatRep k t) (coordinateField2 k t) ha
  obtain ⟨χ, h2, h3⟩ := exists_monic_lift_of_monic (minpoly.monic ha)
  refine ⟨χ, h2, ?_⟩
  rw [h3, h1, Polynomial.map_map]; rfl


theorem unit_deriv_root_of_separated_conjugates [IsAlgClosed Ω] (ht : Algebra.IsAlgebraic (coordinateField2 k t) Ω) (hn : IsIntegrallyClosed (hFlatRep k t)) {θ : Ω}
    (hθ : IsIntegral (hFlatRep k t) θ) (hs : IsSeparable (coordinateField2 k t) θ)
    (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ θ ≠ θ → O.valuation (τ θ - θ) = 1) : IsMonicRootWithUnitDerivative k O t θ := by
  classical
  obtain ⟨χ, h1, h2⟩ := exists_monic_lift_minpoly hn hθ
  have hm : ((minpoly (coordinateField2 k t) θ).map (algebraMap (coordinateField2 k t) Ω)).Monic := (minpoly.monic hs.isIntegral).map _
  have h0 : ((minpoly (coordinateField2 k t) θ).map (algebraMap (coordinateField2 k t) Ω)).eval θ = 0 := by
    rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
  refine ⟨χ, h1, h2 ▸ h0, ?_⟩
  rw [h2, (IsAlgClosed.splits _).eval_root_derivative hm ((Polynomial.mem_roots hm.ne_zero).2 h0), map_multiset_prod,
    Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hb1, hb2⟩ := (Polynomial.nodup_roots (Polynomial.Separable.map hs)).mem_erase_iff.1 hb
  have := (Polynomial.mem_roots'.1 hb2).2
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
  obtain ⟨τ, h3, rfl⟩ := exists_alg_equiv_fix_and_map_root _ ht this
  show O.valuation (θ - τ θ) = 1
  rw [Valuation.map_sub_swap]
  exact h τ (fun i => h3 _ (coord_mem_adjoin_field t i)) hb1


theorem isIntegrallyClosed_of_field_closure (R : Subalgebra k Ω) (L : IntermediateField k Ω) (h : ∀ x ∈ R, x ∈ L)
    (h' : ∀ x ∈ L, IsIntegral R x → x ∈ R) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  let φ : FractionRing R →ₐ[R] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId R Ω) Subtype.val_injective
  have h1 : φ x ∈ L := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    rw [map_div₀, φ.commutes, φ.commutes]
    exact div_mem (h _ a.2) (h _ b.2)
  refine ⟨⟨φ x, h' _ h1 (hx.map φ)⟩, φ.toRingHom.injective ?_⟩
  exact φ.commutes _

theorem exists_separable_generator_of_inertia_fixed [IsAlgClosed Ω] [Infinite k] (ht : Algebra.IsAlgebraic (coordinateField2 k t) Ω)
    (hn : IsIntegrallyClosed (hFlatRep k t)) (hO : Over k O) (hTMem16 : ∀ i, t i ∈ O) {a : Ω} (ha : IsIntegral (hFlatRep k t) a)
    (hs : IsSeparable (coordinateField2 k t) a) (h : ∀ τ ∈ inertiaSubgroup6 k O t, τ a = a) : ∃ θ, IsSeparable (coordinateField2 k t) θ ∧ IsMonicRootWithUnitDerivative k O t θ ∧
      IsMonicRootWithUnitDerivative k O t (θ + a) ∧ a ∈ coordinateField2 k t ⊔ k⟮θ⟯ := by
  classical
  let t' : Option ι → Ω := fun o => o.elim a t
  let R : Subalgebra k Ω := (coordinateField2 k t').toSubalgebra ⊓ (integralClosure (hFlatRep k t) Ω).restrictScalars k
  have hR : ∀ {x}, x ∈ R ↔ x ∈ coordinateField2 k t' ∧ IsIntegral (hFlatRep k t) x := Iff.rfl
  have hIntClosed : IsIntegrallyClosed R := isIntegrallyClosed_of_field_closure R (coordinateField2 k t') (fun x hx => hx.1) fun x hx hi => hR.2 ⟨hx, by
    refine is_integral_adjoin_trans (y := fun r : R => (r : Ω)) (fun r => r.2.2) ?_
    have : hFlatRep k (fun r : R => (r : Ω)) = R := (congrArg (Algebra.adjoin k) Subtype.range_coe).trans (Algebra.adjoin_eq R)
    rw [this]; exact hi⟩
  have haR : a ∈ R := hR.2 ⟨coord_mem_adjoin_field t' none, ha⟩
  have agree : ∀ τ τ' : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → (∀ i, τ' (t i) = t i) → τ a = τ' a → ∀ b ∈ R, τ b = τ' b := by
    intro τ τ' h1 h2 h3 b hb
    have := map_eq_self_of_mem_adjoin (t := t') (τ := τ.trans τ'.symm) (by
      rintro (_ | i)
      · exact τ'.symm_apply_eq.2 h3
      · exact τ'.symm_apply_eq.2 ((h1 i).trans (h2 i).symm)) hb.1
    exact τ'.symm_apply_eq.1 this
  let I := {a' : Ω | a' ≠ a ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) ∧ τ a = a'}
  have hI : I.Finite := by
    refine ((minpoly (coordinateField2 k t) a).rootSet_finite Ω).subset ?_
    rintro _ ⟨-, τ, h1, rfl⟩
    let τ' : Ω →ₐ[coordinateField2 k t] Ω := { (τ : Ω →+* Ω) with commutes' := fun x => map_eq_self_of_mem_adjoin h1 x.2 }
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hs.isIntegral, ?_⟩
    rw [show τ a = τ' a from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  haveI := hI.to_subtype
  let W : I → Submodule k R := fun a' =>
    { carrier := {b | ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ a = a' → O.valuation (τ b - b) < 1}
      zero_mem' := fun τ _ _ => by simp
      add_mem' := fun {b c} hb hc τ h1 h2 => by
        have : τ ((b + c : R) : Ω) - (b + c : R) = (τ b - b) + (τ c - c) := by push_cast; rw [map_add]; ring
        rw [this]; exact O.valuation.map_add_lt (hb τ h1 h2) (hc τ h1 h2)
      smul_mem' := fun c b hb τ h1 h2 => by
        have : τ ((c • b : R) : Ω) - (c • b : R) = (τ b - b) * algebraMap k Ω c := by
          rw [Subalgebra.coe_smul, map_smul, Algebra.smul_def, Algebra.smul_def]; ring
        rw [this, map_mul]
        exact mul_lt_one_of_lt_of_le (hb τ h1 h2) ((O.valuation_le_one_iff _).2 (hO c)) }
  have hW : ∀ a', W a' ≠ ⊤ := by
    rintro ⟨_, h0, τ, h1, rfl⟩ htop
    obtain ⟨τ', h2, h3⟩ := exists_inertia_agreeing_on_subalgebra ht hO hTMem16 R hIntClosed
      (fun i => hR.2 ⟨coord_mem_adjoin_field t' (some i), isIntegral_of_mem_adjoin3 (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) (fun b hb => hb.2) τ h1
      (fun b hb => (Submodule.eq_top_iff'.1 htop ⟨b, hb⟩) τ h1 rfl)
    exact h0 ((h3 a haR).symm.trans (h τ' h2))
  have good : ∀ b : R, (∀ a', b ∉ W a') → ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ a ≠ a →
      O.valuation (τ b - b) = 1 := by
    intro b hb τ h1 h2
    refine le_antisymm ((O.valuation_le_one_iff _).2 (sub_mem (mem_of_is_integral_adjoin_range hO hTMem16 (is_integral_of_aut_fixing_generators h1 b.2.2))
      (mem_of_is_integral_adjoin_range hO hTMem16 b.2.2))) (not_lt.1 fun hlt => hb ⟨τ a, h2, τ, h1, rfl⟩ fun τ' h3 h4 => ?_)
    rwa [agree τ' τ h3 h1 h4 b b.2]
  have hsep : ∀ b : R, IsSeparable (coordinateField2 k t) (b : Ω) := fun b => by
    have : coordinateField2 k t' ≤ (separableClosure (coordinateField2 k t) Ω).restrictScalars k := adjoin_le_iff.2 (by
      rintro _ ⟨_ | i, rfl⟩
      · exact hs
      · exact (separableClosure (coordinateField2 k t) Ω).algebraMap_mem ⟨_, coord_mem_adjoin_field t i⟩)
    exact this b.2.1
  have simple : ∀ b : R, (∀ a', b ∉ W a') → IsMonicRootWithUnitDerivative k O t b := fun b hb =>
    unit_deriv_root_of_separated_conjugates ht hn b.2.2 (hsep b) fun τ h1 h2 => good b hb τ h1 fun h3 =>
      h2 (agree τ 1 h1 (fun _ => rfl) h3 b b.2)
  obtain ⟨θ, hθ⟩ : ∃ θ : R, ∀ a', θ ∉ W a' := by
    by_contra hc
    push Not at hc
    obtain ⟨a', h'⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := W)
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hc x))
    exact hW a' h'
  have hfin : (insert 0 (⋃ a', {c : k | c • θ + ⟨a, haR⟩ ∈ W a'})).Finite := by
    refine (Set.finite_iUnion fun a' => Set.Subsingleton.finite fun c hc c' hc' => ?_).insert 0
    by_contra hNonzero
    have := (W a').sub_mem (x := c • θ + ⟨a, haR⟩) (y := c' • θ + ⟨a, haR⟩) hc hc'
    rw [add_sub_add_right_eq_sub, ← sub_smul, (W a').smul_mem_iff (sub_ne_zero.2 hNonzero)] at this
    exact hθ a' this
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists] at hc
  have hNotMem : ∀ a', c • θ ∉ W a' := fun a' hh => hθ a' (((W a').smul_mem_iff hc.1).1 hh)
  refine ⟨(c • θ : R), hsep _, simple _ hNotMem, simple _ hc.2, ?_⟩
  refine mem_of_fixed_by_automorphisms _ (isAlgebraic_of_le le_sup_left ht) (isSeparable_of_le le_sup_left hs) fun τ hτ => ?_
  by_contra hNonzero
  have := good _ hNotMem τ (fun i => hτ _ ((le_sup_left : coordinateField2 k t ≤ _) (coord_mem_adjoin_field t i))) hNonzero
  rw [hτ _ ((le_sup_right : k⟮((c • θ : R) : Ω)⟯ ≤ _) (mem_adjoin_simple_self k _))] at this
  simp at this


theorem valuation_le_of_inertia_fixed [IsAlgClosed Ω] [Infinite k] (ht : Algebra.IsAlgebraic (coordinateField2 k t) Ω)
    (hn : IsIntegrallyClosed (hFlatRep k t)) (hO : Over k O) (hTMem16 : ∀ i, t i ∈ O) {a : Ω} (ha : IsIntegral (hFlatRep k t) a)
    (hs : IsSeparable (coordinateField2 k t) a) (h : ∀ τ ∈ inertiaSubgroup6 k O t, τ a = a) (v : IndexSet k (coordinateField2 k t))
    (hWitness : O.comap (algebraMap (coordinateField2 k t) Ω) = placeRing v) (h1 : O.valuation a < 1) :
    O.valuation a ≤ O.valuation (v.uniformizer : Ω) := by
  obtain ⟨θ, -, ⟨χ, h2, h3, h4⟩, -, h5⟩ := exists_separable_generator_of_inertia_fixed ht hn hO hTMem16 ha hs h
  obtain ⟨b, hb, hab⟩ := place_extend_spec O (coordinateField2 k t) v hWitness (specializePolynomial4 t χ) (h2.map _) (fun i => by
    rw [specializePolynomial4, Polynomial.coeff_map]
    exact ⟨algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_range4 t _), mem_of_is_integral_adjoin_range hO hTMem16 (is_integral_adjoin_aeval t _)⟩) h3 h4 a h5
  rw [hab] at h1 ⊢
  have e := v.val.isEquiv_valuation_valuationSubring
  have hBLe14 := comap_valuation_lt_one_iff11 (algebraMap (coordinateField2 k t) Ω) O ⟨b, hb⟩
  have h7 := comap_valuation_le_iff16 (algebraMap (coordinateField2 k t) Ω) O ⟨b, hb⟩ v.uniformizer
  rw [hWitness] at hBLe14 h7
  refine h7.1 ((e _ _).1 ?_)
  rw [v.val_uniformizer]
  exact v.ordGe_one_iff.2 (e.lt_one_iff_lt_one.2 (hBLe14.2 h1))


theorem fixes_of_valuation_power_match (hO : Over k O) (E E' M : IntermediateField k Ω) (h : E ≤ E') (h' : E' ≤ M)
    (hG : IsGalois E (extendScalars (h.trans h'))) (hp : ((E.relfinrank M : ℕ) : k) ≠ 0) (v : IndexSet k E)
    (hWitness : O.comap (algebraMap E Ω) = placeRing v) (τ : Ω ≃ₐ[k] Ω) (hE : ∀ a ∈ E, τ a = a)
    (hτ : ∀ b ∈ O, O.valuation (τ b - b) < 1)
    (hValEq14 : ∀ a ∈ E', ∃ (r : ℕ) (b : Ω), τ b = b ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b) :
    ∀ a ∈ E', τ a = a := by
  set N := E.relfinrank M with hN
  have hNNe : N ≠ 0 := fun h0 => hp (by rw [h0]; simp)
  have hValInvLe : O.valuation ((N : Ω)⁻¹) ≤ 1 := by
    rw [O.valuation_le_one_iff, ← map_natCast (algebraMap k Ω), ← map_inv₀]; exact hO _
  have hNCastNeZero : (N : Ω) ≠ 0 := by rw [← map_natCast (algebraMap k Ω)]; exact (map_ne_zero _).2 hp
  have hfr : Module.finrank E (extendScalars (h.trans h')) = N := (relfinrank_eq_finrank_of_le _).symm
  haveI : FiniteDimensional E (extendScalars (h.trans h')) := Module.finite_of_finrank_pos (by omega)
  let tauE : Ω ≃ₐ[E] Ω := { (τ : Ω ≃+* Ω) with commutes' := fun x => hE x x.2 }
  let ρ := tauE.restrictNormal (extendScalars (h.trans h'))
  have hρ : ∀ (i : ℕ) (b : extendScalars (h.trans h')), (((ρ ^ i) b : extendScalars (h.trans h')) : Ω) = (τ ^ i) b := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ih]
      exact tauE.restrictNormal_commutes (extendScalars (h.trans h')) ((ρ ^ i) b)
  have hM : ∀ (i : ℕ), ∀ b ∈ M, (τ ^ i) b ∈ M := fun i b hb => by
    rw [← hρ i ⟨b, hb⟩]; exact ((ρ ^ i) ⟨b, hb⟩).2
  have hper : ∀ b ∈ M, (τ ^ N) b = b := fun b hb => by
    rw [← hρ N ⟨b, hb⟩, ← hfr, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']; rfl
  have hfix : ∀ b, τ b = b → ∀ i : ℕ, (τ ^ i) b = b := fun b hb i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hb, ih]
  have hτi : ∀ b ∈ O, ∀ i : ℕ, O.valuation ((τ ^ i) b - b) < 1 := fun b hb i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : (τ ^ i) b ∈ O := by
        have := add_mem ((O.valuation_le_one_iff _).1 ih.le) hb
        rwa [sub_add_cancel] at this
      have : (τ ^ (i + 1)) b - b = (τ ((τ ^ i) b) - (τ ^ i) b) + ((τ ^ i) b - b) := by
        rw [pow_succ', AlgEquiv.mul_apply]; ring
      rw [this]; exact O.valuation.map_add_lt (hτ _ h1) ih
  let avgMap : Ω → Ω := fun a => (N : Ω)⁻¹ * ∑ i ∈ Finset.range N, (τ ^ i) a
  have hAv : ∀ a ∈ M, τ (avgMap a) = avgMap a := fun a ha => by
    have h1 := Finset.sum_range_succ' (fun i => (τ ^ i) a) N
    rw [Finset.sum_range_succ, hper a ha, pow_zero, AlgEquiv.one_apply, add_left_inj] at h1
    simp only [avgMap]
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    conv_rhs => rw [h1]
    simp only [pow_succ', AlgEquiv.mul_apply]
  haveI : ExpChar Ω (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k Ω).injective _
  have key : ∀ (a b : Ω) (r : ℕ), τ b = b → O.valuation a ^ ringExpChar k ^ r = O.valuation b →
      O.valuation a = O.valuation (avgMap a) := by
    intro a b r hb hab
    by_cases ha : a = 0
    · simp [ha, avgMap]
    have hbNe : b ≠ 0 := fun h0 => by
      rw [h0, map_zero, ← map_pow, Valuation.zero_iff] at hab
      exact pow_ne_zero _ ha hab
    have hw : O.valuation (a ^ ringExpChar k ^ r / b) = 1 := by
      rw [map_div₀, map_pow, hab, div_self ((Valuation.ne_zero_iff _).2 hbNe)]
    have h1 : ∀ i : ℕ, O.valuation ((τ ^ i) a / a - 1) < 1 := fun i => by
      have h2 := hτi _ ((O.valuation_le_one_iff _).1 hw.le) i
      have h3 : (τ ^ i) (a ^ ringExpChar k ^ r / b) - a ^ ringExpChar k ^ r / b =
          ((τ ^ i) a / a - 1) ^ ringExpChar k ^ r * (a ^ ringExpChar k ^ r / b) := by
        rw [sub_pow_expChar_pow, map_div₀, map_pow, hfix b hb, div_pow, one_pow]
        field_simp
      rw [h3, map_mul, hw, mul_one, map_pow] at h2
      exact not_le.1 fun hle => not_le.2 h2 (one_le_pow₀ hle)
    have h4 : avgMap a = a * (1 + (∑ i ∈ Finset.range N, ((τ ^ i) a / a - 1)) * (N : Ω)⁻¹) := by
      simp only [avgMap]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    rw [h4, map_mul, O.valuation.map_one_add_of_lt, mul_one]
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (O.valuation.map_sum_lt one_ne_zero fun i _ => h1 i) hValInvLe
  let E₁ : IntermediateField k Ω := M ⊓ fixedField (Subgroup.zpowers τ)
  have hMemE1 : ∀ {x}, x ∈ E₁ ↔ x ∈ M ∧ τ x = x := fun {x} => by
    refine and_congr Iff.rfl ((mem_fixedField_iff _ x).trans ⟨fun H => H τ (Subgroup.mem_zpowers τ), fun H f hf => ?_⟩)
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer (Ω ≃ₐ[k] Ω) x)).2 H hf
  have hImageMem15 : ∀ a ∈ M, avgMap a ∈ E₁ := fun a ha =>
    hMemE1.2 ⟨mul_mem (inv_mem (_root_.natCast_mem M N)) (sum_mem fun i _ => hM i a ha), hAv a ha⟩
  have hle : E ≤ E₁ := fun x hx => hMemE1.2 ⟨h' (h hx), hE x hx⟩
  have hab := @compositum_valuation_aux k Ω _ _ _ O hO E E₁ E' M hle h inf_le_left h' hG hp v hWitness (fun a ha => by
    obtain ⟨r, b, h1, h2⟩ := hValEq14 a ha
    exact ⟨avgMap a, hImageMem15 a (h' ha), key a b r h1 h2⟩)
  intro a ha
  obtain ⟨b, hb, h1⟩ := hab (a - avgMap a)
    (sub_mem ((le_sup_right : E' ≤ E₁ ⊔ E') ha) ((le_sup_left : E₁ ≤ E₁ ⊔ E') (hImageMem15 a (h' ha))))
  have h2 := key (a - avgMap a) b 0 (hMemE1.1 hb).2 (by simpa using h1)
  have h3 : avgMap (a - avgMap a) = 0 := by
    have := hfix _ (hAv a (h' ha))
    show (N : Ω)⁻¹ * ∑ i ∈ Finset.range N, (τ ^ i) (a - avgMap a) = 0
    simp only [map_sub, this]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hNCastNeZero, one_mul]
    exact sub_self _
  rw [h3, map_zero, Valuation.zero_iff, sub_eq_zero] at h2
  rw [h2]; exact hAv a (h' ha)


theorem constantCoeff_comp_lineSeries (t : ι → Ω) (u : ι → k) : (PowerSeries.constantCoeff (R := Ω)).comp (directionalSeriesMap t u) =
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp [directionalSeriesMap, PowerSeries.algebraMap_apply]
  · simp [directionalSeriesMap]

theorem constantCoeff_eval_map_lineSeries (t : ι → Ω) (u : ι → k) (χ : Polynomial (MvPolynomial ι k)) (x : PowerSeries Ω) :
    PowerSeries.constantCoeff ((χ.map (directionalSeriesMap t u)).eval x) = (specializePolynomial4 t χ).eval (PowerSeries.constantCoeff x) := by
  rw [specializePolynomial4, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, constantCoeff_comp_lineSeries]

theorem exists_adic_lift_of_separable {K L A : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] [CommRing A] (I : Ideal A)
    [IsAdicComplete I A] (φ : K →+* A) (f : L →+* A ⧸ I)
    (h : ∀ x, f (algebraMap K L x) = Ideal.Quotient.mk I (φ x)) :
    ∃ T : L →+* A, (∀ a, Ideal.Quotient.mk I (T a) = f a) ∧ ∀ x, T (algebraMap K L x) = φ x := by
  letI := φ.toAlgebra
  haveI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  obtain ⟨T, hT⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := K) (A := L) (I := I)
    { f with commutes' := h }
  exact ⟨T, fun a => DFunLike.congr_fun hT a, T.commutes⟩

theorem exists_separable_power_series_lift (ht : AlgebraicIndependent k t) (u : ι → k) : ∃ T : Ω → PowerSeries Ω,
    (∀ a b, IsSeparable (coordinateField2 k t) a → IsSeparable (coordinateField2 k t) b → T (a - b) = T a - T b) ∧
    ∀ a, IsSeparable (coordinateField2 k t) a → PowerSeries.constantCoeff (T a) = a ∧
      ∀ χ : Polynomial (MvPolynomial ι k), (specializePolynomial4 t χ).eval a = 0 → (χ.map (directionalSeriesMap t u)).eval (T a) = 0 := by
  classical
  open scoped algebraAdjoinAdjoin in
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : coordinateField2 k t →+* PowerSeries Ω, (∀ x, PowerSeries.constantCoeff (φ x) = x) ∧
      ∀ P, φ ⟨aeval t P, algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_range4 t P)⟩ = directionalSeriesMap t u P := by
    let g : hFlatRep k t →+* PowerSeries Ω := (directionalSeriesMap t u).comp ht.aevalEquiv.symm.toRingEquiv.toRingHom
    have hg0 : ∀ P, g (ht.aevalEquiv P) = directionalSeriesMap t u P := fun P => congrArg (directionalSeriesMap t u) (ht.aevalEquiv.symm_apply_apply P)
    have hg : ∀ x, PowerSeries.constantCoeff (g x) = x := fun x => by
      obtain ⟨P, rfl⟩ := ht.aevalEquiv.surjective x
      rw [hg0]
      exact DFunLike.congr_fun (constantCoeff_comp_lineSeries t u) P
    have hu : ∀ x : nonZeroDivisors (hFlatRep k t), IsUnit (g x) := fun x => by
      rw [PowerSeries.isUnit_iff_constantCoeff, hg, isUnit_iff_ne_zero]
      exact fun h0 => nonZeroDivisors.ne_zero x.2 (Subtype.ext h0)
    refine ⟨IsLocalization.lift hu, fun x => ?_, fun P => ?_⟩
    · have : (PowerSeries.constantCoeff (R := Ω)).comp (IsLocalization.lift (S := coordinateField2 k t) hu) = algebraMap _ Ω := by
        refine IsLocalization.ringHom_ext (nonZeroDivisors (hFlatRep k t)) (RingHom.ext fun x => ?_)
        rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq, hg]; rfl
      exact DFunLike.congr_fun this x
    · rw [← hg0]
      exact IsLocalization.lift_eq (S := coordinateField2 k t) hu (ht.aevalEquiv P)
  let L := separableClosure (coordinateField2 k t) Ω
  have hq : ∀ x y : PowerSeries Ω, Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) x =
      Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) y ↔ PowerSeries.constantCoeff x = PowerSeries.constantCoeff y :=
    fun x y => by rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero]
  obtain ⟨T, h1, h2⟩ := exists_adic_lift_of_separable (K := coordinateField2 k t) (L := L) (Ideal.span {(PowerSeries.X : PowerSeries Ω)}) φ
    ((Ideal.Quotient.mk _).comp ((PowerSeries.C (R := Ω)).comp (algebraMap L Ω))) fun x =>
      (hq _ _).2 (by rw [hφ]; exact PowerSeries.constantCoeff_C _)
  refine ⟨fun a => if h : a ∈ L then T ⟨a, h⟩ else 0, fun a b (ha : a ∈ L) (hb : b ∈ L) => ?_,
    fun a (ha : a ∈ L) => ⟨?_, fun χ hχ => ?_⟩⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (sub_mem ha hb)]
    exact map_sub T ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [dif_pos ha]
    exact ((hq _ _).1 (h1 ⟨a, ha⟩)).trans (PowerSeries.constantCoeff_C _)
  · simp only [dif_pos ha]
    let g : MvPolynomial ι k →+* L := (algebraMap (coordinateField2 k t) L).comp
      ((aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (coordinateField2 k t)
        fun P => algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_range4 t P))
    have h3 : T.comp g = directionalSeriesMap t u := RingHom.ext fun P => (h2 _).trans (hφ' P)
    have h4 : χ.eval₂ g ⟨a, ha⟩ = 0 := by
      refine (algebraMap L Ω).injective ?_
      rw [Polynomial.hom_eval₂, map_zero, ← hχ, specializePolynomial4, Polynomial.eval_map]; rfl
    rw [Polynomial.eval_map, ← h3, ← Polynomial.hom_eval₂, h4, map_zero]

theorem lineSeries_root_unique (u : ι → k) {χ : Polynomial (MvPolynomial ι k)} {x x' : PowerSeries Ω}
    (hx : (χ.map (directionalSeriesMap t u)).eval x = 0) (hx' : (χ.map (directionalSeriesMap t u)).eval x' = 0)
    (h : PowerSeries.constantCoeff x = PowerSeries.constantCoeff x')
    (hd : (specializePolynomial4 t χ).derivative.eval (PowerSeries.constantCoeff x) ≠ 0) : x = x' := by
  obtain ⟨z, hz⟩ := (χ.map (directionalSeriesMap t u)).binomExpansion x (x' - x)
  rw [add_sub_cancel, hx, hx'] at hz
  have h1 : (x' - x) * ((χ.map (directionalSeriesMap t u)).derivative.eval x + z * (x' - x)) = 0 := by rw [hz]; ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (sub_eq_zero.1 h2).symm
  · have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_add, map_mul, map_sub, h, sub_self, mul_zero, add_zero, map_zero, Polynomial.derivative_map,
      constantCoeff_eval_map_lineSeries] at h3
    rw [specializePolynomial4, Polynomial.derivative_map] at hd
    exact absurd h3 hd

theorem exists_integral_lineSeries (hO : Over k O) (hTMem16 : ∀ i, t i ∈ O) (u : ι → k) : ∃ g : MvPolynomial ι k →+* PowerSeries O,
    ∀ (K : Type) [Field K] [Algebra k K] (π : O →+* K), (∀ c, π ⟨_, hO c⟩ = algebraMap k K c) →
      (PowerSeries.map π).comp g = directionalSeriesMap (fun i => π ⟨_, hTMem16 i⟩) u := by
  refine ⟨eval₂Hom ((PowerSeries.C (R := O)).comp ((algebraMap k Ω).codRestrict O hO)) fun i =>
    PowerSeries.C ⟨_, hTMem16 i⟩ + PowerSeries.C ⟨_, hO (u i)⟩ * PowerSeries.X, fun K _ _ π hπ => ?_⟩
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp only [directionalSeriesMap, RingHom.comp_apply, eval₂Hom_C, PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      algHom_C, PowerSeries.algebraMap_apply, ← hπ]
    rfl
  · simp [directionalSeriesMap, hπ]

theorem constantCoeff_map4 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map f x) = f (PowerSeries.constantCoeff x) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coeff_mem_of_unit_derivative_lift (hO : Over k O) (hTMem16 : ∀ i, t i ∈ O) (u : ι → k) {x : PowerSeries Ω} {θ : Ω} (hθ : IsMonicRootWithUnitDerivative k O t θ)
    (h0 : PowerSeries.constantCoeff x = θ)
    (hx : ∀ χ : Polynomial (MvPolynomial ι k), (specializePolynomial4 t χ).eval θ = 0 → (χ.map (directionalSeriesMap t u)).eval x = 0) (j : ℕ) :
    PowerSeries.coeff j x ∈ O := by
  obtain ⟨χ, h1, h2, h3⟩ := hθ
  have hThetaMem : θ ∈ O := mem_of_is_integral_adjoin_range hO hTMem16 (isIntegral_of_root_of_monic_lift h1 h2)
  obtain ⟨g, hg⟩ := exists_integral_lineSeries hO hTMem16 u
  have hg' : (PowerSeries.map O.subtype).comp g = directionalSeriesMap t u := hg Ω O.subtype fun _ => rfl
  have homogeneousEvaluation : ∀ (Q : Polynomial (MvPolynomial ι k)) (a : PowerSeries O),
      PowerSeries.map O.subtype ((Q.map g).eval a) = (Q.map (directionalSeriesMap t u)).eval (PowerSeries.map O.subtype a) := fun Q a => by
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hg']
  have hcc : ∀ Q : Polynomial (MvPolynomial ι k),
      O.subtype (PowerSeries.constantCoeff ((Q.map g).eval (PowerSeries.C ⟨θ, hThetaMem⟩))) = (specializePolynomial4 t Q).eval θ := fun Q => by
    rw [← constantCoeff_map4, homogeneousEvaluation, constantCoeff_eval_map_lineSeries, PowerSeries.map_C, PowerSeries.constantCoeff_C]; rfl
  obtain ⟨a, ha, ha'⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries O)}) (χ.map g)
    (h1.map g) (PowerSeries.C ⟨θ, hThetaMem⟩) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      exact Subtype.ext ((hcc χ).trans h2)) (by
      refine IsUnit.map _ ?_
      rw [PowerSeries.isUnit_iff_constantCoeff, O.valuation_eq_one_iff, Polynomial.derivative_map]
      rw [specializePolynomial4, Polynomial.derivative_map] at h3
      exact (congrArg O.valuation (hcc _)).trans h3)
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero, PowerSeries.constantCoeff_C] at ha'
  have : x = PowerSeries.map O.subtype a := lineSeries_root_unique u (hx χ h2) (by rw [← homogeneousEvaluation, ha.eq_zero, map_zero])
    (by rw [constantCoeff_map4, ha', h0]; rfl) (by
      rw [h0]; intro h; rw [h] at h3; simp at h3)
  rw [this, PowerSeries.coeff_map]
  exact (PowerSeries.coeff j a).2

theorem eq_zero_of_lineSeries_vanish [Infinite k] {P : MvPolynomial ι k} (h : ∀ u, directionalSeriesMap t u P = 0) : P = 0 := by
  refine MvPolynomial.map_injective _ (algebraMap k Ω).injective ?_
  refine MvPolynomial.funext_set (fun i => Set.range fun c : k => t i + algebraMap k Ω c)
    (fun i => Set.infinite_range_of_injective fun a b hab => (algebraMap k Ω).injective (add_left_cancel hab)) ?_
  intro x hx
  choose u hu using fun i => hx i (Set.mem_univ i)
  let g : MvPolynomial ι k →+* Polynomial Ω := eval₂Hom (Polynomial.C.comp (algebraMap k Ω)) fun i =>
    Polynomial.C (t i) + Polynomial.C (algebraMap k Ω (u i)) * Polynomial.X
  have h1 : Polynomial.coeToPowerSeries.ringHom.comp g = directionalSeriesMap t u := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [directionalSeriesMap, g, PowerSeries.algebraMap_apply]
    · simp [directionalSeriesMap, g]
  have h2 : (Polynomial.evalRingHom 1).comp g = (eval x).comp (MvPolynomial.map (algebraMap k Ω)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [g]
    · simp [g, ← hu i]
  have h3 : g P = 0 := Polynomial.coe_eq_zero_iff.1 ((DFunLike.congr_fun h1 P).trans (h u))
  have h4 := DFunLike.congr_fun h2 P
  rw [RingHom.comp_apply, h3, map_zero] at h4
  rw [map_zero, map_zero]
  exact h4.symm

theorem eq_zero_of_small_series_roots [Infinite k] [Finite ι] (hO : Over k O) (hTMem16 : ∀ i, t i ∈ O) {δ : Ω}
    (hδ : IsIntegral (hFlatRep k t) δ) (h : ∀ u : ι → k, ∃ x : PowerSeries Ω, (∀ j, O.valuation (PowerSeries.coeff j x) < 1) ∧
      ∀ χ : Polynomial (MvPolynomial ι k), (specializePolynomial4 t χ).eval δ = 0 → (χ.map (directionalSeriesMap t u)).eval x = 0) : δ = 0 := by
  letI : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp ((algebraMap k Ω).codRestrict O hO)).toAlgebra
  have key : ∀ χ : Polynomial (MvPolynomial ι k), (specializePolynomial4 t χ).eval δ = 0 → χ.coeff 0 = 0 := fun χ hχ => by
    refine eq_zero_of_lineSeries_vanish (t := fun i => IsLocalRing.residue O ⟨_, hTMem16 i⟩) fun u => ?_
    obtain ⟨x, h1, h2⟩ := h u
    obtain ⟨g, hg⟩ := exists_integral_lineSeries hO hTMem16 u
    have hg' : (PowerSeries.map O.subtype).comp g = directionalSeriesMap t u := hg Ω O.subtype fun _ => rfl
    let a : PowerSeries O := PowerSeries.mk fun j => ⟨_, (O.valuation_le_one_iff _).1 (h1 j).le⟩
    have ha : PowerSeries.map O.subtype a = x := by ext j; simp [a]
    have ha' : PowerSeries.map (IsLocalRing.residue O) a = 0 := by
      ext j
      rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, PowerSeries.coeff_mk]
      exact h1 j
    have h3 : χ.eval₂ g a = 0 := by
      refine PowerSeries.map_injective O.subtype Subtype.val_injective ?_
      rw [Polynomial.hom_eval₂, hg', ha, map_zero, ← Polynomial.eval_map, h2 χ hχ]
    have h4 := congrArg (PowerSeries.map (IsLocalRing.residue O)) h3
    rwa [Polynomial.hom_eval₂, hg _ _ (fun _ => rfl), ha', map_zero, Polynomial.eval₂_at_zero] at h4
  by_contra h0
  obtain ⟨p, hp, hp'⟩ := hδ
  obtain ⟨χ, h1, h2⟩ := exists_monic_lift_of_monic hp
  obtain ⟨Q, h3, h4⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ h1.ne_zero 0
  rw [map_zero, sub_zero] at h3 h4
  refine h4 (Polynomial.X_dvd_iff.2 (key Q ?_))
  rw [← Polynomial.eval_map, ← h2, h3, specializePolynomial4, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp'
  exact (mul_eq_zero.1 hp').resolve_left (pow_ne_zero _ h0)


section sys
variable [IsAlgClosed k] {S : PolarizedDynamicalSystem k} {y y' : S.ι → Ω} {D : Ideal S.R}

omit [IsAlgClosed k] in
theorem natCast_ne_zero_of_coprime_char {m : ℕ} (hm : m ≠ 0) (h : ∀ p : ℕ, p.Prime → (p : k) = 0 → ¬ p ∣ m) : (m : k) ≠ 0 := by
  intro h0
  have h1 := (ringChar.spec k m).1 h0
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h2 | h2
  · exact h _ h2 ((ringChar.spec k _).2 dvd_rfl) h1
  · rw [h2] at h1; exact hm (Nat.eq_zero_of_zero_dvd h1)

omit [IsAlgClosed k] in
theorem isSeparable_of_relfinrank_lt_char {E E' : IntermediateField k Ω} (h : E ≤ E') (h0 : 0 < E.relfinrank E')
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → E.relfinrank E' < p) {a : Ω} (ha : a ∈ E') : IsSeparable E a := by
  rw [relfinrank_eq_finrank_of_le h] at h0 hp
  haveI : FiniteDimensional E (extendScalars h) := Module.finite_of_finrank_pos h0
  refine IsSeparable.map (x := (⟨a, ha⟩ : extendScalars h)) (extendScalars h).val Subtype.val_injective ?_
  set x : extendScalars h := ⟨a, ha⟩
  have hi : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have h1 := minpoly.natDegree_pos hi
  have h2 := Nat.le_of_dvd h0 (minpoly.degree_dvd hi)
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2 fun h3 => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
  have h4 := Polynomial.coeff_derivative (minpoly E x) m
  have h5 : (minpoly E x).coeff (m + 1) = 1 := by
    have := (minpoly.monic hi).coeff_natDegree
    rwa [hm] at this
  rw [h3, h5, Polynomial.coeff_zero, one_mul, ← Nat.cast_succ, ← map_natCast (algebraMap k E), eq_comm,
    map_eq_zero] at h4
  exact natCast_ne_zero_of_coprime_char (Nat.succ_ne_zero m) (fun p hBLe14 h7 hValLe18 => by
    have := Nat.le_of_dvd (Nat.succ_pos m) hValLe18
    have := hp p hBLe14 h7
    omega) h4

omit [IsAlgClosed k] in
theorem isSeparable_trans {E E' : IntermediateField k Ω} (h : E ≤ E') (h1 : ∀ b ∈ E', IsSeparable E b) {a : Ω}
    (ha : IsSeparable E' a) : IsSeparable E a := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable E E' := ⟨fun b => IsSeparable.tower_bot (E := Ω) (h1 b b.2)⟩
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable E ha

omit [IsAlgClosed k] in
theorem isIntegral_field_of_adjoin {a : Ω} (ha : IsIntegral (hFlatRep k t) a) : IsIntegral (coordinateField2 k t) a := by
  open scoped algebraAdjoinAdjoin in
  exact ha.tower_top

omit [IsAlgClosed k] in
theorem coordField_le_kernelField (y : S.ι → Ω) : coordinateField2 k (S.point2 y) ≤ S.kerFixedField y := adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)

theorem kernelField_iterate_le (y : S.ι → Ω) (l : ℕ) : S.kerFixedField (S.map_mem2^[l] y) ≤ S.kerFixedField y :=
  adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (iterate_coord_mem_adjoin y l i))

theorem relfinrank_pos (h : S.On2 y) : 0 < (coordinateField2 k (S.point2 y)).relfinrank (S.kerFixedField y) := by
  rw [relfinrank_eq_finrank_of_le (coordField_le_kernelField y), show extendScalars (coordField_le_kernelField y) = _ from extendScalars_adjoin (coordField_le_kernelField y)]
  haveI := finiteDimensional_adjoin (K := coordinateField2 k (S.point2 y)) (S := Set.range y)
    (by rintro _ ⟨j, rfl⟩; exact isIntegral_field_of_adjoin (is_integral_coord_over_base h j))
  exact Module.finrank_pos

theorem relfinrank_lt_char (hS : S.ShiftChainCondition) (h : S.GeneralPosition2 y) {p : ℕ} (hp : p.Prime) (h0 : (p : k) = 0) :
    (coordinateField2 k (S.point2 y)).relfinrank (S.kerFixedField y) < p ∧ S.d ^ S.n < p := by
  have h1 : (coordinateField2 k (S.point2 y)).relfinrank (S.kerFixedField y) * S.d ^ S.n < p := hS p hp h0 Ω y h
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos (lt_of_lt_of_le two_pos S.two_le) _)) h1,
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (relfinrank_pos (on_of_generic h))) h1⟩

theorem is_separable_over_model_field (hS : S.ShiftChainCondition) (h : S.GeneralPosition2 y) : ∀ a ∈ S.kerFixedField y, IsSeparable (coordinateField2 k (S.point2 y)) a := by
  exact fun a ha => isSeparable_of_relfinrank_lt_char (coordField_le_kernelField y) (relfinrank_pos (on_of_generic h)) (fun p h1 h2 => (relfinrank_lt_char hS h h1 h2).1) ha

theorem isSeparable_over_iterate_field (hS : S.ShiftChainCondition) (l : ℕ) : ∀ {y : S.ι → Ω}, S.GeneralPosition2 y → ∀ a ∈ S.kerFixedField y,
    IsSeparable (S.kerFixedField (S.map_mem2^[l] y)) a := by
  induction l with
  | zero => intro y _ a ha; exact isSeparable_algebraMap (F := S.kerFixedField y) (K := Ω) ⟨a, ha⟩
  | succ l ih =>
    intro y h a ha
    refine isSeparable_trans (kernelField_iterate_le (S.map_mem2 y) l) (ih ((S.generalPosition_map (on_of_generic h)).2 h)) (isSeparable_of_relfinrank_lt_char (kernelField_iterate_le y 1) ?_ ?_ ha)
    · exact (S.adjoin_map_finiteDimensional h).symm ▸ pow_pos (lt_of_lt_of_le two_pos S.two_le) _
    · exact fun p h1 h2 => (S.adjoin_map_finiteDimensional h).symm ▸ (relfinrank_lt_char hS h h1 h2).2

omit [IsAlgClosed k] in
theorem iterate_comp_algHom {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω) (l : ℕ) : ∀ w : S.ι → K,
    S.map_mem2^[l] (φ ∘ w) = φ ∘ S.map_mem2^[l] w := by
  induction l with
  | zero => intro w; rfl
  | succ l ih =>
    intro w
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact (comp_aeval_apply w φ (S.F i)).symm

omit [IsAlgClosed k] in
theorem condition_comp_algHom_iff {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω) (w : S.ι → K) : S.On2 (φ ∘ w) ↔ S.On2 w := by
  refine forall_congr' fun P => forall_congr' fun _ => ?_
  show aeval (φ ∘ w) P = 0 ↔ aeval w P = 0
  rw [← map_eq_zero_iff φ φ.injective, comp_aeval_apply]; rfl

theorem fixed_of_iterate_fixed_prime_order [IsAlgClosed Ω] (hS : S.ShiftChainCondition) {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω)
    (ρ : K ≃ₐ[k] K) {p : ℕ} (hp : p.Prime) (h0 : (p : k) = 0) (hρ : ρ ^ p = 1) (l : ℕ) : ∀ w : S.ι → K,
    S.GeneralPosition2 (φ ∘ w) → ρ ∘ S.map_mem2^[l] w = S.map_mem2^[l] w → ρ ∘ w = w := by
  induction l with
  | zero => exact fun w _ h => h
  | succ l ih =>
    intro w hw h
    have hg : S.GeneralPosition2 (φ ∘ S.map_mem2 w) := iterate_comp_algHom φ 1 w ▸ (generic_iterate_step_iff (on_of_generic hw) 1).2 hw
    have h1 := ih (S.map_mem2 w) hg h
    by_contra hNonzero
    haveI := Fact.mk hp
    let f : (S.ι → K) → S.ι → K := fun w => ρ ∘ w
    have hf : ∀ i : ℕ, f^[i] w = (ρ ^ i) ∘ w := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
    have hf' : ∀ i : ℕ, S.On2 (f^[i] w) ∧ S.map_mem2 (f^[i] w) = S.map_mem2 w := fun i => by
      induction i with
      | zero => exact ⟨(condition_comp_algHom_iff φ w).1 (on_of_generic hw), rfl⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨on_comp_alg_equiv ih.1 ρ, (iterate_map_comp_alg_equiv ρ _ 1).trans ((congrArg (ρ ∘ ·) ih.2).trans h1)⟩
    have h2 : Function.minimalPeriod f w = p :=
      Function.minimalPeriod_eq_prime (show f^[p] w = w by rw [hf, hρ]; rfl) hNonzero
    have h3 := Set.ncard_le_ncard_of_injOn (s := Set.Iio p) (fun i => φ ∘ f^[i] w)
      (t := {y | S.On2 y ∧ S.map_mem2^[1] y = φ ∘ S.map_mem2 w})
      (fun i _ => ⟨(condition_comp_algHom_iff φ _).2 (hf' i).1, (iterate_comp_algHom φ 1 _).trans (congrArg (φ ∘ ·) (hf' i).2)⟩)
      (fun i hi j hj hij => Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := w) (h2 ▸ hi) (h2 ▸ hj)
        (funext fun a => φ.injective (congrFun hij a))) (S.finite_iterate_fiber2 1 _)
    rw [S.iterate_preimage_count hS 1 hg, one_mul, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range] at h3
    exact absurd (relfinrank_lt_char hS hw hp h0).2 (not_lt.2 h3)

theorem exists_galois_bound_for_preimages [IsAlgClosed Ω] (hS : S.ShiftChainCondition) (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPosition2 z) :
    ∃ (M : IntermediateField k Ω) (h : S.kerFixedField z ≤ M), IsGalois (S.kerFixedField z) (extendScalars h) ∧
      (((S.kerFixedField z).relfinrank M : ℕ) : k) ≠ 0 ∧ ∀ w, S.On2 w → S.map_mem2^[l] w = z → S.kerFixedField w ≤ M := by
  let s : Set Ω := ⋃ w ∈ {w | S.On2 w ∧ S.map_mem2^[l] w = z}, Set.range w
  have hs : ∀ {x}, x ∈ s ↔ ∃ w, (S.On2 w ∧ S.map_mem2^[l] w = z) ∧ ∃ i, w i = x := fun {x} => by simp [s]
  haveI : Finite s := ((S.finite_iterate_fiber2 l z).biUnion fun w _ => Set.finite_range w).to_subtype
  have hsep : ∀ x ∈ s, IsSeparable (S.kerFixedField z) x := fun x hx => by
    obtain ⟨w, ⟨h1, rfl⟩, i, rfl⟩ := hs.1 hx
    exact isSeparable_over_iterate_field hS l ((generic_iterate_step_iff h1 l).1 hz) _ (coord_mem_adjoin_field w i)
  let M := adjoin (S.kerFixedField z) s
  have hle : S.kerFixedField z ≤ M.restrictScalars k := fun x hx => M.algebraMap_mem ⟨x, hx⟩
  have he : extendScalars hle = M := rfl
  haveI : FiniteDimensional (S.kerFixedField z) M := finiteDimensional_adjoin fun x hx => (hsep x hx).isIntegral
  haveI : Algebra.IsSeparable (S.kerFixedField z) M := (isSeparable_adjoin_iff_isSeparable _ _).2 hsep
  have lift : ∀ x ∈ s, ∃ (w : S.ι → M) (i : S.ι), (w i : Ω) = x ∧ S.GeneralPosition2 (M.val.restrictScalars k ∘ w) ∧
      ∀ j, S.map_mem2^[l] w j = algebraMap (S.kerFixedField z) M ⟨z j, coord_mem_adjoin_field z j⟩ := fun x hx => by
    obtain ⟨w, ⟨h1, h2⟩, i, rfl⟩ := hs.1 hx
    refine ⟨fun j => ⟨w j, subset_adjoin _ _ (hs.2 ⟨w, ⟨h1, h2⟩, j, rfl⟩)⟩, i, rfl,
      (generic_iterate_step_iff h1 l).1 (h2.symm ▸ hz), fun j => Subtype.ext ?_⟩
    exact (congrFun (iterate_comp_algHom (M.val.restrictScalars k) l _) j).symm.trans (congrFun h2 j)
  haveI : Normal (S.kerFixedField z) M := by
    have h1 : normalClosure (S.kerFixedField z) M Ω = M := by
      refine le_antisymm (normalClosure_le_iff.2 fun f => ?_) (le_normalClosure M)
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      refine adjoin_induction (S.kerFixedField z) (p := fun x hx => f ⟨x, hx⟩ ∈ M) ?_ ?_ ?_ ?_ ?_ hx
      · intro x hx
        obtain ⟨w, i, rfl, h1, h2⟩ := lift x hx
        refine subset_adjoin _ _ (hs.2 ⟨f.restrictScalars k ∘ w,
          ⟨(condition_comp_algHom_iff _ w).2 ((condition_comp_algHom_iff _ w).1 (on_of_generic h1)), ?_⟩, i, rfl⟩)
        rw [iterate_comp_algHom]
        funext j
        exact (congrArg f (h2 j)).trans (f.commutes _)
      · intro x
        exact (f.commutes x).symm ▸ M.algebraMap_mem x
      · intro x y hx hy h1 h2
        exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem h1 h2
      · intro x hx h1
        exact (map_inv₀ f ⟨x, hx⟩).symm ▸ inv_mem h1
      · intro x y hx hy h1 h2
        exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem h1 h2
    have h2 := (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := S.kerFixedField z) (K := M) (L := Ω)
      fun x => IsAlgClosed.splits _).normal
    rwa [h1] at h2
  haveI hG : IsGalois (S.kerFixedField z) M := {}
  refine ⟨M.restrictScalars k, hle, hG, ?_, fun w h1 h2 => adjoin_le_iff.2 ?_⟩
  · rw [relfinrank_eq_finrank_of_le hle, he]
    refine natCast_ne_zero_of_coprime_char Module.finrank_pos.ne' fun p hp h0 hd => ?_
    haveI := Fact.mk hp
    rw [← IsGalois.card_aut_eq_finrank] at hd
    obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card' p hd
    have h1 : (ρ.restrictScalars k) ^ p = 1 := by
      ext1 x
      have := DFunLike.congr_fun (pow_orderOf_eq_one ρ) x
      rw [hρ, AlgEquiv.coe_pow] at this
      rw [AlgEquiv.coe_pow]
      exact this
    have h2 : (ρ : M →ₐ[S.kerFixedField z] M) = AlgHom.id _ _ := adjoin_algHom_ext _ fun x hx => by
      obtain ⟨w, i, rfl, h3, h4⟩ := lift x hx
      exact congrFun (fixed_of_iterate_fixed_prime_order hS _ _ hp h0 h1 l w h3 (funext fun j => by
        rw [Function.comp_apply, h4]; exact ρ.commutes _)) i
    have h3 : ρ = 1 := AlgEquiv.ext fun x => DFunLike.congr_fun h2 x
    rw [h3, orderOf_one] at hρ
    exact hp.one_lt.ne hρ
  · rintro _ ⟨i, rfl⟩
    exact subset_adjoin (S.kerFixedField z) s (hs.2 ⟨w, ⟨h1, h2⟩, i, rfl⟩)

theorem isSeparable_of_iterate_eq [IsAlgClosed Ω] (hS : S.ShiftChainCondition) (h : S.GeneralPosition2 y) (h' : S.On2 y') {l : ℕ} (hl : S.map_mem2^[l] y' = S.map_mem2^[l] y) :
    ∀ a ∈ S.kerFixedField y', IsSeparable (coordinateField2 k (S.point2 y)) a := by
  intro a ha
  have := isSeparable_over_iterate_field hS l ((generic_iterate_step_iff h' l).1 (hl ▸ (generic_iterate_step_iff (on_of_generic h) l).2 h)) a ha
  rw [hl] at this
  exact isSeparable_trans (coordField_le_kernelField y) (is_separable_over_model_field hS h) (isSeparable_of_le (kernelField_iterate_le y l) this)

omit [IsAlgClosed k] in
theorem eval_lift_automorphism {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (t i) = t i) (χ : Polynomial (MvPolynomial ι k)) (a : Ω) :
    (specializePolynomial4 t χ).eval (τ a) = τ ((specializePolynomial4 t χ).eval a) := by
  have : (τ : Ω →+* Ω).comp (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom =
      (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom :=
    RingHom.ext fun P => map_eq_self_of_mem_adjoin h (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_range4 t P))
  have h2 := Polynomial.hom_eval₂ χ (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom (τ : Ω →+* Ω) a
  rw [this] at h2
  rw [specializePolynomial4, Polynomial.eval_map, Polynomial.eval_map]
  exact h2.symm

omit [IsAlgClosed k] in
theorem eq_of_close_simple_roots (hO : Over k O) (hTMem16 : ∀ i, t i ∈ O) {χ : Polynomial (MvPolynomial ι k)} {a b : Ω} (ha : a ∈ O)
    (h1 : (specializePolynomial4 t χ).eval a = 0) (h2 : (specializePolynomial4 t χ).eval b = 0) (h3 : O.valuation (b - a) < 1)
    (h4 : ¬ O.valuation ((specializePolynomial4 t χ.derivative).eval a) < 1) : b = a := by
  let g : MvPolynomial ι k →+* O := (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict O
    fun P => mem_of_is_integral_adjoin_range hO hTMem16 (is_integral_adjoin_aeval t P)
  have hg : ∀ (Q : Polynomial (MvPolynomial ι k)) (x : O), O.subtype ((Q.map g).eval x) = (specializePolynomial4 t Q).eval (x : Ω) :=
    fun Q x => by rw [specializePolynomial4, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]; rfl
  obtain ⟨z, hz⟩ := (χ.map g).binomExpansion ⟨a, ha⟩ ⟨b - a, (O.valuation_le_one_iff _).1 h3.le⟩
  have h5 := congrArg O.subtype hz
  rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.derivative_map, hg, hg, hg] at h5
  have hBLe14 : (specializePolynomial4 t χ).eval (a + (b - a)) =
    (specializePolynomial4 t χ).eval a + (specializePolynomial4 t χ.derivative).eval a * (b - a) + (z : Ω) * (b - a) ^ 2 := h5
  rw [add_sub_cancel, h1, h2] at hBLe14
  by_contra hNonzero
  have h7 : (specializePolynomial4 t χ.derivative).eval a = -((b - a) * z) :=
    mul_right_cancel₀ (sub_ne_zero.2 hNonzero) (by linear_combination -hBLe14)
  rw [h7, Valuation.map_neg, map_mul] at h4
  exact h4 (mul_lt_one_of_lt_of_le h3 (O.valuation_le_one z))

theorem exists_inertia_comparison_discriminant (hS : S.ShiftChainCondition) : ∃ Δ ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
    (O : ValuationSubring Ω) (D : Ideal S.R), S.On2 y → IsValuationCenter O y D → Δ ∉ D → inertiaSubgroup6 k O (S.point2 y) ≤ inertiaSubgroup6 k O y := by
  obtain ⟨K, _, _, z, hz, -⟩ := S.exists_restricted_action
  choose χ h1 h2 using fun j => exists_monic_lift_minpoly (is_integrally_closed_adjoin_of_indep (base_algebraic_indep_of_generic hz)) (is_integral_coord_over_base (on_of_generic hz) j)
  let ev : Polynomial (MvPolynomial (Fin S.n) k) → S.ι → S.R := fun Q j =>
    Q.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X j)
  have homogeneousEvaluation : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) Q j,
      aeval y (ev Q j) = (specializePolynomial4 (S.point2 y) Q).eval (y j) := fun Ω _ _ y Q j => by
    have := Polynomial.hom_eval₂ Q (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (aeval y : S.R →ₐ[k] Ω).toRingHom (X j)
    rw [specializePolynomial4, Polynomial.eval_map]
    refine this.trans ?_
    congr 1
    · exact RingHom.ext fun P => aeval_rename _ _ P
    · exact aeval_X y j
  have h3 : ∀ j, ev (χ j) j ∈ S.I := fun j => by
    rw [← hz]
    show aeval z _ = 0
    rw [homogeneousEvaluation, h2, Polynomial.eval_map_algebraMap, minpoly.aeval]
  haveI := S.prime
  refine ⟨∏ j, ev (χ j).derivative j, fun h => ?_, fun Ω _ _ y O D hy hc hD τ hτ => ⟨fun j => ?_, fun b hb =>
    hτ.2 b (is_integral_adjoin_trans (is_integral_coord_over_base hy) hb)⟩⟩
  · obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    rw [← hz] at hj
    have hj' : aeval z (ev (χ j).derivative j) = 0 := hj
    rw [homogeneousEvaluation, specializePolynomial4, ← Polynomial.derivative_map, ← specializePolynomial4, h2, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap] at hj'
    exact Polynomial.Separable.aeval_derivative_ne_zero (is_separable_over_model_field hS hz _ (coord_mem_adjoin_field z j)) (minpoly.aeval _ _) hj'
  · have h4 : (specializePolynomial4 (S.point2 y) (χ j)).eval (y j) = 0 := (homogeneousEvaluation Ω y _ j).symm.trans (hy (h3 j))
    refine eq_of_close_simple_roots (t := S.point2 y) hc.1 (fun i => hc.2.1 _) (hc.2.1 j) h4 (by rw [eval_lift_automorphism hτ.1, h4, map_zero])
      (hτ.2 _ (is_integral_coord_over_base hy j)) fun h5 => hD ?_
    rw [← homogeneousEvaluation, ← hc.2.2] at h5
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) h5

theorem fixed_of_iterate_fixed_by_inertia [IsAlgClosed Ω] (hS : S.ShiftChainCondition) (h : S.GeneralPosition2 y) (ha : Algebra.IsAlgebraic (S.kerFixedField y) Ω) (h' : S.On2 y') {l : ℕ}
    (hl : S.map_mem2^[l] y' = S.map_mem2^[l] y) (hD : S.IsPrimeDivisor D) (hc : IsValuationCenter O y D)
    (hValEq14 : ∀ a ∈ S.kerFixedField y', ∃ (r : ℕ) (b : Ω), b ∈ S.kerFixedField y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b) :
    ∀ τ ∈ inertiaSubgroup6 k O y, τ ∘ y' = y' := by
  intro τ hτ
  have hg := (generic_iterate_step_iff (on_of_generic h) l).2 h
  obtain ⟨M, h1, h2, h3, h4⟩ := exists_galois_bound_for_preimages hS l hg
  obtain ⟨v, hWitness⟩ := exists_place_comap_of_centered hg (centered_iterate_push hc hD l).2 (centered_iterate_push hc hD l).1
  funext j
  refine fixes_of_valuation_power_match hc.1 _ (S.kerFixedField y') M (hl ▸ kernelField_iterate_le y' l) (h4 y' h' hl) h2 h3 v hWitness τ
    (fun a ha => map_eq_self_of_mem_adjoin hτ.1 (kernelField_iterate_le y l ha)) (fun b hb => ?_) (fun a ha => ?_) _ (coord_mem_adjoin_field y' j)
  · obtain ⟨s, h5, hBLe14, h7⟩ := exists_unit_integral_multiplier h hD hc hb (ha.isAlgebraic b)
    have hValLe18 := hτ.2 s hBLe14
    have hValLt10 : O.valuation (τ s) = 1 := by
      rw [← h5]; exact O.valuation.map_eq_of_sub_lt (h5 ▸ hValLe18)
    have : τ s * (τ b - b) = (τ (s * b) - s * b) - (τ s - s) * b := by rw [map_mul]; ring
    rw [← one_mul (O.valuation _), ← hValLt10, ← map_mul, this, hValLt10]
    refine O.valuation.map_sub_lt (hτ.2 _ h7) ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hValLe18 ((O.valuation_le_one_iff b).2 hb)
  · obtain ⟨r, b, h5, hBLe14⟩ := hValEq14 a ha
    exact ⟨r, b, map_eq_self_of_mem_adjoin hτ.1 h5, hBLe14⟩

theorem inertia_fixed_of_specialisations [IsAlgClosed Ω] (h : S.GeneralPosition2 y) (halg : Algebra.IsAlgebraic (S.kerFixedField y) Ω) (hc : IsValuationCenter O y D) {a : Ω}
    (ha : IsIntegral (hFlatRep k (S.point2 y)) a) (hs : IsSeparable (coordinateField2 k (S.point2 y)) a)
    (H : ∀ (O' : ValuationSubring Ω) (D' : Ideal S.R), S.IsPrimeDivisor D' → D' ≤ D → IsValuationCenter O' y D' →
      ∀ τ ∈ inertiaSubgroup6 k O' (S.point2 y), τ a = a) : ∀ τ ∈ inertiaSubgroup6 k O y, τ a = a := by
  intro τ hτ
  have hTauFix : ∀ i, τ (S.point2 y i) = S.point2 y i := fun i => hτ.1 _
  have hn := is_integrally_closed_adjoin_of_indep (base_algebraic_indep_of_generic h)
  have hIntegral := is_algebraic_adjoin_of_integral (is_integral_coord_over_base (on_of_generic h)) halg
  let τ' : Ω →ₐ[coordinateField2 k (S.point2 y)] Ω := { (τ : Ω →+* Ω) with commutes' := fun x => map_eq_self_of_mem_adjoin hTauFix x.2 }
  have hs' : IsSeparable (coordinateField2 k (S.point2 y)) (τ a) := hs.map τ' τ.injective
  rw [← sub_eq_zero]
  refine eq_zero_of_small_series_roots (t := S.point2 y) hc.1 (fun i => hc.2.1 _) ((is_integral_of_aut_fixing_generators hTauFix ha).sub ha) fun u => ?_
  obtain ⟨T, h1, h2⟩ := exists_separable_power_series_lift (base_algebraic_indep_of_generic h) u
  refine ⟨T (τ a - a), fun j => ?_, (h2 _ (Field.isSeparable_sub hs' hs)).2⟩
  obtain ⟨χ, -, hχ⟩ := exists_monic_lift_minpoly hn ha
  have h3 : (specializePolynomial4 (S.point2 y) χ).eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have h4 : (specializePolynomial4 (S.point2 y) χ).eval (τ a) = 0 := by rw [eval_lift_automorphism hTauFix, h3, map_zero]
  have h5 : T (τ a) = PowerSeries.map (τ : Ω →+* Ω) (T a) := by
    refine lineSeries_root_unique (t := S.point2 y) u ((h2 _ hs').2 χ h4) ?_ ?_ ?_
    · have hBLe14 : (PowerSeries.map (τ : Ω →+* Ω)).comp (directionalSeriesMap (S.point2 y) u) = directionalSeriesMap (S.point2 y) u := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
        · simp [directionalSeriesMap, PowerSeries.algebraMap_apply]
        · simp [directionalSeriesMap, hTauFix]
      rw [Polynomial.eval_map, ← hBLe14, ← Polynomial.hom_eval₂, ← Polynomial.eval_map, (h2 _ hs).2 χ h3, map_zero]
    · rw [constantCoeff_map4, (h2 _ hs).1, (h2 _ hs').1]; rfl
    · rw [(h2 _ hs').1, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      refine Polynomial.Separable.aeval_derivative_ne_zero hs ?_
      rwa [hχ, Polynomial.eval_map_algebraMap] at h4
  obtain ⟨s, hBLe14, h7⟩ := exists_integral_multiple_outside_prime h (is_prime_and_ker_le_of_centered hc).1 (halg.isAlgebraic (PowerSeries.coeff j (T a)))
    fun O' D' a1 a2 a3 => by
      obtain ⟨θ, hSep, hThetaProp, hThetaBound, -⟩ := exists_separable_generator_of_inertia_fixed hIntegral hn a3.1 (fun i => a3.2.1 _) ha hs (H O' D' a1 a2 a3)
      have hSepAdd := Field.isSeparable_add hSep hs
      rw [← add_sub_cancel_left θ a, h1 _ _ hSepAdd hSep, map_sub]
      exact sub_mem (coeff_mem_of_unit_derivative_lift a3.1 (fun i => a3.2.1 _) u hThetaBound (h2 _ hSepAdd).1 (h2 _ hSepAdd).2 j)
        (coeff_mem_of_unit_derivative_lift a3.1 (fun i => a3.2.1 _) u hThetaProp (h2 _ hSep).1 (h2 _ hSep).2 j)
  have hValLe18 := hτ.2 _ h7
  have hValLt10 : O.valuation (aeval y s) = 1 := le_antisymm
    ((O.valuation_le_one_iff _).2 (mem_of_is_integral_adjoin_range hc.1 hc.2.1 (is_integral_adjoin_aeval y s))) (not_lt.1 (mt (hc.2.2 s).2 hBLe14))
  rw [map_mul, map_eq_self_of_mem_adjoin hτ.1 (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_range4 y s)), ← mul_sub, map_mul, hValLt10, one_mul] at hValLe18
  rw [h1 _ _ hs' hs, h5, map_sub, PowerSeries.coeff_map]
  exact hValLe18

end sys

end
end BoundContext.pairs
