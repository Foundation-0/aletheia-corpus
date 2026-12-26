/- Reading edition
Constructs common refinements of two local chart algebras over a shared ring, showing
compatible chart data glue to an amalgamated chart over both, with étaleness, divisibility
by p and uniqueness of lifts.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly
import P.PureShimura.S.SubringChartsAndValueCompatibility
import P.PureShimura.P.PowerSeriesEtaleLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ChartAmalgamation
open MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {l N p M : ℕ} {H : Transfer4.WeightedLieData s.N l} {v : Place2 p} {y : Vec2 D.n ℝ}
  {R R' Q Q' B : Type} [CommRing R] [CommRing R'] [CommRing Q] [CommRing Q'] [CommRing B] {δ : W.GaussianFiltrationData v M R} {δ' : W.GaussianFiltrationData v M R'}
  {δ₁ : W.GaussianFiltrationData v M Q} {η : R →+* Q} {η' : R' →+* Q} {S S' : Subring W.F} {i i' : Fin (C.r 3)} {j j' : Fin W.n}

abbrev IsCompatibleRestriction (δ₁ : W.GaussianFiltrationData v M Q) (δ' : W.GaussianFiltrationData v M R') (η' : R' →+* Q) : Prop :=
  W.S δ'.j ≤ δ₁.S ∧ ∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b
theorem down2 (c : IsCompatibleRestriction δ₁ δ' η') {x} (t : δ₁.FieldInequalityAt x y) : W.CoordinateFamily y ((flattenMatrix v (x.comp η')).comp δ'.φ) := fun a =>
  (congrArg (flattenMatrix v x) (c.2 a ⟨a, c.1 a.2⟩ rfl)).symm ▸ t ⟨a, c.1 a.2⟩
variable (A : W.FieldOfDefinition H N)
def hAtZero3 (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.ratio_mem_baseChart l⟩
def hK6 (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.integer_mem_baseChart
theorem paired_row_product_of_base_input : hAtZero3 A j (W.i j) = 1 := Subtype.ext (div_self (A.exists_ev_ne_zero j))
include A
theorem intervalProjection2 (etale_coordinate_ring_properties : EtaleCoordinateProperties) (δ : W.GaussianFiltrationData v M R) : δ.φ.Etale := ((etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 δ.j).1).2.2.2.1 R δ.φ).1.1 δ.inducedMap.1
theorem family_of_sup_compatible (l : W.S j ≤ S) (e : S' = S ⊔ W.S j') {ε : S' →+* ℂ} (t : ∀ a : S', a.1 ∈ S → W.consistentBlockSum y a (ε a)) : W.CoordinateFamily y ε := fun a => by
  have m := l (A.generator_mem_baseChart j')
  have n := A.generator_action_ne_zero (j' := j') absoluteHeight_self (A.exists_ev_ne_zero j)
  obtain rfl := e.trans (A.sup_baseChart_eq_away l j')
  obtain ⟨k, u⟩ := a.2
  let h : awaySubring S _ m := ⟨_, le_awaySubring m m⟩
  have z := pow_ne_zero k ((IsUnit.of_mul_eq_one (a := h) ⟨_, inv_mem_awaySubring m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.isBetweenAt_of_affine (t (h ^ k * a) u) ((t h m).pow k) z
  rwa [map_mul, map_pow, mul_div_cancel_left₀ _ z, show (h ^ k * a).1 / h.1 ^ k = a from mul_div_cancel_left₀ _ (pow_ne_zero k n)] at this
theorem lieCenter [IsLocalRing B] (χ : S →+* B) (h : ∀ a : S, IsUnit (χ a) → a.1⁻¹ ∈ S) (k : ∀ a, W.κ a ∈ S) (w : ∀ l, W.f i l ∈ S)
    (n : W.ζ 1 i ≠ 0) (u : IsUnit (N : B)) {T} (m : T ∈ C.𝒯 3) (t : ∀ l ∈ T, IsUnit (χ ⟨_, w l⟩)) : ∃ j, W.S j ≤ S := by
  obtain ⟨a, b, c, e⟩ := A.cast_val_of_dvd T m i n
  have := congrArg χ (Subtype.ext (by simpa [eval₂_mul] using e) : (N : S) ^ a * (∏ l ∈ T, ⟨_, w l⟩) ^ b =
    ∑ j, ⟨_, eval_mem_of_coeffs_mem k w (c j)⟩ * ⟨_, eval_mem_of_coeffs_mem k w (W.U j)⟩)
  simp only [map_mul, map_pow, map_prod, map_sum, map_natCast] at this
  obtain ⟨j, -, q⟩ := IsLocalRing.exists_of_isUnit_sum (this ▸ (u.pow a).mul ((IsUnit.prod_iff.2 t).pow b))
  exact ⟨j, A.pullSubring_one.ge.trans (A.pullSubring_le_of_inverses absoluteHeight_self n k (h N ((map_natCast χ N).symm ▸ u)) w (h _ (isUnit_of_mul_isUnit_right q)))⟩
theorem killingMatrix2 (hp : p.Prime) (δ : W.GaussianFiltrationData v M R) {a : 𝓞 K} (h : v.V.valuation (a : K) < 1) : (p : R) ∣ δ.φ (hK6 A _ a) := by
  have := A.fin.1
  have : NumberField K := ⟨⟩
  obtain ⟨x, y, t⟩ := δ.pt
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.inducedMap.2.2
  refine mem_span_singleton.1 (((Ring.DimensionLEOne.maximalOfPrime (fun z => Nat.cast_ne_zero.2 hp.ne_zero (z.le (x := (p : 𝓞 K)) (by simp)))
    (Ideal.comap_isPrime (δ.φ.comp (hK6 A _)) (span {(p : R)}))).eq_of_le (Ideal.comap_ne_top _ (Ideal.comap_ne_top x
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top)) (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ?_))).ge (x := a) ?_)
  · exact (v.V.valuation_lt_one_iff _).2 (by simpa using v.lt)
  · exact (v.V.valuation_lt_one_iff _).2 ((congrArg _ ((t _).model_hom_ext_of_projection (A.consistentBlockSum_kappa t.mem_hom_iff_intertwines a))).trans_lt h)
variable [Fact p.Prime] {a b : GaussianRayAgreement v C s M} {ι : R →+* a.R} {ι' : R' →+* b.R}
omit A in
theorem up (torsion_bound_of_projection_inputs : UniversalLiftExists) (h : Has2 a δ ι) (f : R →+* B) (c : fiberTranslationCentralizer p B) : ∃! f' : a.R →+* B, f'.comp ι = f :=
  ((torsion_bound_of_projection_inputs p _ R _ Fact.out δ.inducedMap).2 a.R ι h.cp).2.2.2.2.1 B f c
omit A in
theorem pairsIntegrally_of_has (h : Has2 a δ ι) : DualCoordinates2 a.d (ι ∘ δ.φ ∘ (W.P δ.j).t) := fun i j => (congrArg _ (h.t j).1.symm).trans (a.dt i j)
variable (P : W.GoodPrimeData N v)
include P
theorem co (sat : ChartAdmissibilityStatement) (h : Has2 a δ ι) {f} (c : ThetaRatioCoordinates a i f) (l) : ι (δ.φ (hAtZero3 A _ l)) = ι (δ.φ (hAtZero3 A _ i)) * f l :=
  ((((sat _ _ _ _ W _ H N A p v P M R δ a ι h).2.2.1 _ fun _ => rfl).2 i f c l).symm.trans (mul_comm _ _))
theorem exists_common_chart_over_level2 (torsion_bound_of_projection_inputs : UniversalLiftExists) (hFlatRep : GramDeterminantAndGenerationBounds) (fb : RelativeScaledBasisBound) (mk : chartAlgebraExistence) (hAuxInput15 : chartMorphismUniqueness) (h : Has2 a δ ι) (h' : Has2 b δ' ι') (m : δ₁.IsTransition δ 1 η) (c : IsCompatibleRestriction δ₁ δ' η')
    {γ} (g : γ ∈ D.level2 3) {x} (t : δ₁.FieldInequalityAt x y) (t' : δ'.FieldInequalityAt (x.comp η') (act2 γ y)) {ι₁ : Q →+* Q'} (cp : tailComplementSum p ι₁) (hPrime24 : fiberTranslationCentralizer p B)
    {ζ : Q' →+* B} {ξ baseHom2} (z : (ζ.comp ι₁).comp η = RingHom.comp ξ ι) (z' : (ζ.comp ι₁).comp η' = RingHom.comp baseHom2 ι') :
    ∃ (c : GaussianRayAgreement v C s M) (e : Q' ≃+* c.R) (δ₂ : W.GaussianFiltrationData v M Q), Has2 c δ₂ (e.toRingHom.comp ι₁) ∧ δ₂.FieldInequalityAt x y ∧ ∃ θ θ' k k', Over c a θ k 1 ∧
      Over c b θ' k' (queryKey γ.1) ∧ (ζ.comp e.symm.toRingHom).comp θ = ξ ∧ (ζ.comp e.symm.toRingHom).comp θ' = baseHom2 := by
  have le := sup_le δ₁.hModLoc.le c.1
  obtain ⟨δ₂, m', t₂, k⟩ := (fb _ _ _ _ W _ H N A p v P M Q δ₁ M R' δ').2 1 _ η' x y (rationalAut_of_mem_congruenceSubgroup g) (by simp)
    ⟨fun _ ⟨u, q, e⟩ => c.1 ((A.congruence_fixes_baseChart g q).symm.trans e ▸ q), fun a b => ((hFlatRep _ _ _ _ W _ H N A _ _).2.1 γ g a b).imp (@le _) (@le _)⟩
    (fun a b e => c.2 a b ((A.congruence_fixes_baseChart g a.2).symm.trans e)) t ((mulVec_castInt_eq γ y).symm ▸ t')
  obtain ⟨d, e, h₂⟩ := mk _ _ _ _ W _ H N A p v P M Q δ₂ Q' ι₁ cp
  obtain ⟨⟨θ, q, -⟩, o⟩ := hAuxInput15 _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R δ a ι η h
  obtain ⟨⟨θ', q', -⟩, o'⟩ := hAuxInput15 _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R' δ' b ι' η' h'
  obtain ⟨u, o⟩ := (o θ q).1 _ (k _ _ _ _ _ m)
  obtain ⟨u', o'⟩ := (o' θ' q').1 _ m'
  exact ⟨d, e, δ₂, h₂, t₂, θ, θ', u, u', o, o', (up torsion_bound_of_projection_inputs h _ hPrime24).unique (by rw [RingHom.comp_assoc, q, ← RingHom.comp_assoc, hIdem4, z]) rfl,
    (up torsion_bound_of_projection_inputs h' _ hPrime24).unique (by rw [RingHom.comp_assoc, q', ← RingHom.comp_assoc, hIdem4, z']) rfl⟩
theorem exists_common_chart_over (torsion_bound_of_projection_inputs : UniversalLiftExists) (hFlatRep : GramDeterminantAndGenerationBounds) (fb : RelativeScaledBasisBound) (mk : chartAlgebraExistence) (hAuxInput15 : chartMorphismUniqueness) (h : Has2 a δ ι) (h' : Has2 b δ' ι') (m : δ₁.IsTransition δ 1 η) (c : IsCompatibleRestriction δ₁ δ' η')
    {x} (t : δ₁.FieldInequalityAt x y) (t' : δ'.FieldInequalityAt (x.comp η') y) (hPrime24 : fiberTranslationCentralizer p B) {ζ : Q →+* B} {ξ baseHom2} (z : ζ.comp η = RingHom.comp ξ ι)
    (z' : ζ.comp η' = RingHom.comp baseHom2 ι') : ∃ c ∈ W.chartAlgebraFamily v M, ∃ θ θ' k k' ζ', Over c a θ k 1 ∧ Over c b θ' k' 1 ∧
      RingHom.comp ζ' θ = ξ ∧ RingHom.comp ζ' θ' = baseHom2 := by
  obtain ⟨⟨Q', _, ι₁, cp⟩, k⟩ := torsion_bound_of_projection_inputs p _ Q _ Fact.out δ₁.inducedMap
  obtain ⟨ζ, rfl, -⟩ := (k Q' ι₁ cp).2.2.2.2.1 B ζ hPrime24
  obtain ⟨c, e, δ₂, h₂, -, θ, θ', k, k', o, o', q⟩ := exists_common_chart_over_level2 A P torsion_bound_of_projection_inputs hFlatRep fb mk hAuxInput15 h h' m c (one_mem _) t ((arithmeticAction_one_apply y).symm ▸ t') cp hPrime24 z z'
  exact ⟨c, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, cast_one2 ▸ o', q⟩
theorem exists_amalgamated_chart (fb : RelativeScaledBasisBound) (sat : ChartAdmissibilityStatement) (h : Has2 a δ ι) (h' : Has2 b δ' ι') {f f'} (c : ThetaRatioCoordinates a i f) (c' : ThetaRatioCoordinates b i' f') (hPrime24 : fiberTranslationCentralizer p B)
    (hQuotDomain : IsDomain (B ⧸ span {(p : B)})) {ξ : a.R →+* B} {baseHom2 : b.R →+* B} (e : ∀ l l', ξ (f l) * baseHom2 (f' l') = ξ (f l') * baseHom2 (f' l)) :
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.GaussianFiltrationData v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* B), δ₁.IsTransition δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ.comp ι ∧
        ζ.comp η' = baseHom2.comp ι' :=
  (fb _ _ _ _ W _ H N A p v P M R δ M R' δ').1 B _ _ _ ((Ideal.Quotient.isDomain_iff_prime _).1 hQuotDomain) (Ideal.mem_span_singleton_self _)
    (fun a u => by simpa [add_comm] using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ u) 1) hPrime24.toIsHausdorff
    fun l l' u w u' w' e1 e2 e3 hEq41 => by
      rw [(Subtype.ext e1 : u = hAtZero3 A _ l), (Subtype.ext e2 : w = hAtZero3 A _ l'), (Subtype.ext e3 : u' = hAtZero3 A _ l), (Subtype.ext hEq41 : w' = hAtZero3 A _ l'),
        ξ.comp_apply, ξ.comp_apply, baseHom2.comp_apply, baseHom2.comp_apply, co A P sat h c l, co A P sat h c l', co A P sat h' c' l,
        co A P sat h' c' l', map_mul, map_mul, map_mul, map_mul, mul_mul_mul_comm, e, mul_mul_mul_comm]
theorem exists_avoiding_lift_maximal (shiftDerivation : existsWeightZeroQuotient) (torsion_bound_of_projection_inputs : UniversalLiftExists) (approxClosure_isSystem : ConstantsOfCompletion) (pt : MixedArithmeticStatement) (hFlatRep : GramDeterminantAndGenerationBounds) (slotDegree : chartDataProperties) (fb : RelativeScaledBasisBound) (mk : chartAlgebraExistence) (hAuxInput15 : chartMorphismUniqueness) (sat : ChartAdmissibilityStatement) :
    hasCommonRefinementOfProportional (W.chartAlgebraFamily v) := by
  rintro M - a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f i' f' cf cf' B _ W₀ j ξ baseHom2 hPrime24 hQuotDomain hW pr hRank cr
  have hp : p.Prime := Fact.out
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, hInjective32, c, z, z'⟩ := exists_amalgamated_chart A P fb sat h h' cf cf' hPrime24 hQuotDomain cr
  obtain ⟨Q', _, ι₀, cp⟩ := (torsion_bound_of_projection_inputs p _ Q _ hp δ₁.inducedMap).1
  obtain ⟨c₁, e₁, h₁⟩ := mk _ _ _ _ W _ H N A p v P _ Q δ₁ Q' ι₀ cp
  generalize e₁.toRingHom.comp ι₀ = ι₁ at h₁
  have op := fun (R : Type) [CommRing R] (δ : W.GaussianFiltrationData v (3 * M) R) (a : GaussianRayAgreement v C s (3 * M)) ι (h : Has2 a δ ι) =>
    approxClosure_isSystem p v.V _ R _ hp v.lt P.pr.2.2.1 δ.inducedMap a.R B ι a.d W₀ j h.cp (pairsIntegrally_of_has h) hPrime24 hQuotDomain fun x r c0 => by
      obtain ⟨⟨δ₃, -, -, k⟩, k', -⟩ := slotDegree _ _ _ _ W _ H N A p v P _ R δ
      obtain ⟨y, t⟩ := ((slotDegree _ _ _ _ W _ H N A p v P _ R δ₃).2.1 (x.comp ι)).1 rfl
      obtain ⟨-, δ', -, t'⟩ := (k' (x.comp ι)).2 y ((k _ _).1 t)
      obtain ⟨a', e, h'⟩ := mk _ _ _ _ W _ H N A p v P _ R δ' a.R ι h.cp
      exact e.symm_apply_apply r ▸ hW a' ⟨R, _, δ', _, h'⟩ (x.comp e.symm.toRingHom) y _ (e r) ((h'.on _ _ _).2 ⟨by rwa [hIdem4], rfl⟩)
        fun i => derivation_vanishes_of_ground_relation shiftDerivation torsion_bound_of_projection_inputs hp δ.inducedMap h.cp (pairsIntegrally_of_has h) e.toRingHom a'.torsion_bound_of_projection_inputs c0 _
  obtain ⟨ζ, rfl, -⟩ := up torsion_bound_of_projection_inputs h₁ ζ hPrime24
  obtain ⟨x, hx⟩ := (op Q δ₁ c₁ ι₁ h₁).1 ζ
  have key : ∀ (R : Type) [CommRing R] (δ : W.GaussianFiltrationData v (3 * M) R) (a : GaussianRayAgreement v C s (3 * M)) ι, Has2 a δ ι → ∀ (η : R →+* Q) ξ,
      (ζ.comp ι₁).comp η = RingHom.comp ξ ι → constantsFactorThroughSubring a j ξ → ∃ y, δ.FieldInequalityAt ((x.comp ι₁).comp η) y := fun R _ δ a ι h η ξ z ⟨x₀, y₀, _, o, q⟩ => by
    obtain ⟨θ, t, -⟩ := up torsion_bound_of_projection_inputs h (ι₁.comp η) c₁.torsion_bound_of_projection_inputs
    obtain rfl : ζ.comp θ = ξ := (up torsion_bound_of_projection_inputs h _ hPrime24).unique ((congrArg ζ.comp t).trans z) rfl
    have := ((torsion_bound_of_projection_inputs p _ R _ hp δ.inducedMap).2 a.R ι h.cp).2.1
    have := x₀.charZero
    have E := (op R δ a ι h).2 x₀ (x.comp θ) fun r al w w' e e' => by
      obtain ⟨u, u1, huSpec⟩ := q r fun i => derivation_vanishes_algebraic _ al
      obtain ⟨u', v1, v2⟩ := hx (θ r) fun i => derivation_vanishes_of_ground_relation shiftDerivation torsion_bound_of_projection_inputs hp δ.inducedMap h.cp (pairsIntegrally_of_has h) θ c₁.torsion_bound_of_projection_inputs (fun i => derivation_vanishes_algebraic _ al) _
      rw [Subtype.ext (e.trans u1.symm), Subtype.ext (e'.trans v1.symm)]
      exact huSpec.symm.trans v2
    have o := ((h.on _ _ _).1 o).1
    exact ((pt _ _ _ _ W _ H N A δ.j).2.2 v.V _ δ.S _ δ.hModLoc).1 fun b c e => (congrArg Subtype.val ((E _ ((isAlgebraic_of_eq_algebraMap e).algHom
      (ι.comp δ.lam).toIntAlgHom)).trans (congrArg x (DFunLike.congr_fun t _)))).symm.trans ((o b).model_hom_ext_of_projection (e ▸ A.eval_apply2 o.mem_hom_iff_intertwines c))
  obtain ⟨y, t⟩ := key R δ a ι h η ξ z pr
  obtain ⟨y', t'⟩ := key R' δ' b ι' h' η' baseHom2 z' hRank
  replace t : δ₁.FieldInequalityAt (x.comp ι₁) y := family_of_sup_compatible A δ.hModLoc.le hInjective32 fun u k => (m.2.1 ⟨u, k⟩).elim fun _ e =>
    (congrArg (flattenMatrix v (x.comp ι₁)) (e.trans (congrArg δ₁.lam (Subtype.ext (A.action_one_apply2 u.1) : _ = u)))) ▸ t ⟨u, k⟩
  have c : IsCompatibleRestriction δ₁ δ' η' := ⟨le_sup_right.trans hInjective32.ge, c⟩
  obtain ⟨γ, g, rfl⟩ := (((pt _ _ _ _ W _ H N A δ'.j).2.1 _).2 y y' (down2 c t)).1 (t'.upper_companion δ'.hModLoc.le)
  obtain ⟨d, e, δ₂, h₂, t₂, θ, θ', k, k', o, o', q, q'⟩ := exists_common_chart_over_level2 A P torsion_bound_of_projection_inputs hFlatRep fb mk hAuxInput15 h h' m c g t t' h₁.cp hPrime24 z z'
  exact ⟨γ, g, d, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, o', q, q', x.comp e.symm.toRingHom, y, _, (h₂.on _ _ _).2 ⟨by rwa [hIdem4], rfl⟩,
    fun r c0 => hx _ fun i => derivation_vanishes_of_ground_relation shiftDerivation torsion_bound_of_projection_inputs hp δ₂.inducedMap h₂.cp (pairsIntegrally_of_has h₂) e.symm.toRingHom c₁.torsion_bound_of_projection_inputs c0 _⟩
omit A P

theorem slotLabels (shiftDerivation : existsWeightZeroQuotient) (etale_coordinate_ring_properties : EtaleCoordinateProperties) (torsion_bound_of_projection_inputs : UniversalLiftExists) (hElim2 : HenselianLifting) (approxClosure_isSystem : ConstantsOfCompletion) (pt : MixedArithmeticStatement) (hFlatRep : GramDeterminantAndGenerationBounds) (slotDegree : chartDataProperties) (fb : RelativeScaledBasisBound) (hProjection12 : exists_canonical_frobenius_evaluation) (mk : chartAlgebraExistence)
    (hAuxInput15 : chartMorphismUniqueness) (sat : ChartAdmissibilityStatement) : DiagonalAbsoluteValueEstimates := fun D C s K W _ H N A p _ v P 𝒢 ok => ⟨by
  rintro a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f f' cf cf' B _ ξ baseHom2 hPrime24 hQuotDomain e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, hInjective32, c, z, z'⟩ := exists_amalgamated_chart A P fb sat h h' cf cf' hPrime24 hQuotDomain (ξ := ξ) (baseHom2 := baseHom2) fun l l' => by rw [e, e, mul_comm]
  have c : IsCompatibleRestriction δ₁ δ' η' := ⟨le_sup_right.trans hInjective32.ge, c⟩
  obtain ⟨x, y, t⟩ := δ₁.pt
  obtain ⟨y', t'⟩ := ((slotDegree _ _ _ _ W _ H N A p v P _ R' δ').2.1 (x.comp η')).1 rfl
  obtain ⟨-, p2, hPt⟩ := pt _ _ _ _ W _ H N A δ'.j
  exact exists_common_chart_over A P torsion_bound_of_projection_inputs hFlatRep fb mk hAuxInput15 h h' m c t (((hPt _ _ _ _ δ'.hModLoc).2 y' y t').2 (((p2 _).2 y' y (t'.upper_companion δ'.hModLoc.le)).1 (down2 c t))) hPrime24 z z',
  exists_avoiding_lift_maximal A P shiftDerivation torsion_bound_of_projection_inputs approxClosure_isSystem pt hFlatRep slotDegree fb mk hAuxInput15 sat, by
  rintro M a ⟨R, _, δ, ι, h⟩ i f cf k _ _ _ ξ ⟨T, hT, ho⟩
  let β := algebraMap (PowerSeries k) (LaurentSeries k)
  let χ := (ξ.comp ι).comp δ.φ
  have p0 : (p : PowerSeries k) = 0 := by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero]
  have p1 : (p : LaurentSeries k) = 0 := by rw [← map_natCast β, p0, map_zero]
  have q : ∀ l, χ (hAtZero3 A _ l) = χ (hAtZero3 A _ i) * ξ (f l) := fun l => (congrArg ξ (co A P sat h cf l)).trans (map_mul _ _ _)
  have o := mul_ne_zero_iff.1 (((q _).symm.trans ((congrArg χ (paired_row_product_of_base_input A)).trans (map_one χ))).trans_ne one_ne_zero)
  obtain ⟨l₀, n₀, m₀⟩ := Set.exists_min_image {l | ξ (f l) ≠ 0} (fun l => (ξ (f l)).order) (Set.toFinite _) ⟨_, o.2⟩
  have hInj : Function.Injective β := IsFractionRing.injective _ _
  obtain ⟨Y, χ', hYProp, y2, hYSpec⟩ := sum_product_of_injective_placement χ β hInj
  have hFMem : ∀ l' l, ξ (f l') ≠ 0 → (ξ (f l) ≠ 0 → (ξ (f l')).order ≤ (ξ (f l)).order) → W.f l' l ∈ Y := fun l' l n u =>
    Set.mem_of_eq_of_mem (div_div_div_cancel_right₀ (A.exists_ev_ne_zero _) _ _).symm (y2 (hAtZero3 A _ l) (hAtZero3 A _ l') ((q l').trans_ne (mul_ne_zero o.1 n)) (by
      rw [q l, q l', mul_div_mul_left _ _ o.1]; exact div_mem_powerSeries_of_order_le n u))
  have hZetaNe : ∀ l, ξ (f l) ≠ 0 → W.ζ 1 l ≠ 0 := fun l n z => mul_ne_zero o.1 n (by
    rw [← q, show hAtZero3 A _ l = 0 from Subtype.ext (div_eq_zero_iff.2 (.inl z)), map_zero])
  obtain ⟨j', le⟩ := lieCenter A χ' hYProp (fun c => div_one (W.κ c) ▸ y2 (hK6 A _ c) 1 (by simp) (by
      rw [map_one, div_one]
      exact (IsIntegrallyClosed.isIntegral_iff (R := PowerSeries k)).1 (isIntegral_map_tower (χ.comp (hK6 A _)) (RingOfIntegers.isIntegral c))))
    (fun l => hFMem l₀ l n₀ (m₀ l)) (hZetaNe _ n₀) (map_natCast (PowerSeries.C (R := k)) N ▸ (Ne.isUnit fun z =>
      P.pr.2.1 (((CharP.cast_eq_zero_iff k p N).1 z).mul_left 3)).map _) hT fun l m => (IsUnit.of_mul_eq_one
        ⟨_, hFMem l l₀ (ho l m).1 ((ho l m).2 l₀)⟩ (Subtype.ext ((f_mul_div_zeta (hZetaNe _ (ho l m).1) _).trans (div_self (hZetaNe _ n₀))))).map χ'
  obtain ⟨_, hMSpec, _, δs, -, hδ⟩ := (hProjection12 _ _ _ _ W _ H N A p v P).2.2 𝒢 ok M δ.hModLoc.exists_finite_valuation_conditions.1 δ.wittAdditionPullback
  obtain ⟨a', rfl, x, hx⟩ := hδ j' k (PowerSeries.constantCoeff.comp (χ'.comp (inclusion le))) fun b c e u => by
    obtain ⟨w, hw⟩ := killingMatrix2 A Fact.out δ u
    have := hYSpec (inclusion le b) 1 1 (hK6 A _ c) ((one_mul _).trans (e.trans (mul_one _).symm))
    rw [map_one, one_mul, show χ (hK6 A _ c) = _ from congrArg (ξ.comp ι) hw, map_mul, map_natCast, p1, zero_mul, zero_mul] at this
    exact (congrArg PowerSeries.constantCoeff ((map_eq_zero_iff β hInj).1 this)).trans (map_zero _)
  obtain ⟨x', e⟩ := (hElim2 _ _ _ (intervalProjection2 A etale_coordinate_ring_properties (δs a'))).2 k _ x (RingHom.ext fun b => (hx b).symm)
  replace e : ∀ b, x' ((δs a').φ b) = χ' (inclusion le b) := DFunLike.congr_fun e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, hInjective32, c, z, z'⟩ := (fb _ _ _ _ W _ H N A p v P M R δ M _ (δs a')).1 _ ⊥ (ξ.comp ι) (β.comp x') Ideal.isPrime_bot p1
    (fun a u => by simp [Ideal.mem_bot.1 u]) (fiberTranslationCentralizer_of_eq_zero p1).toIsHausdorff fun l l' u w u' w' e1 e2 e3 hEq41 => by
      rw [β.comp_apply, β.comp_apply, e, e]
      exact hYSpec _ _ u w (show u.1 * w'.1 = w.1 * u'.1 by rw [e1, e2, e3, hEq41]; unfold CompatibleTransport.f; ring)
  obtain ⟨x₁, y, t⟩ := δ₁.pt
  obtain ⟨-, δ', ⟨hDeltaFirst, -, hDeltaLast⟩, t'⟩ := ((slotDegree _ _ _ _ W _ H N A p v P _ _ (δs a')).2.1 (x₁.comp η')).2 y (down2 ⟨le_sup_right.trans hInjective32.ge, c⟩ t)
  obtain ⟨R', _, ι', cp⟩ := (torsion_bound_of_projection_inputs p _ _ _ Fact.out δ'.inducedMap).1
  obtain ⟨b, e', h'⟩ := mk _ _ _ _ W _ H N A p v P _ _ δ' R' ι' cp
  obtain ⟨ω, rfl, -⟩ := up torsion_bound_of_projection_inputs h' x' (fiberTranslationCentralizer_of_eq_zero p0)
  obtain ⟨d, hd, θ, θ', g, g', ζ', u⟩ := exists_common_chart_over A P torsion_bound_of_projection_inputs hFlatRep fb mk hAuxInput15 h h' m ⟨by rw [hDeltaFirst, hInjective32]; exact le_sup_right,
    fun a b n => (congrArg η' (hDeltaLast a)).trans (c _ b n)⟩ t t' (fiberTranslationCentralizer_of_eq_zero p1) z (baseHom2 := β.comp ω) z'
  exact ⟨b, ⟨_, _, δ', _, h'⟩, d, hd, θ, θ', g, g', ζ', ω, u⟩⟩

end PureShimura2.extendLie.ChartAmalgamation
