/- Reading edition
Relates integral subrings of universes to valuation rings and residue fields, transports
structure along compatible automorphisms, and shows invariant-polynomial values on étale
chart points are constant p-adic numbers.
-/

import P.PureShimura.P.PrimeUniverseBasicLemmas
import P.PureShimura.U.UniformPeriodIdealGeneration
import P.PureShimura.I.IntegralChartResidueLemmas
import P.PureShimura.P.PadicLimitsOfIntegralSymmetries

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura2.AdicBranch.IsAdStable
open Matrix MvPolynomial Filter IsLocalRing
open normProduct (IsBoundedIsogeny translateWitt GaussianRayAgreement GlobalChartModel Place2 GradedPairingData Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] (u : Upper p)

theorem weight_polynomial_matrix_bound : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
theorem pow_dvd_iff_norm_le {x : u.W} {n : ℕ} : (p : u.W) ^ n ∣ x ↔ u.v.ν x ≤ (p : ℝ)⁻¹ ^ n := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)) n
  have e : u.v.ν (p ^ n) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, u.v.hp.2]
  refine ⟨fun ⟨y, k⟩ => ?_, fun h => ⟨⟨x / p ^ n, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (pow_mem (natCast_mem _ p) n), by
    rwa [map_div₀, e, div_le_one p0]⟩⟩, Subtype.ext (mul_div_cancel₀ x.1 (pow_ne_zero n (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))).symm⟩⟩
  rw [show x.1 = p ^ n * y from congrArg Subtype.val k, map_mul, e]
  exact mul_le_of_le_one_right p0.le ((u.hW y).1 y.2).2
theorem isAdicComplete2 : IsAdicComplete (Ideal.span {(p : u.W)}) u.W := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg) (weight_polynomial_matrix_bound (p := p))
  simp only [composeLeft, pow_dvd_iff_norm_le, sub_zero, AddSubgroupClass.coe_sub]
  refine ⟨fun x h => Subtype.ext (u.v.ν.eq_zero.1 ((ge_of_tendsto' t h).antisymm (u.v.ν.nonneg _))), fun f h => ?_⟩
  obtain ⟨a, l, k⟩ := u.torsion_bound_of_projection_inputs (fun n => f n) (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.map_sub _ _).trans_le
    (h n.le_succ)) t)
  have b : ∀ n, u.v.ν (f n - a) ≤ (p : ℝ)⁻¹ ^ n := fun n => (ge_of_tendsto (l.const_add _) ((eventually_ge_atTop n).mono fun m e =>
    (u.v.ν.sub_le _ (f m) a).trans (add_le_add (h e) le_rfl))).trans_eq (add_zero _)
  refine ⟨⟨a, (u.hW a).2 ⟨k fun i => ((u.hW _).1 (f i).2).1, ?_⟩⟩, b⟩
  rw [← sub_add_cancel a (f 0)]
  exact (u.v.add7 _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le ((b 0).trans_eq (pow_zero _))) ((u.hW _).1 (f 0).2).2)
theorem hWidthBound {x : u.W} : (p : u.W) ∣ x ↔ u.v.ν x < 1 := by
  rw [← pow_one (p : u.W), pow_dvd_iff_norm_le, pow_one]
  exact ⟨fun h => h.trans_lt weight_polynomial_matrix_bound, u.exists_poly_derivation_extends.1 _ ((u.hW x).1 x.2).1⟩
def padicIntToRing : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict u.W fun a =>
  (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le a.2⟩
variable {u} {u' : Upper p} {w : Place2 p}
def hIndepV (e : ValuationCompatible u w) : u.W →+* w.V := u.W.subtype.codRestrict w.V fun a => (e _).2 ((u.hW _).1 a.2).2
theorem residue_quotient_equiv (e : ValuationCompatible u w) : Nonempty ((u.W ⧸ Ideal.span {(p : u.W)}) ≃+* ResidueField w.V) := by
  refine ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => ?_)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (residue w.V).comp (hIndepV e)) fun r => ?_)⟩
  · exact Ideal.mem_span_singleton.trans ((hWidthBound u).trans ((A.valuation_lt_one_iff e).symm.trans (residue_eq_zero_iff10 (hIndepV e x))))
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨b, m, l⟩ := u.exists_poly_derivation_extends.2 a ((e _).1 a.2)
    have t : b ∈ u.W := (u.hW b).2 ⟨m, (e _).1 (by simpa using sub_mem a.2 ((e _).2 l.le))⟩
    exact ⟨⟨b, t⟩, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((residue_eq_zero_iff10 (a - hIndepV e ⟨b, t⟩)).1 ((A.valuation_lt_one_iff e).2 l)))).symm⟩
def integralRingEquiv {τ : IsIntegralAutomorph} (h : EquivariantBasisChanges u u' τ) : u.W ≃+* u'.W := τ.restrict u.W u'.W fun x => by rw [u.hW, u'.hW, h.1, h.2]
theorem galois_element_compatible {σ : IsIntegralAutomorph} (h : σ ∈ u.G ∅) : EquivariantBasisChanges u u σ :=
  ⟨h.1, fun a => ⟨fun m => σ.injective (h.2.1 _ m) ▸ m, fun m => (h.2.1 a m).symm ▸ m⟩⟩
def AgreeOnAlgebraic (u u' : Upper p) : Prop := ∀ b, IsAlgebraic ℚ (u.j b) → u'.j b = u.j b
variable {D : Datum2} {C : D.ThetaFamilyData}
theorem hCeil (fn : GaloisTransportOfHomomorphisms) {d α τ y y₁ y₂} {a a' : SquareMatrix D.n ℤ_[p]} (hk : IsBoundedIsogeny D D d α) (i : InvarianceCondition D α) (m : CombinedMaskIndex C τ y y₁ a)
    (m' : CombinedMaskIndex C τ (translateWitt α y) y₂ a') (un : IsUnit (cartan_form_lie_y a)) (k : InvarianceCondition D (cartan_form_lie_y a)) (k' : InvarianceCondition D (cartan_form_lie_y a')) :
    ∃ β, IsBoundedIsogeny D D d β ∧ InvarianceCondition D β ∧ y₂ = translateWitt β y₁ := by
  obtain ⟨d0, h, α', h', e, -, den⟩ := hk
  obtain ⟨v, m, c⟩ := m
  obtain ⟨v', m', c'⟩ := m'
  obtain ⟨β, b, ⟨n, A, B, n0, l1, hExists20, l⟩, q⟩ := fn D D C C τ α y y₁ y₂ v v' h m m'
  have t : α'.map (Rat.cast : ℚ → ℝ) *ᵥ translateWitt α y = y := by
    rw [translateWitt, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  obtain ⟨β', b', ⟨n', A', B', hFirstProp, hSecondProp, hThirdProp, l'⟩, -⟩ := fn D D C C τ α' _ y₂ y₁ v' v h' m' (t.symm ▸ m)
  have r := padic_limit_intertwines_rational n0 l1 hExists20 l c c'
  have r' := padic_limit_intertwines_rational hFirstProp hSecondProp hThirdProp l' c' c
  have o : β' * β = 1 := Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective (un.mul_right_cancel (by
    show (β' * β).map _ * a.map _ = (1 : SquareMatrix D.n ℚ).map _ * a.map _
    rw [Matrix.map_mul, mul_assoc, ← r, ← mul_assoc, ← r', mul_assoc, ← Matrix.map_mul, e,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]))
  obtain ⟨I, -, hI⟩ := C.inv _ _ _ _ m
  obtain ⟨I', -, hI'⟩ := C.inv _ _ _ _ m'
  exact ⟨β, ⟨d0, b, β', b', o, mul_eq_one_comm.1 o, fun i j => ⟨den_eq_one_of_congr_conj n0 l1 hExists20 (l n n0) (hI n n0) (fun i j => (den i j).1) i j,
    den_eq_one_of_congr_conj hFirstProp hSecondProp hThirdProp (l' n' hFirstProp) (hI' n' hFirstProp) (fun i j => (den j i).2) j i⟩⟩,
    fun Q hQ => Support2.main_theorem8 un (k Q hQ) (k' Q hQ) (i Q hQ) r, q⟩
variable (C) (S : Upper p → (IsIntegralAutomorph → SquareMatrix D.n ℤ_[p]) → SquareMatrix D.n ℂ) (Q : MvPolynomial (Fin D.n) ℚ)
structure KernelTestBounds (z : ℂ) : Prop where
  al : IsAlgebraic ℚ z
  algRoot : ∀ F : Subfield ℂ, z ∈ F → C.ζ 3 ∈ F
  realSquareMatrix : ∀ (τ : IsIntegralAutomorph) y y' v, τ z = z → C.GaloisCompatibleData τ y y' v → ∃ a : SquareMatrix D.n ℤ_[p], CombinedMaskIndex C τ y y' a ∧ IsUnit (cartan_form_lie_y a) ∧ InvarianceCondition D (cartan_form_lie_y a)
  ex : ∀ (u : Upper p) y, HasRatioCoordsIn C u.K y → ∃! θ, Val C S u y θ
  m1 : ∀ (u u' : Upper p) τ y y' θ θ' (a : SquareMatrix D.n ℤ_[p]), EquivariantBasisChanges u u' τ → CombinedMaskIndex C τ y y' a → InvarianceCondition D (cartan_form_lie_y a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)
  rho_inv_mul_rho : ∀ (u : Upper p) j α y θ θ', IsBoundedIsogeny D D (p ^ j) α → InvarianceCondition D α → Val C S u y θ → Val C S u (translateWitt α y) θ' → aeval θ' Q = aeval θ Q
  base_ad_cube_mul_vec : ∀ (u : Upper p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
  horizontalPoints : ∀ (u : Upper p) a, ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧ (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)
def IsInvariantValue (u : Upper p) (v : Fin (C.r 3) → ℂ) (q : ℂ) : Prop := ∃ y θ, CoordinateFamily C y v ∧ Val C S u y θ ∧ q = aeval θ Q
variable {C S Q} {z : ℂ}
theorem KernelTestBounds.pm (X : KernelTestBounds C S Q z) {τ : IsIntegralAutomorph} (h : τ z = z) {y y' v v'} (a : CoordinateFamily C y v) (a' : CoordinateFamily C y' v') (e : ∀ j, τ (v j) = v' j) :
    ∃ a : SquareMatrix D.n ℤ_[p], CombinedMaskIndex C τ y y' a ∧ IsUnit (cartan_form_lie_y a) ∧ InvarianceCondition D (cartan_form_lie_y a) :=
  (a.exists_matching_of_wittFamily a' (X.algRoot (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h) e).elim fun v => X.realSquareMatrix τ y y' v h
theorem KernelTestBounds.modularAction (X : KernelTestBounds C S Q z) {τ : IsIntegralAutomorph} (i : EquivariantBasisChanges u u' τ) (h : τ z = z) {v v' q q'} (e : ∀ j, τ (v j) = v' j) (a : IsInvariantValue C S Q u v q)
    (a' : IsInvariantValue C S Q u' v' q') : q' = τ q := by
  obtain ⟨y, θ, a, b, rfl⟩ := a
  obtain ⟨y', θ', a', b', rfl⟩ := a'
  obtain ⟨g, m, -, k⟩ := X.pm h a a' e
  exact X.m1 u u' τ y y' θ θ' g i m k b b'
theorem KernelTestBounds.val (X : KernelTestBounds C S Q z) (h : z ∈ u.K) {y v} (a : CoordinateFamily C y v) (e : ∀ j, v j ∈ u.K) : ∃ θ, Val C S u y θ :=
  (X.ex u y ⟨a.1, X.algRoot _ h, fun i j => by
    have := a.isBetweenAt_of_affine j i
    rw [thetaRatio] at this
    rw [this]; exact div_mem (e i) (e j)⟩).exists
variable {s : GradedPairingData} {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (GlobalChartModel C s K N)} {𝔱 : RationalSubspace D.n} {𝒜 : Set (GaussianRayAgreement w C s 3)}
  (A : HasBoundedFrameCover 𝒢 𝔱 𝒜) (scale2 : ValuationCompatible u w) (hK : ∀ a ∈ K, a ∈ u.j.range) {b : GaussianRayAgreement w C s 3} (hb : b ∈ 𝒜) {g : GlobalChartModel C s K N} {ι : g.R →+* b.R}
  (hReindex9 : LiftsSolutions b g ι)
include A scale2 hK hb hReindex9
theorem HasBoundedFrameCover.periodPoints2 (hAgrees : AgreeOnAlgebraic u u') (x : b.R →+* u'.W) : ∃ y E, g.On2 (u'.W.subtype.comp (x.comp ι)) y E := (g.all _).2 fun a => by
  obtain ⟨β, e⟩ := hK _ (a : K).2
  have v : ∀ ξ : b.R →+* w.V, (ξ (ι (g.o a)) : ℂ) = u.j β := fun ξ => by
    obtain ⟨y, E, o⟩ := A.all b hb ξ
    exact ((g.all _).1 ⟨y, hReindex9 ξ y E o⟩ a).trans e.symm
  haveI := A.dom b hb
  obtain ⟨ξ, -⟩ := A.growthBound_scale hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (modP_eq_zero_iff.2 h))
  let α : ℤ_[p] := ⟨β, (u.hj β).2.symm.trans_le ((congrArg u.v.ν (v ξ)).symm.trans_le ((scale2 _).1 (ξ _).2))⟩
  have := map_eq_of_appr_dvd (isAdicComplete2 u') (padicIntToRing u') (α := α) (r := ι (g.o a)) (fun n => A.pow_dvd_of_all_points hb n fun ξ => by
    have t := map_dvd ((hIndepV scale2).comp (padicIntToRing u)) (Ideal.mem_span_singleton.1 (α.appr_spec n))
    rw [map_pow, map_natCast, map_sub, map_natCast, dvd_sub_comm] at t
    rwa [map_sub, map_natCast, show ξ (ι (g.o a)) = (hIndepV scale2).comp (padicIntToRing u) α from Subtype.ext (v ξ)]) x
  have al : IsAlgebraic ℚ ((a : K) : ℂ) := ((a.isIntegral_coe.tower_top (A := ℚ)).isAlgebraic).algHom K.val
  exact (congrArg Subtype.val this).trans ((hAgrees β (e.symm ▸ al)).trans e)
variable (aut : Siegel2.F.domainAutomorphismProperties) (etale_reduction_holds : etaleLiftingProperty) (fn : GaloisTransportOfHomomorphisms) {α : ℤ_[p]} (X : KernelTestBounds C S Q (u.j α)) {φ : b.R →+* b.R} {δ : SquareMatrix D.n ℚ} {n : ℕ}
  (ignoreExtra : Lift b φ) (hk : IsBoundedIsogeny D D (p ^ n) δ) (deltaRoot : InvarianceCondition D δ)
  (hAction10 : ∀ x y E, b.On2 x y E → ∃ γ ∈ D.level2 3, ∃ E', b.On2 (x.comp φ) (translateWitt δ (act2 γ y)) E')
include aut etale_reduction_holds fn X hk deltaRoot hAction10
omit hK in
theorem HasBoundedFrameCover.hec (hAgrees : AgreeOnAlgebraic u u') (x : b.R →+* u'.W) (hDvdReflect : ∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) {q q'}
    (a : IsInvariantValue C S Q u' (fun l => x (ι (g.f l))) q) (a' : IsInvariantValue C S Q u' (fun l => x (φ (ι (g.f l)))) q') : q' = q := by
  obtain ⟨y, θ, a, v, rfl⟩ := a
  obtain ⟨y', θ', a', v', rfl⟩ := a'
  haveI := A.dom b hb
  haveI := PureShimura2.MainAssembly2.G.isDVR_coefficient_ring u
  obtain ⟨l1, hExists20⟩ := etale_reduction_holds p u w scale2 _ b.R b.t ⟨b.eq_one_of_pow_eq_one_of_reduction, b.torsion_bound_of_projection_inputs⟩ (A.dom b hb) b.intervalProjection2
  obtain ⟨ξ, -⟩ := A.growthBound_scale hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (modP_eq_zero_iff.2 h))
  obtain ⟨ξ, m, -⟩ := l1 ((residue w.V).comp ξ)
  obtain ⟨F, -, hF⟩ := hExists20 ((w.V.subtype.comp ξ).codRestrict u.W fun r => (u.hW _).2 ⟨m r, (scale2 _).1 (ξ r).2⟩)
  obtain ⟨r₀, h₀⟩ := exists_limit_of_appr b.torsion_bound_of_projection_inputs α
  let r : Option (Fin (C.r 3) ⊕ Fin (C.r 3)) → b.R := fun o => o.elim r₀ (Sum.elim (fun l => ι (g.f l)) fun l => φ (ι (g.f l)))
  obtain ⟨ξ, h⟩ := exists_hom_nonvanishing ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (PureShimura2.MainAssembly2.G.p_irreducible_and_associated_pow u).1) (isAdicComplete2 u) (padicIntToRing u)
    (fun _ _ e => Subtype.ext (u.j.injective (congrArg Subtype.val e))) b.torsion_bound_of_projection_inputs F hF fun P : MvPolynomial _ ℤ => aeval r P
  obtain ⟨τ, t⟩ := exists_aut_matching_generic_point (fun L c => (aut L c).1) r (u.W.subtype.comp ξ) (u'.W.subtype.comp x) (fun P e => h P (Subtype.ext e))
    (Subtype.val_injective.comp ((injective_iff_map_eq_zero x).2 fun r e => by_contra fun n => by
      obtain ⟨k, r', rfl, d⟩ := branchSelector b.torsion_bound_of_projection_inputs n
      rw [map_mul, map_pow, map_natCast, mul_eq_zero, or_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at e
      exact d (hDvdReflect _ (e.symm ▸ dvd_zero _))))
  have hTauFix : τ (u.j α) = u.j α := (congrArg (fun a : u.W => τ a) (map_eq_of_appr_dvd (isAdicComplete2 u) (padicIntToRing u) h₀ ξ)).symm.trans ((t none).trans
    ((congrArg Subtype.val (map_eq_of_appr_dvd (isAdicComplete2 u') (padicIntToRing u') h₀ x)).trans (hAgrees _ X.al)))
  obtain ⟨y₀, E, o⟩ := A.all b hb ((hIndepV scale2).comp ξ)
  obtain ⟨γ, hγ, E', o'⟩ := hAction10 _ _ _ o
  obtain ⟨c, m, un, k⟩ := X.pm hTauFix ((hCompact2 hReindex9.projective_chart_result_of_embedding o).act2 hγ) a fun l => t (some (.inl l))
  obtain ⟨c', m', -, k'⟩ := X.pm hTauFix (hCompact2 hReindex9.projective_chart_result_of_embedding o') a' fun l => t (some (.inr l))
  obtain ⟨β, h1, h2, rfl⟩ := hCeil fn hk deltaRoot m m' un k k'
  exact X.rho_inv_mul_rho u' n β y θ θ' h1 h2 v v'
include ignoreExtra
theorem HasBoundedFrameCover.eq_const_and_fixed_of_continuous (hAgrees : AgreeOnAlgebraic u u') (x₀ : b.R →+* u'.W) (hDvdReflect : ∀ r, (p : u'.W) ∣ x₀ r → (p : b.R) ∣ r) : ∃ q : ℚ_[p],
    ∀ x : b.R →+* u'.W, (∀ f, (p : u'.W) ∣ x f - x₀ f) → ∀ q', IsInvariantValue C S Q u' (fun l => x (ι (g.f l))) q' ↔ q' = u'.j q := by
  have hJEq : u'.j α = u.j α := hAgrees _ X.al
  have hJMem : u.j α ∈ u'.K := hJEq ▸ (u'.hj _).1
  have hExistsQ : ∀ x : b.R →+* u'.W, ∃ q, IsInvariantValue C S Q u' (fun l => x (ι (g.f l))) q := fun x => by
    obtain ⟨y, E, o⟩ := A.periodPoints2 scale2 hK hb hReindex9 hAgrees x
    obtain ⟨θ, v⟩ := X.val hJMem (wittFamily_of_on o) fun j => ((u'.hW _).1 (x _).2).1
    exact ⟨_, y, θ, wittFamily_of_on o, v, rfl⟩
  have one : ∀ x : b.R →+* u'.W, (x (ι (g.f g.i)) : ℂ) = 1 := fun x => by
    obtain ⟨y, E, o⟩ := A.periodPoints2 scale2 hK hb hReindex9 hAgrees x
    exact ((chart_point_properties o).2.2 _).trans (div_self (chart_point_properties o).2.1)
  choose a ha using hExistsQ
  have hSigmaV : EquivariantBasisChanges u' u' u'.v.σ := ⟨fun a => (u'.v.fr a).1, u'.hTransfer5⟩
  have hSigmaFix : u'.v.σ (u.j α) = u.j α := hJEq ▸ AdicBranch.A.isometry_maps_padic_embedding u' u' u'.v.σ.toRingHom hSigmaV.1 _
  obtain ⟨c1, c2⟩ := IsAdStable.eq_const_and_fixed_of_continuous (isAdicComplete2 u') (integralRingEquiv hSigmaV) (fun a => (hWidthBound u').2 ((u'.v.fr a).2 ((u'.hW _).1 a.2).2)) φ
    (fun f => Ideal.mem_span_singleton.1 (ignoreExtra f)) u'.v.ν u'.v.σ hSigmaV.1 a x₀ (fun x h => (X.modularAction hSigmaV hSigmaFix
      (fun l => congrArg Subtype.val ((integralRingEquiv hSigmaV).apply_symm_apply (x (φ (ι (g.f l))))))
      (ha (((integralRingEquiv hSigmaV).symm.toRingHom.comp x).comp φ)) (ha (x.comp φ))).symm.trans
      (A.hec scale2 hb hReindex9 aut etale_reduction_holds fn X hk deltaRoot hAction10 hAgrees x (fun r d => hDvdReflect r (by simpa using d.sub (h r))) (ha x) (ha (x.comp φ))))
    fun x η h => by
      obtain ⟨y, θ, pt, v, e⟩ := ha x
      obtain ⟨ε, e0, H⟩ := X.base_ad_cube_mul_vec u' y θ g.i η v (fun n => by simpa [thetaRatio, n, one] using pt.isBetweenAt_of_affine g.i g.i) h
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (weight_polynomial_matrix_bound (p := p))
      refine ⟨N, fun x' d => ?_⟩
      obtain ⟨y', θ', hYSpec, v', e'⟩ := ha x'
      rw [e, e']
      refine H y' θ' v' fun j => ?_
      have t := pt.isBetweenAt_of_affine g.i j
      have t' := hYSpec.isBetweenAt_of_affine g.i j
      simp only [thetaRatio, one, div_one] at t t'
      rw [t, t']
      exact ((pow_dvd_iff_norm_le u').1 (d _)).trans_lt hN
  obtain ⟨q, hq⟩ := (X.horizontalPoints u' _).2 ((X.horizontalPoints u' _).1 fun σ h => (X.modularAction (galois_element_compatible h) (h.2.1 _ hJMem)
    (fun l => h.2.1 _ ((u'.hW _).1 (x₀ _).2).1) (ha x₀) (ha x₀)).symm) c2
  refine ⟨q, fun x h q' => ?_⟩
  rw [hq, ← c1 x h]
  exact ⟨X.modularAction (τ := RingEquiv.refl ℂ) ⟨fun _ => rfl, fun _ => Iff.rfl⟩ rfl (fun _ => rfl) (ha x), fun e => e ▸ ha x⟩
theorem HasBoundedFrameCover.wittVariables (specialization_lifts_to_automorphism_holds : specializationLiftsToAutomorphism) (e : PowerSeries u.W →+* ℂ) : ∃ q : ℚ_[p], ∀ (u' : Upper p) s' (x : b.R →+* u'.W) q', ReductionCompatible2 u e u' s' →
    AgreeOnAlgebraic u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → IsInvariantValue C S Q u' (fun l => x (ι (g.f l))) q' → q' = u'.j q := by
  by_cases h : ∃ (u₁ : Upper p) (s₁ : ℂ →+* ℂ) (x₁ : b.R →+* u₁.W), ReductionCompatible2 u e u₁ s₁ ∧ AgreeOnAlgebraic u u₁ ∧ ∀ r, (p : u₁.W) ∣ x₁ r → (p : b.R) ∣ r
  swap
  · exact ⟨0, fun u' s' x _ a b c => absurd ⟨u', s', x, a, b, c⟩ h⟩
  obtain ⟨u₁, s₁, x₁, g₁, a₁, i₁⟩ := h
  obtain ⟨q, hq⟩ := A.eq_const_and_fixed_of_continuous scale2 hK hb hReindex9 aut etale_reduction_holds fn X ignoreExtra hk deltaRoot hAction10 a₁ x₁ i₁
  refine ⟨q, fun sFirst s₂ x₂ q' g₂ a₂ i₂ v => ?_⟩
  obtain ⟨_, intervalProjection2, -⟩ := b.intervalProjection2
  obtain ⟨m, t, ht⟩ := exists_separating_generators intervalProjection2
  choose r hr using fun i => Ideal.Quotient.mk_surjective (t i)
  have key : ∀ (u' : Upper p) (x : b.R →+* u'.W), (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → ∀ h : MvPolynomial (Fin m) ℤ,
      u'.v.ν (aeval (fun i => (x (r i) : ℂ)) h) < 1 ↔ (p : b.R) ∣ aeval r h := fun u' x i h => by
    rw [← show ((x (aeval r h) : u'.W) : ℂ) = aeval (fun i => (x (r i) : ℂ)) h from map_aeval_intPolynomial (u'.W.subtype.comp x) r h, ← hWidthBound]
    exact ⟨i _, fun d => by simpa only [map_natCast] using map_dvd x d⟩
  obtain ⟨τ, iso, c⟩ := specialization_lifts_to_automorphism_holds p u e sFirst u₁ s₂ s₁ (Fin m) (fun i => x₂ (r i)) (fun i => x₁ (r i)) g₂ g₁
    (fun i => ⟨((sFirst.hW _).1 (x₂ _).2).2, ((u₁.hW _).1 (x₁ _).2).2⟩) fun h => (key sFirst x₂ i₂ h).trans (key u₁ x₁ i₁ h).symm
  let x := (integralRingEquiv iso).toRingHom.comp x₂
  have cg : modPMap p x = modPMap p x₁ := ht _ _ _ fun i => by
    rw [← hr i]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((hWidthBound u₁ (x := x (r i) - x₁ (r i))).2 (c i)))
  have hIsoAction := AdicBranch.A.isometry_maps_padic_embedding sFirst u₁ τ.toRingHom iso.1
  have := X.modularAction iso ((congrArg τ (a₂ _ X.al)).symm.trans ((hIsoAction _).trans (a₁ _ X.al))) (fun _ => rfl) v
    ((hq x (fun f => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun cg (modP p _ f)))) _).2 rfl)
  exact τ.injective (this.symm.trans (hIsoAction q).symm)

end PureShimura2.AdicBranch.IsAdStable
