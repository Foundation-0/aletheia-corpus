/- Reading edition
Relates algebraic power series to algebraic coefficients fixed by automorphisms, builds
valuations detecting reduction of series images, and derives that algebraic points yield
étale local charts.
-/

import P.PureShimura.C.CommutingEndomorphismsAndReductions
import P.PureShimura.P.PowerSeriesRelationsModP

set_option autoImplicit false
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T PureShimura2.ModPFrobenius MvPowerSeries
variable {σ : Type} {V : ValuationSubring ℂ} {p : ℕ}

local instance {k : Type} [Field k] : IsDomain (MvPowerSeries σ k) := NoZeroDivisors.to_isDomain _
abbrev intAdjoinVariables (σ : Type) := Algebra.adjoin ℤ (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ ℂ))
theorem map_injective10 {O k : Type} [CommRing O] [CommRing k] {j : O →+* k} (i : Function.Injective j) : Function.Injective (map (σ := σ) j) :=
  fun _ _ q => MvPowerSeries.ext fun m => i (congrArg (coeff m) q)
theorem algebraic_series_coeffs_fixed (idealUnit : Siegel2.F.GaloisTransitivity) {φ : MvPowerSeries σ ℂ} (h : IsAlgebraic (intAdjoinVariables σ) φ) : (∀ a, IsAlgebraic ℚ (coeff a φ)) ∧
    ∃ s : Finset ℂ, ∀ g : ℂ ≃+* ℂ, (∀ a ∈ s, IsAlgebraic ℚ a → g a = a) → ∀ a, g (coeff a φ) = coeff a φ := by
  classical
  obtain ⟨P, p0, e⟩ := h
  have hMapRoot : ∀ g : ℂ ≃+* ℂ, map g.toRingHom φ ∈ P.rootSet (MvPowerSeries σ ℂ) := fun g => by
    have c : ∀ a ∈ intAdjoinVariables σ, map g.toRingHom a = a := fun a q => by
      induction q using Algebra.adjoin_induction with
      | mem a q => obtain ⟨i, rfl⟩ := q; exact map_X _ i
      | algebraMap n => simp
      | add a b _ _ i j => rw [map_add, i, j]
      | mul a b _ _ i j => rw [map_mul, i, j]
    refine Polynomial.mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0, ?_⟩
    have := congrArg (map g.toRingHom) e
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, show (map g.toRingHom).comp (algebraMap (intAdjoinVariables σ) _) = algebraMap (intAdjoinVariables σ) _ from
      RingHom.ext fun a => c a a.2] at this
  have hRootFinite := P.rootSet_finite (MvPowerSeries σ ℂ)
  have al : ∀ a, IsAlgebraic ℚ (coeff a φ) := fun a => isAlgebraic_of_countable_orbit2 idealUnit (hRootFinite.image (coeff a)).countable fun g _ => ⟨_, hMapRoot g, coeff_map _ a φ⟩
  choose d hd using fun ψ : MvPowerSeries σ ℂ => show ∃ d, coeff d ψ = coeff d φ → ψ = φ by
    by_contra! c; exact (c 0).2 (MvPowerSeries.ext fun d => (c d).1)
  exact ⟨al, hRootFinite.toFinset.image fun ψ => coeff (d ψ) φ, fun g f a => (coeff_map g.toRingHom a φ).symm.trans (congrArg (coeff a)
    (hd _ ((coeff_map _ _ φ).trans (f _ (Finset.mem_image_of_mem (fun ψ => coeff (d ψ) φ) (hRootFinite.mem_toFinset.2 (hMapRoot g))) (al _)))))⟩
theorem evalRight (hp : p.Prime) (h : V.valuation p < 1) (k : IntermediateField ℚ ℂ) [NumberField k] : ∃ π ∈ k, π ≠ 0 ∧ V.valuation π < 1 ∧
    ∀ a, IsAlgebraic ℚ a → (∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a) → V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  obtain ⟨π, selectByKeyOrder, p0, p1, hπ⟩ := exists_uniformizer5 hp V h k
  refine ⟨π, selectByKeyOrder, p0, p1, fun a al f lt => not_lt.1 fun c => ?_⟩
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  obtain ⟨g, i, -, ne⟩ := Siegel2.ValuationGaloisDescent.exists_poly_derivation_extends k (Siegel2.ValuationGaloisDescent.isAut_of Siegel2.F.complex_extensions_and_independence) V hp.ne_zero h al fun b m e => by
    obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
    rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
    rw [← e, e', ← not_le] at c
    exact c (by simpa using zpow_le_zpow_right_of_le_one₀ z p1.le (show 1 ≤ t from lt))
  exact ne (f g i)
theorem eq_of_congruent_integral (idealUnit : Siegel2.F.GaloisTransitivity) (hp : p.Prime) (h : V.valuation p < 1) {R : Type} [CommRing R] [Algebra AlgNumbers R]
    (τ τ' : R →ₐ[AlgNumbers] MvPowerSeries σ ℂ) (y : ∀ i, ∃ y, τ y = .X i ∧ τ' y = .X i)
    (al : ∀ b, IsAlgebraic (intAdjoinVariables σ) (τ b) ∧ IsAlgebraic (intAdjoinVariables σ) (τ' b)) (uniform_period_consequence2 : ∀ b, rescaleRange V (τ b) → rescaleRange V (τ' b) → Condition V (τ' b - τ b))
    (b : R) (i : rescaleRange V (τ b)) (i' : rescaleRange V (τ' b)) : τ' b = τ b := by
  classical
  obtain ⟨a1, s, f⟩ := algebraic_series_coeffs_fixed idealUnit (al b).1
  obtain ⟨a2, s', f'⟩ := algebraic_series_coeffs_fixed idealUnit (al b).2
  obtain ⟨k, _, hk⟩ := kerFixedField (s ∪ s')
  obtain ⟨π, selectByKeyOrder, p0, p1, hπ⟩ := evalRight hp h k
  have pa := Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base k selectByKeyOrder
  obtain ⟨Λ, mem⟩ : ∃ Λ : Subfield ℂ, ∀ a, a ∈ Λ ↔ IsAlgebraic ℚ a ∧ ∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a :=
    ⟨AlgNumbers.toSubfield ⊓ ⨅ g : {g : ℂ ≃+* ℂ // ∀ b ∈ k, g b = b}, g.1.toRingHom.eqLocusField (.id ℂ), fun a =>
      and_congr mem_algebraicClosure_iff (Subfield.mem_iInf.trans Subtype.forall)⟩
  let O := V.toSubring ⊓ Λ.toSubring
  let ρ := (IsLocalRing.residue V).comp (O.subtype.codRestrict V fun a => a.2.1)
  have hResidueZeroIff : ∀ a, ρ a = 0 ↔ V.valuation a.1 < 1 := fun a => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have pl := (mem π).2 ⟨pa, fun g q => q π selectByKeyOrder⟩
  haveI := Fact.mk hp
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast ρ p).symm.trans ((hResidueZeroIff _).2 h))
  have hSubtypeInj := map_injective10 (σ := σ) O.subtype_injective
  have key := fun N => pow_dvd_sub_of_reduction_eq (p := p) ρ (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩) (fun z => p0 (congrArg Subtype.val z))
    (fun a => (hResidueZeroIff a).trans ⟨fun l => ⟨⟨a / π, (V.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (hπ a ((mem _).1 a.2.2).1 ((mem _).1 a.2.2).2 l) zero_le), Λ.div_mem a.2.2 pl⟩,
      Subtype.ext (mul_div_cancel₀ _ p0).symm⟩, by
        rintro ⟨c, rfl⟩
        exact (map_mul V.valuation π c).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le p1 ((V.valuation_le_one_iff _).2 c.2.1))⟩)
    ((τ.toRingHom.prod τ'.toRingHom).range.comap ((map O.subtype).prodMap (map O.subtype)))
    (fun i => (y i).imp fun _ e => Prod.ext (e.1.trans (map_X O.subtype i).symm) (e.2.trans (map_X O.subtype i).symm)) (fun a b ⟨c, e⟩ => by
      have k : ∀ (t : R →ₐ[AlgNumbers] MvPowerSeries σ ℂ) a, t c = map O.subtype (C ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩ * a) →
          t ((⟨π, mem_algebraicClosure_iff.2 pa⟩ : AlgNumbers)⁻¹ • c) = map O.subtype a := fun t a e => by
        rw [map_smul, inv_smul_eq_iff₀ fun z => p0 (congrArg Subtype.val z), e, map_mul, map_C, Algebra.smul_def]; rfl
      exact ⟨_, Prod.ext (k τ a (congrArg Prod.fst e)) (k τ' b (congrArg Prod.snd e))⟩) (fun t ⟨c, e⟩ => by
      have e1 : τ c = map O.subtype t.1 := congrArg Prod.fst e
      have e2 : τ' c = map O.subtype t.2 := congrArg Prod.snd e
      have := uniform_period_consequence2 c (fun a => e1 ▸ (coeff a t.1).2.1) fun a => e2 ▸ (coeff a t.2).2.1
      rw [e1, e2, ← map_sub] at this
      rw [← sub_eq_zero, ← map_sub]
      exact MvPowerSeries.ext fun a => (hResidueZeroIff _).2 (this a)) (fun t ⟨c, e⟩ => by
      by_contra! q
      exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun f z => by_contra fun n => q f n (hSubtypeInj (by
        rw [map_aeval_powerSeries2, map_zero, ← show τ c = map O.subtype t.1 from congrArg Prod.fst e]; exact z)))).2 (al c).1) N
    (fun a => ⟨_, i a, (mem _).2 ⟨a1 a, fun g q => f g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩,
      fun a => ⟨_, i' a, (mem _).2 ⟨a2 a, fun g q => f' g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩) ⟨b, rfl⟩
  refine MvPowerSeries.ext fun a => by_contra fun n => ?_
  obtain ⟨N, l⟩ := norm_le_of_scaled_bound2 hp V h ((a2 a).sub (a1 a)) pa (sub_ne_zero.2 n) p1
  obtain ⟨η, e⟩ := key N
  rw [← map_pow] at e
  rw [show coeff a (τ' b) - coeff a (τ b) = π ^ N * (coeff a η).1 from congrArg Subtype.val ((congrArg (coeff a) e).trans
    (coeff_C_mul a η _)), map_mul, map_pow] at l
  exact l.not_ge (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (coeff a η).2.1))

variable {T : AuxiliaryBounds} {m : T.termModel} {K : IntermediateField ℚ ℂ} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {A : Subgroup T.G} {x : T.X}
  {I : Fin (T.n + 1) → m.κ} {τ : T.R →ₐ[AlgNumbers] MvPowerSeries (Fin T.n) ℂ}
theorem map_residue_eq_zero_iff2 (φ : MvPowerSeries σ V) : map (IsLocalRing.residue V) φ = 0 ↔ Condition V (map V.subtype φ) :=
  MvPowerSeries.ext_iff.trans (forall_congr' fun _ => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _))
theorem exists_valuation_of_series (V : ValuationSubring ℂ) (τ : T.R →ₐ[AlgNumbers] MvPowerSeries σ ℂ) : ∃ w : ValuationSubring T.Ω, ∀ f, rescaleRange V (τ f) →
    T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ Condition V (τ f)) := by
  obtain ⟨t, e⟩ := exists_lift_through_injective2 (map_injective10 V.subtype_injective) (τ.toRingHom.comp ((map V.subtype).range.comap τ.toRingHom).subtype) fun a => a.2
  haveI := RingHom.ker_isPrime ((map (IsLocalRing.residue V)).comp t)
  obtain ⟨w, u⟩ := exists_valuationSubring_of_prime (f := T.ι.comp ((map V.subtype).range.comap τ.toRingHom).subtype) (iota_injective.comp Subtype.val_injective)
    (RingHom.ker ((map (IsLocalRing.residue V)).comp t))
  exact ⟨w, fun f i => (u ⟨f, fun a => ⟨_, i a⟩, rfl⟩).imp_right (·.trans ((map_residue_eq_zero_iff2 _).trans (by rw [e]; rfl)))⟩
theorem eq_sum_torus_coeffs (f : T.R) : f = ∑ j ∈ Finset.range ((T.indicatorWeight f).natDegree + 1), (T.indicatorWeight f).coeff j := by
  simpa [Polynomial.eval_eq_sum_range] using (torusCoaction_eval_one f).symm
variable (h : m.Good V K π s p) (c : m.CoordinateFamily V x) (u : V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1)
  (ty : T.IsLocalExpansion x (m.z (I 0)) (fun b => m.z (I b.succ)) τ)
include h c u
theorem exists_unit_etale_localization : ∃ a : m.A V ⊤, V.valuation (T.ev x a.1) = 1 ∧ ((algebraMap (m.A V ⊤) (Localization.Away a)).comp
    (MvPolynomial.eval₂Hom (Subring.inclusion (m.constantLift_le_coordRing V)) fun b => ⟨_, m.z_mem2 V (I b)⟩)).Etale :=
  let ⟨d, k, v⟩ := c.2
  ⟨⟨_, mul_mem (m.monomial_mem2 V d) (mul_mem (m.z_mem2 V _) (m.A_le_A_top (h.gen.1 I)))⟩, by rw [map_mul, map_mul V.valuation, v, u, one_mul],
    h.intervalProjection2 ⊤ le_top d k I _ _ _ rfl fun _ => rfl⟩
theorem valuation_first_coord_eq_one : V.valuation (T.ev x (m.z (I 0))) = 1 := (Siegel2.ValuationGaloisDescent.valuation_eq_one_of_mul_eq_one4 _ ((V.valuation_le_one_iff _).2 (c.1 _))
  ((V.valuation_le_one_iff _).2 (m.ev_mem_of_coords_mem c.1 _ (h.gen.1 I))) (map_mul (T.ev x) _ _ ▸ u)).1
include ty
theorem isAlgebraic_series_image (r : m.CoordinatesIn AlgNumbers x) (f : T.R) : IsAlgebraic (intAdjoinVariables (Fin T.n)) (τ f) := by
  obtain ⟨a, v, e⟩ := exists_unit_etale_localization h c u
  let U := Subalgebra.algebraicClosure (intAdjoinVariables (Fin T.n)) (MvPowerSeries (Fin T.n) ℂ)
  haveI := charZero_of_injective_ringHom (C_injective (σ := Fin T.n) (R := ℂ))
  have k : ∀ a ∈ AlgNumbers, C a ∈ U := fun a q => show IsAlgebraic (intAdjoinVariables (Fin T.n)) (algebraMap ℂ (MvPowerSeries (Fin T.n) ℂ) a) from
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 q)).algebraMap.extendScalars (RingHom.injective_int _)
  have k' : ∀ a : AlgNumbers, τ (algebraMap AlgNumbers T.R a) ∈ U := fun a => by rw [AlgHom.commutes]; exact k a a.2
  have := isAlgebraic_of_etale_localization (S₀ := intAdjoinVariables (Fin T.n)) e (τ.toRingHom.comp (m.A V ⊤).subtype) (fun z => by
    rw [← ty.1, show τ a.1 = 0 from z] at v; simp at v) fun P => show _ ∈ U by
      induction P using MvPolynomial.induction_on with
      | C a => obtain ⟨_, a, q, rfl⟩ := a; rw [MvPolynomial.eval₂Hom_C]; exact k' a
      | add a b i j => simpa only [map_add] using add_mem i j
      | mul_X a i j =>
        rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
        refine mul_mem j (show τ (m.z (I i)) ∈ U from i.cases (ty.2.1 ▸ k _ (r _)) fun b => ?_)
        rw [ty.2.2 b]
        exact add_mem (k _ (r _)) (U.algebraMap_mem ⟨_, Algebra.subset_adjoin ⟨b, rfl⟩⟩)
  haveI ia := (Subalgebra.isAlgebraic_iff U).1 fun _ => id
  exact ((m.isIntegral_over_A_top f).map_of_comp_eq (T := U) ((τ.toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict U fun a => m.aLeM
    (S := U.toSubring.comap τ.toRingHom) (fun a _ => k' a) (fun i => this ⟨_, m.z_mem2 V i⟩) a.2) τ.toRingHom rfl).trans_isAlgebraic _
theorem exists_valuation_iff_coeffs_reduce (hp : p.Prime) (le : A ≤ m.Γ) (hTauProp3 : ∀ f ∈ m.B V A, rescaleRange V (τ f)) : ∃ w, m.IsAdaptedValuation2 V w ∧ ∀ b ∈ m.B V A,
    w.valuation (T.ι b) < 1 ↔ ∀ j, Condition V (τ ((T.indicatorWeight b).coeff j)) := by
  obtain ⟨a, v, e⟩ := exists_unit_etale_localization h c u
  obtain ⟨t, intervalProjection2⟩ := exists_lift_through_injective2 (map_injective10 V.subtype_injective) (τ.toRingHom.comp (m.B V A).subtype) fun b => ⟨fun a => ⟨_, hTauProp3 _ b.2 a⟩, rfl⟩
  obtain ⟨γ, eg⟩ := exists_lift_through_injective2 (j := Polynomial.mapRingHom (m.B V A).subtype) (Polynomial.map_injective _ Subtype.val_injective)
    ((T.indicatorWeight : T.R →+* _).comp (m.B V A).subtype) fun b => (Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, coeff_torusConjugate_mem_B b.2 j⟩, rfl⟩
  obtain ⟨χ, hChiSpec⟩ : ∃ χ : m.B V A →+* Polynomial (MvPowerSeries (Fin T.n) (IsLocalRing.ResidueField V)), ∀ b j β,
      map V.subtype β = τ ((T.indicatorWeight b.1).coeff j) → (χ b).coeff j = map (IsLocalRing.residue V) β :=
    ⟨(Polynomial.mapRingHom ((map (IsLocalRing.residue V)).comp t)).comp γ, fun b j β q => (Polynomial.coeff_map _ j).trans (congrArg
      (map (IsLocalRing.residue V)) (map_injective10 V.subtype_injective ((intervalProjection2 _).trans ((congrArg τ ((Polynomial.coeff_map _ j).symm.trans
        (congrArg (·.coeff j) (eg b)))).trans q.symm))))⟩
  have hChiZeroIff : ∀ b, χ b = 0 ↔ ∀ j, Condition V (τ ((T.indicatorWeight b.1).coeff j)) := fun b => Polynomial.ext_iff.trans (forall_congr' fun j => by
    rw [hChiSpec b j _ (intervalProjection2 ⟨_, coeff_torusConjugate_mem_B b.2 j⟩), Polynomial.coeff_zero, map_residue_eq_zero_iff2, intervalProjection2]; rfl)
  have hChiMonomial : ∀ b q j β, T.extendedDegree j b → map V.subtype β = τ b → χ ⟨b, q⟩ = .monomial j (map (IsLocalRing.residue V) β) := fun b q j β d e =>
    Polynomial.ext fun i => by
      rw [Polynomial.coeff_monomial, hChiSpec _ i (if j = i then β else 0) (by rw [torusCoaction_homogeneous d, Polynomial.coeff_monomial]; split_ifs <;> simp [e])]
      split_ifs <;> simp
  let ψ := χ.comp (Subring.inclusion (m.A_top_le_B le))
  have hPsiEq : ∀ a, ψ a = χ ⟨a.1, m.A_top_le_B le a.2⟩ := fun a => congrArg χ (inclusion_val _ a)
  haveI := RingHom.ker_isPrime χ
  haveI := RingHom.ker_isPrime ψ
  haveI := h.paired_common_condition_proof
  let φ := ((T.ev x : T.R →+* ℂ).comp (T.constantLift V ⊤).subtype).codRestrict V fun a => m.ev_mem_of_coords_mem c.1 _ (m.constantLift_le_coordRing V a.2)
  have hResidueZeroIff : ∀ a : V, IsLocalRing.residue V a = 0 ↔ V.valuation a.1 < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have q := extendModuli e (m.toFamily2 V ⊤) (RingHom.ker ψ) (h.le_of_p_mem_prime hp _ (by
      rw [RingHom.mem_ker, map_natCast, ← map_natCast ((Polynomial.C.comp C).comp (IsLocalRing.residue V)), RingHom.comp_apply,
        (hResidueZeroIff p).2 h.exists_poly_derivation_extends.1, map_zero])) (fun z => by
      rw [eq_sum_torus_coeffs a.1, map_sum] at v
      exact (Valuation.map_sum_lt _ one_ne_zero fun j _ => ty.1 _ ▸ (hChiZeroIff _).1 ((hPsiEq a).symm.trans z) j 0).ne v) fun P z => by
    rw [P.as_sum, map_sum]
    refine sum_mem fun d _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    have := (hResidueZeroIff _).1 (coeff_reduction_eq_zero ((IsLocalRing.residue V).comp φ) (fun b => IsLocalRing.residue V ⟨_, c.1 (I b)⟩)
      (mt (hResidueZeroIff _).1 (valuation_first_coord_eq_one h c u).not_lt) (ψ.comp _) (by
        rintro ⟨_, a, q, rfl⟩
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, inclusion_val, hPsiEq, hChiMonomial _ _ 0 (C (φ ⟨_, a, q, rfl⟩)) (homogeneous_algebraMap a) (by
          rw [map_C, AlgHom.commutes]; exact congrArg C ((T.ev x).commutes a)), map_C]; rfl)
      (by rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hPsiEq, hChiMonomial _ _ 1 (C ⟨_, c.1 (I 0)⟩) (m.hOneLeZ2 _) (by rw [map_C, ty.2.1]; rfl), map_C])
      (fun b => by
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hPsiEq, hChiMonomial _ _ 1 (C ⟨_, c.1 (I b.succ)⟩ + .X b) (m.hOneLeZ2 _) (by
          rw [map_add, map_C, map_X, ty.2.2 b]; rfl), map_add, map_C, map_X]) z d)
    generalize P.coeff d = y at this
    obtain ⟨_, a, q, rfl⟩ := y
    exact Ideal.mul_mem_right _ _ (mem_ideal_of_const_valuation_lt_one ((congrArg V.valuation ((T.ev x).commutes a)).symm.trans_lt this) _ rfl)
  obtain ⟨w, o⟩ := exists_valuation_of_prime3 (RingHom.ker χ)
  exact ⟨w, fun a => (o ⟨_, m.A_top_le_B le a.2⟩).imp_right (·.trans (by rw [← q, RingHom.mem_ker, RingHom.mem_ker, hPsiEq])),
    fun b t => (o ⟨b, t⟩).2.trans (hChiZeroIff _)⟩
theorem etale_chart_of_algebraic_point (idealUnit : Siegel2.F.GaloisTransitivity) (hp : p.Prime) (l : m.logT A) (r : m.CoordinatesIn AlgNumbers x) (hTauProp3 : ∀ f ∈ m.B V A, rescaleRange V (τ f)) : m.EtaleIdentityChart V A := by
  obtain ⟨w, g1, g2⟩ := exists_valuation_iff_coeffs_reduce h c u ty hp l.le hTauProp3
  obtain ⟨v, hValSpec⟩ := exists_valuation_of_series V τ
  have hValFamily := fun b (t : b ∈ m.B V A) j => hValSpec _ (hTauProp3 _ (coeff_torusConjugate_mem_B t j))
  replace g2 : ∀ b ∈ m.B V A, w.valuation (T.ι b) < 1 ↔ ∀ j, v.valuation (T.ι ((T.indicatorWeight b).coeff j)) < 1 := fun b t =>
    (g2 b t).trans (forall_congr' fun j => (hValFamily b t j).2.symm)
  have hValMulLt : ∀ {a b}, v.valuation a < 1 → b ∈ v → v.valuation (a * b) < 1 := fun i j => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left zero_le i ((v.valuation_le_one_iff _).2 j))
  suffices key : ∀ g ∈ m.Γ, (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A by
    refine h.etaleChart_of_inertia_trivial hp l fun g a w' u' i => ?_
    letI := curve_valuation_ratio_cases V l.le
    obtain ⟨G, _, _, _, _, _, _, κ, hFirstBound, -, -, scaleChain⟩ := l.is_galois_of_algebraic_alg_closed fun _ => h.inv2
    obtain ⟨q, _, e⟩ := g1.lieCenter A
    obtain ⟨q', _, e'⟩ := u'.lieCenter A
    obtain ⟨t, k⟩ := dropUnit (G := G) (A := m.A V ⊤) q' q fun a z =>
      (mem_under_iff l.le).2 ((e _).2 ((g1 a).2.2 ((u' a).2.1 ((e' _).1 ((mem_under_iff l.le).1 z)))))
    obtain ⟨t, rfl⟩ := hFirstBound t
    have := key (t * g * t.1⁻¹) (mul_mem (mul_mem t.2 a) (inv_mem t.2)) fun b o => by
      have o' := l.diagonal_equalizer_stable V (inv_mem t.2) o
      have := (e _).1 (k ⟨_, sub_mem (l.diagonal_equalizer_stable V a o') o'⟩ ((e' _).2 (i _ o')))
      rw [scaleChain] at this
      replace this : w.valuation (T.ι (T.ρ t (T.ρ g (T.ρ t.1⁻¹ b) - T.ρ t.1⁻¹ b))) < 1 := this
      rwa [map_sub (T.ρ t), rho_rho_inv, ← rho_mul_apply, ← rho_mul_apply] at this
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using l.norm2.conj_mem' ⟨_, l.le this⟩ this t
  intro g a i
  replace i : ∀ b ∈ m.B V A, v.valuation (T.ι (T.ρ g b - b)) < 1 := fun b t => by
    rw [eq_sum_torus_coeffs (T.ρ g b - b), map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => (g2 _ (sub_mem (l.diagonal_equalizer_stable V a t) t)).1 (i b t) j
  have hom : ∀ j, ∀ b ∈ T.fixedPoints A, T.extendedDegree j b → T.ι b ∈ v → T.ι (T.ρ g b) ∈ v → v.valuation (T.ι (T.ρ g b - b)) < 1 := fun j b t d o o' => by
    have hRatioMem : T.ι b / T.ι 1 ∈ w := by
      rw [map_one, div_one]
      by_contra n
      obtain ⟨s, s1, y, hyMem17, e, q⟩ := h.compare_of_coordinate_dependence l.le g1 (IsTrivialOn A).one_mem t (fun z => n (by simp [z])) (by
        simpa using (w.mem_or_inv_mem _).resolve_left n)
      obtain rfl : s = y * b := (mul_one s).symm.trans q
      have y2 := (g2 y hyMem17).1 (not_not.1 fun z => n (by
        rw [map_mul, map_mul, (valuation_eq_one_iff6 w (g1.int (m.mem_integral_iff.1 hyMem17).2)).2 z, one_mul] at e
        exact (w.valuation_le_one_iff _).1 e.le))
      refine ((g2 _ s1).2 fun n => ?_).ne e
      rw [map_mul, torusCoaction_homogeneous d, Polynomial.coeff_mul, map_sum]
      refine Valuation.map_sum_lt _ one_ne_zero fun z _ => ?_
      rw [map_mul, Polynomial.coeff_monomial]
      exact hValMulLt (y2 _) (by split_ifs; exacts [o, by simp])
    obtain ⟨s, s1, y, hyMem17, e, q⟩ := h.compare_of_coordinate_dependence l.le g1 t (IsTrivialOn A).one_mem one_ne_zero hRatioMem
    obtain ⟨n, z⟩ := not_forall.1 (mt (g2 s s1).2 e.not_lt)
    have q' := congrArg (fun y => (T.indicatorWeight y).coeff (n + j)) q
    simp only [mul_one, map_mul, torusCoaction_homogeneous d, Polynomial.coeff_mul_monomial] at q'
    have := Valuation.map_sub_lt _ (i _ (coeff_torusConjugate_mem_B hyMem17 (n + j))) (hValMulLt (i _ (coeff_torusConjugate_mem_B s1 n)) o')
    rwa [← q', ← map_mul, ← map_sub, map_mul (T.ρ g), show ∀ a a' b b' : T.R, a' * b' - a * b - (a' - a) * b' = a * (b' - b) from
      fun _ _ _ _ => by ring, map_mul, map_mul, (valuation_eq_one_iff6 v (hValFamily s s1 n).1).2 z, one_mul] at this
  have z0 : (⟨_, r (I 0)⟩ : AlgNumbers) ≠ 0 := fun z => by simpa [show T.ev x _ = 0 from congrArg Subtype.val z] using valuation_first_coord_eq_one h c u
  have hLeMem := fun i t (k : t ∈ A) => m.z_mem_invariants i t (l.le k)
  have eq := eq_of_congruent_integral idealUnit hp h.exists_poly_derivation_extends.1 (τ.comp (IsTrivialOn A).val) ((τ.comp (T.ρ g).toAlgHom).comp (IsTrivialOn A).val) (fun b =>
    ⟨⟨_, hLeMem (I b.succ)⟩ - algebraMap AlgNumbers _ ⟨_, r (I b.succ)⟩, by
      simp only [map_sub, AlgHom.commutes]
      exact ⟨sub_eq_of_eq_add' (ty.2.2 b), sub_eq_of_eq_add' ((congrArg τ (m.z_mem_invariants _ g a)).trans (ty.2.2 b))⟩⟩)
    (fun b => ⟨isAlgebraic_series_image h c u ty r _, isAlgebraic_series_image h c u ty r _⟩) fun ⟨b, t⟩ o o' => by
      replace o : rescaleRange V (τ b) := o
      replace o' : rescaleRange V (τ (T.ρ g b)) := o'
      let z := (⟨_, r (I 0)⟩ : AlgNumbers)⁻¹ • m.z (I 0)
      let b' := ∑ j ∈ Finset.range ((T.indicatorWeight b).natDegree + 1), (T.indicatorWeight b).coeff j * z ^ ((T.indicatorWeight b).natDegree - j)
      have e : ∀ t ∈ m.Γ, τ (T.ρ t b') = τ (T.ρ t b) := fun t k => by
        have : τ (T.ρ t z) = 1 := by
          rw [map_smul, map_smul, m.z_mem_invariants _ t k, inv_smul_eq_iff₀ z0, ty.2.1, Algebra.smul_def, mul_one]; rfl
        conv_rhs => rw [eq_sum_torus_coeffs b]
        simp only [b', map_sum, map_mul, map_pow, this, one_pow, mul_one]
      have e1 : τ b' = τ b := by simpa using e 1 (one_mem _)
      rw [← e1] at o
      rw [← e g a] at o'
      change Condition V (τ (T.ρ g b) - τ b)
      rw [← e1, ← e g a, ← map_sub]
      refine (hValSpec _ fun d => by rw [map_sub, map_sub]; exact sub_mem (o' d) (o d)).2.1 (hom (T.indicatorWeight b).natDegree b' ((IsTrivialOn A).sum_mem fun j _ =>
        mul_mem (coeff_torusCoaction_mem_invariants t j) (pow_mem ((IsTrivialOn A).smul_mem (hLeMem _) _) _)) (fun s y => ?_) (hValSpec _ o).1 (hValSpec _ o').1)
      simp only [b', map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j q => ?_
      have := degree_mul4 (coeff_torusCoaction_homogeneous b j) (extended_degree_pow (f := z) (j := 1) (fun s y => by simp [z, ev_smul_z]) ((T.indicatorWeight b).natDegree - j)) s y
      rwa [one_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 q))] at this
  refine A.inv_mem_iff.1 (m.mem_of_ev_invariant (x := x) l.op l.le (inv_mem a) fun f t => ?_)
  obtain ⟨n, q⟩ := h.exists_p_pow_mul_mem_B hp t
  have : τ (T.ρ g (p ^ n * f)) = τ (p ^ n * f) := eq ⟨_, (m.mem_integral_iff.1 q).1⟩ (hTauProp3 _ q) (hTauProp3 _ (l.diagonal_equalizer_stable V a q))
  have := (ty.1 _).symm.trans ((congrArg constantCoeff this).trans (ty.1 _))
  rw [ev_rho] at this
  simpa [hp.ne_zero] using this
omit h c u ty
theorem stable_of_hypotheses (idealUnit : Siegel2.F.GaloisTransitivity) : EtaleCriterionStatement := fun _ _ _ _ _ _ _ hp _ h _ o le n k => k.elim (h.pairModel_property hp ⟨o, le, n⟩)
  fun ⟨_, _, _, c, r, u, ty, hTauProp3⟩ => etale_chart_of_algebraic_point h c u ty idealUnit hp ⟨o, le, n⟩ r hTauProp3

end PureShimura2.isBoundedMeasurable2
