/- Reading edition
Extends discrete valuations across finite separable extensions and compares differential
bounds using the ramification index and an explicit correction by a uniformizer power.
-/

import P.AdditionalResults.V.ValuationControlAssignments
import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.A.AlgebraicExtensionJacobianComparison
import P.AdditionalResults.R.RestrictedValuationsAndAlgebraicity
import P.AdditionalResults.D.DerivationsOnValuationRings
import P.AdditionalResults.L.LocalJacobianPowerFactorization
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.RamificationComparison.P
open UniformBounds2 UniformBounds2.AlgebraicExtensionComparison DerivationHeights.Frame2.J BoundContext Set IsDedekindDomain
variable {k K N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]

theorem exists_dvr_extension_of_prime_over_maximal (valSubring3 : ValuationSubring K) [IsDiscreteValuationRing valSubring3] {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B N] [IsFractionRing B N] (φ : valSubring3 →+* B)
    (e : ∀ a, algebraMap B N (φ a) = algebraMap K N a) (P : Ideal B) (m : P.IsPrime) (h : P.comap φ = IsLocalRing.maximalIdeal valSubring3) :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = valSubring3 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible valSubring3
  have p : φ π ∈ P := h.ge hπ.not_isUnit
  have p0 : algebraMap K N π ≠ 0 := (map_ne_zero _).2 fun z => hπ.ne_zero (Subtype.ext z)
  obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum B, v.asIdeal = P := ⟨⟨P, m, fun z => p0 (by rw [← e, Ideal.mem_bot.1 (z.le p), map_zero])⟩, rfl⟩
  have l : valSubring3 ≤ (v.valuation N).valuationSubring.comap (algebraMap K N) := fun a u => (congrArg _ (e ⟨a, u⟩)).ge.trans (v.valuation_le_one (φ ⟨a, u⟩))
  refine ⟨(v.valuation N).valuationSubring, inferInstance, (valSubring3.eq_of_le_of_ne_top l fun z => ?_).symm⟩
  have a : v.valuation N (algebraMap K N (π : K)⁻¹) ≤ 1 := z.ge (ValuationSubring.mem_top (π : K)⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0), ← e] at a
  exact a.not_gt ((v.valuation_lt_one_iff_mem _).2 p)

theorem exists_dvr_extension_of_finite_separable [FiniteDimensional K N] [Algebra.IsSeparable K N] (valSubring3 : ValuationSubring K) [IsDiscreteValuationRing valSubring3] :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = valSubring3 := by
  have := IsIntegralClosure.isDedekindDomain valSubring3 K N (integralClosure valSubring3 N)
  have := IsIntegralClosure.isFractionRing_of_finite_extension valSubring3 K N (integralClosure valSubring3 N)
  obtain ⟨P, m, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure valSubring3 N) (IsLocalRing.maximalIdeal valSubring3) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  exact exists_dvr_extension_of_prime_over_maximal valSubring3 (algebraMap valSubring3 (integralClosure valSubring3 N)) (fun a => rfl) P m.isPrime h

theorem right_comap_of_algebraic [Algebra.IsAlgebraic K N] {O : ValuationSubring N} (h : IsDiscreteValuationRingOver k O) : IsDiscreteValuationRingOver k (O.comap (algebraMap K N)) := by
  refine ⟨(TowerTransitivityReduction.integral_or_comap_isDVR O h.1 _).resolve_left fun q => ?_, fun c => (IsScalarTower.algebraMap_apply k K N c ▸ h.2 c : algebraMap K N (algebraMap k K c) ∈ O)⟩
  obtain ⟨π, p0, p1, -⟩ := assignInput.UniformLift.exists_uniformizer h.1
  let _ := ((algebraMap K N).codRestrict O q).toAlgebra
  have : IsScalarTower K O N := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((Algebra.IsIntegral.isIntegral (R := K) π⁻¹).tower_top (A := O))
  have a := O.valuation_le_one y
  rw [show (y : N) = π⁻¹ from e, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0)] at a
  exact a.not_gt p1

theorem exists_valuation_eq_uniformizer_pos_pow {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : IsValuationUniformizer O π) (x0 : x ≠ 0) (x1 : O.valuation x < 1) : ∃ e : ℕ, 0 < e ∧ O.valuation x = O.valuation π ^ e := by
  obtain ⟨e, ε, a, b⟩ := TowerTransitivityReduction.exists_unit_mul_uniformizer_pow_succ O h u.2.1 u.2.2 x0 x1
  exact ⟨e + 1, e.succ_pos, by rw [b, map_mul, a, one_mul, map_pow]⟩
theorem exists_valuation_eq_uniformizer_zpow {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : IsValuationUniformizer O π) (x0 : x ≠ 0) : ∃ n : ℤ, O.valuation x = O.valuation (π ^ n) := by
  rcases lt_trichotomy (O.valuation x) 1 with l | l | l
  · exact (exists_valuation_eq_uniformizer_pos_pow h u x0 l).elim fun e q => ⟨e, by rw [q.2, zpow_natCast, map_pow]⟩
  · exact ⟨0, by rw [l, zpow_zero, map_one]⟩
  · refine (exists_valuation_eq_uniformizer_pos_pow h u (inv_ne_zero x0) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)).elim fun e q => ⟨-e, ?_⟩
    rw [zpow_neg, zpow_natCast, map_inv₀, map_pow, ← q.2, map_inv₀, inv_inv]
theorem mul_zpow_le_mul_pow_iff {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {p J : Γ} (p0 : 0 < p) (p1 : p < 1) (hJPos9 : 0 < J) (m : ℕ) (a b : ℤ) : J ^ m * p ^ a ≤ 1 * (J * p ^ b) ^ m ↔ b * m ≤ a := by
  rw [one_mul, mul_pow, mul_le_mul_iff_right₀ (pow_pos hJPos9 m), ← zpow_natCast (p ^ b), ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ p0 p1]
theorem ramification_inequality_iff_ceil_div {e : ℕ} (e0 : 0 < e) (m : ℕ) (n : ℤ) : (1 - e : ℤ) * m ≤ e * n ↔ (0 : ℤ) * m ≤ n + (m - m ⌈/⌉ e : ℕ) := by
  have a : ∀ t, m ⌈/⌉ e ≤ t ↔ m ≤ e * t := fun t => ceilDiv_le_iff_le_mul e0
  have b := (a m).2 (Nat.le_mul_of_pos_left m e0)
  have c := (a _).1 le_rfl
  rw [Nat.cast_sub b]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + m from le_of_mul_le_mul_left (a := (e : ℤ)) (by linarith [Int.natCast_nonneg m]) (Int.natCast_pos.2 e0))
    have := (a t).2 (by zify; nlinarith)
    omega
  · intro h
    zify at c e0
    nlinarith

variable [Fintype σ] [DecidableEq σ]
theorem height_conductor_bound_iff_inv_mul {D : σ → Derivation k K K} {O : ValuationSubring K} {m : ℕ} {g b : K} (base_specialization : b ≠ 0) : HasLogJacobianValuationBound D O m g (O.valuation b) ↔ HasLogJacobianValuationBound D O m (b⁻¹ * g) 1 :=
  ⟨fun h => h.smul (by rw [← map_mul, inv_mul_cancel₀ base_specialization, map_one]), fun h => mul_inv_cancel_left₀ base_specialization g ▸ h.smul (mul_one _).le⟩

variable [CharZero k] [Algebra.IsAlgebraic K N] {z : σ → K} {D₀ : σ → Derivation k K K} {D : σ → Derivation k N N}
theorem valuation_comparison_at_prime (hDualDerivations : DualDerivationsAndJacobianChange) (hFramework2 : jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : adaptedBasisProperties) (hLocalJacobianBound : localJacobianBoundProperties) (size2 : JacobianOrPowerRatioBasis) (f₀ : TranscendenceBasisWithDualDerivations z D₀) (f : TranscendenceBasisWithDualDerivations (algebraMap K N ∘ z) D) {O : ValuationSubring N} {valSubring3 : ValuationSubring K}
    (o : O.comap (algebraMap K N) = valSubring3) (d : IsDiscreteValuationRingOver k O) {π : N} {π₀ : K} (u : IsValuationUniformizer O π) (u₀ : IsValuationUniformizer valSubring3 π₀) {e : ℕ} (e0 : 0 < e) (he : O.valuation (algebraMap K N π₀) = O.valuation π ^ e)
    (m : ℕ) (g : K) : HasLogJacobianValuationBound D O m (algebraMap K N g) 1 ↔ HasLogJacobianValuationBound D₀ valSubring3 m (g * π₀ ^ (m - m ⌈/⌉ e)) 1 := by
  have d₀ : IsDiscreteValuationRingOver k valSubring3 := o ▸ right_comap_of_algebraic d
  have hJacobianMap : ∀ w, map_log_jacobian_det D (algebraMap K N ∘ w) = algebraMap K N (map_log_jacobian_det D₀ w) := fun w => by
    rw [map_log_jacobian_det, map_log_jacobian_det, RingHom.map_det]
    exact congrArg _ (Matrix.ext fun a b => upper_companion f₀.tb f₀.dual D f.dual a (w b))
  rcases hFramework2 k K f₀.fg σ z D₀ f₀ valSubring3 d₀ with h | ⟨w, i, s₀, w₀⟩
  · cases m with
    | zero =>
      rw [heightConductorBound_zero_iff, heightConductorBound_zero_iff, Nat.zero_sub, pow_zero, mul_one]
      exact (valuation_comap_isEquiv o).le_one_iff_le_one
    | succ m =>
      have a : ∀ g, HasLogJacobianValuationBound D₀ valSubring3 (m + 1) g 1 := fun g => by simpa using ((h 1).pow m).mul (h g)
      obtain ⟨w, hIntertwines, hWSpec⟩ := a g
      refine iff_of_true ⟨algebraMap K N ∘ w, fun i => (mem_hom_iff_intertwines o).2 (hIntertwines i), ?_⟩ (a _)
      rw [one_mul, ← map_pow] at hWSpec
      rw [one_mul, hJacobianMap, ← map_pow, ← map_pow]
      exact (valuation_comap_isEquiv o _ _).2 hWSpec
  have s : IsValuationAdaptedBasis k O (algebraMap K N ∘ w) i := ⟨up s₀.1, valuation_algebraMap_lt_one2 o s₀.2.1, fun P a b => valuation_aeval_eq_one_extend o (s₀.2.2 P a b)⟩
  have s' := (hAdaptedBasisProps k N f.fg σ O _ i s).2.2.2.1 π u
  obtain ⟨D₁, f₁, -⟩ := (hDualDerivations k N f.fg σ _ s.1).1
  obtain ⟨D', f', -⟩ := (hDualDerivations k N f.fg σ _ s'.1).1
  obtain ⟨c, c0, hc⟩ := (size2 k N f.fg σ _ D₁ f₁ O i π D' s u f').1
  have c1 : O.valuation (c : N) = 1 := by
    have n : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    have a := (O.valuation_le_one_iff _).2 (d.2 (c : k)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 n)), map_natCast] at a
    exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O c)) a
  have p0 := (Valuation.pos_iff O.valuation).2 u.1
  have hBaseSupplement := ((hDualDerivations k K f₀.fg σ w s₀.1).2 z D₀ f₀).1
  have v1 := (O.valuation.map_eq_of_sub_lt (hc.trans_eq c1.symm)).trans c1
  have v2 : O.valuation ((algebraMap K N ∘ w) i) = O.valuation π ^ e := ((valuation_comap_isEquiv o).eq_iff.2 (le_antisymm (u₀.2.2 _ w₀.2.1) (w₀.2.2 _ u₀.2.1))).trans he
  rw [map_div₀, map_mul, v2, div_eq_one_iff_eq (pow_pos p0 e).ne'] at v1
  have v3 : O.valuation (map_log_jacobian_det D (Function.update (algebraMap K N ∘ w) i π)) = O.valuation (algebraMap K N (map_log_jacobian_det D₀ w)) * O.valuation π ^ (1 - e : ℤ) := by
    rw [← hJacobianMap, ((hDualDerivations k N f.fg σ _ s'.1).2 _ D f).2 D' f' (algebraMap K N ∘ w), map_mul, zpow_sub₀ p0.ne', zpow_one, zpow_natCast, mul_assoc, ← mul_div_assoc, v1,
      div_self (pow_pos p0 e).ne', mul_one]
  rw [(hLocalJacobianBound k N f.fg σ _ D f O d).2.1 _ i m _ _ s' (by rwa [Function.update_self]), (hLocalJacobianBound k K f₀.fg σ z D₀ f₀ valSubring3 d₀).2.1 w i m _ _ s₀ w₀, v3]
  rcases eq_or_ne g 0 with rfl | hStepAux5
  · simp
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow d₀.1 u₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero m hBaseSupplement)) hStepAux5)
  have g1 : valSubring3.valuation g = valSubring3.valuation (map_log_jacobian_det D₀ w ^ m * π₀ ^ n) := by rw [map_mul, ← hn, ← map_mul, mul_inv_cancel_left₀ (pow_ne_zero m hBaseSupplement)]
  have g2 : O.valuation (algebraMap K N g) = O.valuation (algebraMap K N (map_log_jacobian_det D₀ w ^ m * π₀ ^ n)) := (valuation_comap_isEquiv o).eq_iff.2 g1
  have q0 := (Valuation.pos_iff valSubring3.valuation).2 u₀.1
  rw [g2, map_mul, map_mul, map_pow, map_pow, map_zpow₀, map_zpow₀, he, ← zpow_natCast _ e, ← zpow_mul, mul_zpow_le_mul_pow_iff p0 u.2.1 ((Valuation.pos_iff _).2 ((map_ne_zero _).2 hBaseSupplement)), ramification_inequality_iff_ceil_div e0,
    ← mul_zpow_le_mul_pow_iff q0 u₀.2.1 ((Valuation.pos_iff _).2 hBaseSupplement), zpow_zero, mul_one, map_mul, g1, map_mul, map_pow, map_pow, map_zpow₀, zpow_add₀ q0.ne', zpow_natCast, mul_assoc]

theorem reduction_main (hDualDerivations : DualDerivationsAndJacobianChange) (hFramework2 : jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : adaptedBasisProperties) (hLocalJacobianBound : localJacobianBoundProperties) (size2 : JacobianOrPowerRatioBasis) (f : TranscendenceBasisWithDualDerivations (algebraMap K N ∘ z) D) : ∃ D₀ μ, TranscendenceBasisWithDualDerivations (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g, AdaptedHeightBound D₀ μ m (fun O => ht x O ^ c) g ↔ TaggedIndex D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g) := by
  have tb : IsTranscendenceBasis k z := IsTranscendenceBasis.of_comp_algebraMap f.tb
  have := tb.isAlgebraic_field
  obtain ⟨D₀, f₀, -⟩ := (hDualDerivations k K (fg_of_algebraic_tower_fg z f.fg) σ z tb).1
  have := charZero_of_algebra k K
  have : FiniteDimensional K N := FinitelyGeneratedExtension.fin (FinitelyGeneratedExtension.top K f.fg)
  let E : ValuationSubring K → Set ℕ := fun valSubring3 => {e | 0 < e ∧ ∃ O π π₀, O.comap (algebraMap K N) = valSubring3 ∧ IsDiscreteValuationRingOver k O ∧ IsValuationUniformizer O π ∧ IsValuationUniformizer valSubring3 π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e}
  have ex : ∀ O, IsDiscreteValuationRingOver k O → ∃ e π π₀, 0 < e ∧ IsValuationUniformizer O π ∧ IsValuationUniformizer (O.comap (algebraMap K N)) π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e := fun O d => by
    obtain ⟨π, u⟩ := assignInput.UniformLift.exists_uniformizer d.1
    obtain ⟨π₀, u₀⟩ := assignInput.UniformLift.exists_uniformizer (right_comap_of_algebraic (K := K) d).1
    obtain ⟨e, e0, he⟩ := exists_valuation_eq_uniformizer_pos_pow d.1 u ((map_ne_zero (algebraMap K N)).2 u₀.1) (valuation_algebraMap_lt_one2 rfl u₀.2.1)
    exact ⟨e, π, π₀, e0, u, u₀, he⟩
  refine ⟨D₀, fun valSubring3 => max 1 (sInf (E valSubring3)), f₀, fun _ => lt_max_of_lt_left one_pos, fun ι _ x c m g => ?_⟩
  have lc : ∀ {O valSubring3 π π₀ e}, O.comap (algebraMap K N) = valSubring3 → IsDiscreteValuationRingOver k O → IsValuationUniformizer O π → IsValuationUniformizer valSubring3 π₀ → 0 < e → O.valuation (algebraMap K N π₀) = O.valuation π ^ e →
      (HasLogJacobianValuationBound D O m (algebraMap K N g) (ht (algebraMap K N ∘ x) O ^ c) ↔ HasLogJacobianValuationBound D₀ valSubring3 m (g * π₀ ^ (m - m ⌈/⌉ e)) (ht x valSubring3 ^ c)) := fun {O valSubring3 π π₀ e} o d u u₀ e0 he => by
    obtain ⟨b, base_specialization, hBSpec, hValBLeHeight⟩ := top N valSubring3 x
    have hValBEqHeight : O.valuation (algebraMap K N b) = ht (algebraMap K N ∘ x) O := (hValBLeHeight O).antisymm (ht_le_of_forall_valuation_le
      (by simpa using (valuation_comap_isEquiv o 1 b).2 ((map_one _).trans_le ((one_le_height7 x valSubring3).trans_eq hBSpec.symm))) fun i => (valuation_comap_isEquiv o (x i) b).2 ((valuation_le_inv_height x valSubring3 i).trans_eq hBSpec.symm))
    rw [← hValBEqHeight, show ht x valSubring3 = _ from hBSpec.symm, ← map_zpow₀, ← map_zpow₀, ← map_zpow₀, height_conductor_bound_iff_inv_mul ((map_ne_zero _).2 (zpow_ne_zero c base_specialization)), height_conductor_bound_iff_inv_mul (zpow_ne_zero c base_specialization), ← map_inv₀, ← map_mul, ← mul_assoc]
    exact valuation_comparison_at_prime hDualDerivations hFramework2 hAdaptedBasisProps hLocalJacobianBound size2 f₀ f o d u u₀ e0 he m _
  refine ⟨fun h O d => ?_, fun h valSubring3 d₀ π₁ u₁ => ?_⟩
  · obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O d
    have l : max 1 (sInf (E (O.comap (algebraMap K N)))) ≤ e := max_le e0 (Nat.sInf_le ⟨e0, O, π, π₀, rfl, d, u, u₀, he⟩)
    have a := h _ (right_comap_of_algebraic d) π₀ u₀
    have hMaxInfPos : 0 < max 1 (sInf (E (O.comap (algebraMap K N)))) := lt_max_of_lt_left one_pos
    beta_reduce at a
    generalize max 1 (sInf (E (O.comap (algebraMap K N)))) = μ at l a hMaxInfPos
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_left ((ceilDiv_le_iff_le_mul e0).2 (((ceilDiv_le_iff_le_mul hMaxInfPos).1 le_rfl).trans (Nat.mul_le_mul_right (m ⌈/⌉ μ) l))) m)
    refine (lc rfl d u u₀ e0 he).2 ?_
    rw [hr, pow_add, ← mul_assoc, mul_comm]
    exact a.smul (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' u₀.2.1.le r))
  · have := d₀.1
    obtain ⟨O, d, rfl⟩ := exists_dvr_extension_of_finite_separable (N := N) valSubring3
    obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩
    obtain ⟨e0, O', π, π₀, o, d', u, u₀, he⟩ := Nat.sInf_mem (s := E (O.comap (algebraMap K N))) ⟨e, e0, O, π, π₀, rfl, ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩, u, u₀, he⟩
    beta_reduce
    rw [max_eq_right e0]
    exact (lc o d' u u₁ e0 (((valuation_comap_isEquiv o).eq_iff.2 (le_antisymm (u₀.2.2 _ u₁.2.1) (u₁.2.2 _ u₀.2.1))).trans he)).1 (h O' d')
end UniformPoints2.RamificationComparison.P
