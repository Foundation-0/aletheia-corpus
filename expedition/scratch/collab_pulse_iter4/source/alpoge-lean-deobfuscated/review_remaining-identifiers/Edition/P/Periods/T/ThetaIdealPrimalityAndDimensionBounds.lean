/- Reading edition
Proves primality of the theta vanishing ideal and establishes linear dependence modulo
that ideal for sufficiently large families of homogeneous polynomials.
-/

import P.AdditionalResults.S.SharedTwoModuleBaseHub
import P.Periods.T.ThetaSeriesRatiosSeparatePoints
import P.Periods.T.ThetaRelationsAnnihilateJets
import P.Periods.T.ThetaHeightAtDivisionPoints
import P.Periods.T.ThetaSectionGridNonvanishing

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

variable {L : Type} [Field L]

private theorem mem_theta_ideal_iff2 {i : L →+* ℂ} {P : MvPolynomial (ThetaCharacteristic g M) L} :
    P ∈ thetaRelationIdeal L i Ω M ↔ ∀ z, eval (thetaSeries M Ω z) (map i P) = 0 := by
  rw [thetaRelationIdeal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

theorem theta_ideal_is_prime (i : L →+* ℂ) (h : sourceSiegel Ω) : (thetaRelationIdeal L i Ω M).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using mem_theta_ideal_iff2.1 e 0, fun {P Q} e => ?_⟩
  have d (P : MvPolynomial (ThetaCharacteristic g M) ℂ) : Differentiable ℂ fun z => eval (thetaSeries M Ω z) P :=
    fun z => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).differentiableAt.comp z
      (differentiable_pi.2 (differentiable_theta_series h) z)
  simp only [mem_theta_ideal_iff2, map_mul, mul_eq_zero] at e ⊢
  by_contra o
  rw [not_or] at o
  have n := MeasureTheory.measure_union_null (volume_zero_set_eq_zero (d (map i P)) fun k => o.1 (congrFun k))
    (volume_zero_set_eq_zero (d (map i Q)) fun k => o.2 (congrFun k))
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty (MeasureTheory.measure_mono_null (fun z _ => e z) n)

theorem variable_not_mem_theta_ideal (i : L →+* ℂ) (h : sourceSiegel Ω) (c : ThetaCharacteristic g M) : X c ∉ thetaRelationIdeal L i Ω M := by
  exact fun e => theta_series_ne_zero h c (funext fun z => by simpa using mem_theta_ideal_iff2.1 e z)

private theorem exists_preimage_theta_phase (z : AlgebraicThetaPoint g (M * k) L) (hM : M ≠ 0) (hk : k ≠ 0) (b : LayeredIndex (Fin g) M) :
    ∃ φ, z.i φ = thetaCharacteristicPhase b := by
  obtain ⟨ζ, e⟩ := z.root
  refine ⟨ζ ^ (k ^ 2 * ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)), ?_⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have k₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [map_pow, e, ← zpow_natCast, ← ex_int_mul, thetaCharacteristicPhase]
  congr 1
  simp only [dotProduct, hcLe2, point2]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem homogeneous_eval_theta_law (h : CellAssignment Ω) (h₂ : Even M) {Q : MvPolynomial (LayeredIndex (Fin g) M) ℂ}
    (hQ : Q.IsHomogeneous k) : IsWeightedAutomorphic M Ω k fun a => eval (fun b => thetaCharacteristicPhase b * trivialAbelianVariety M Ω a b) Q :=
  IsWeightedAutomorphic.eval (w := 1) (fun b => (IsWeightedAutomorphic.const (thetaCharacteristicPhase b)).mul (isSection_theta_const h h₂ b)) hQ

private theorem descend_linear_relation (i : L →+* ℂ) {α β : Type} [Fintype α] {v : α → β → L} {w : α → ℂ} {a : α}
    (w₀ : w a ≠ 0) (hw : ∀ l, ∑ a, w a * i (v a l) = 0) : ∃ c : α → L, c a ≠ 0 ∧ ∀ l, ∑ a, c a * v a l = 0 := by
  let := i.toAlgebra
  obtain ⟨f, hf⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff L (w a)).1 w₀)
  refine ⟨fun a => f (w a), hf, fun l => ?_⟩
  rw [← map_zero f, ← hw l, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, mul_comm (w a), ← smul_eq_mul, ← map_smul]
  rfl

theorem linear_dependence_mod_theta_ideal [NumberField L] (z : AlgebraicThetaPoint g (M * k) L) (hM : M ≠ 0) (h₂ : Even M) (hk : k ≠ 0)
    {α : Type} [Fintype α] {G : α → MvPolynomial (ThetaCharacteristic g M) L} (hG : ∀ a, (G a).IsHomogeneous k)
    (hc : (k * M ^ 2) ^ g < Fintype.card α) : ∃ c : α → L, c ≠ 0 ∧ ∑ a, c a • G a ∈ thetaRelationIdeal L z.i z.Ω M := by
  choose φ hφ using exists_preimage_theta_phase z hM hk
  choose x hx _ using theta_height_at_division_points g M (M * k) L z (mul_ne_zero hM hk) (dvd_mul_right M k)
  choose κ hKappaNorm hx using hx
  have value (l) {P : MvPolynomial (ThetaCharacteristic g M) L} (hP : P.IsHomogeneous k) :
      eval (fun b => thetaCharacteristicPhase b * trivialAbelianVariety M z.Ω (scaledShiftPoint (M * k) l) b) (map z.i P) =
        κ l ^ k * z.i (eval (φ * x l) P) := by
    rw [map_eval, ← eval_smul_of_isHomogeneous (hP.map z.i), hx l]
    congr 2
    funext b
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, map_mul, hφ, smul_eq_mul]
    ring
  obtain ⟨w, hw, a, w₀⟩ := Fintype.not_linearIndependent_iff.1 fun li => hc.not_ge (by
    simpa using IsWeightedAutomorphic.card_le_of_linearIndependent2 z.siegelProof h₂ hM hk (fun a => homogeneous_eval_theta_law z.siegelProof h₂ ((hG a).map z.i)) li)
  obtain ⟨c, c₀, e⟩ := descend_linear_relation z.i (v := fun a l => eval (φ * x l) (G a)) w₀ fun l =>
    mul_left_cancel₀ (pow_ne_zero k (hKappaNorm l)) (by
      simpa only [value l (hG _), Finset.mul_sum, mul_left_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero] using congrFun hw (scaledShiftPoint (M * k) l))
  have hP : (∑ a, c a • G a).IsHomogeneous k := (homogeneousSubmodule _ L k).sum_mem fun a _ =>
    (homogeneousSubmodule _ L k).smul_mem _ (hG a)
  refine ⟨c, fun o => c₀ (congrFun o a), mem_theta_ideal_iff2.2 fun w => ?_⟩
  have zero : (fun a => eval (fun b => thetaCharacteristicPhase b * trivialAbelianVariety M z.Ω a b) (map z.i (∑ a, c a • G a))) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (homogeneous_eval_theta_law z.siegelProof h₂ (hP.map z.i)).exists_torsion_representation z.siegelProof h₂
      (mul_ne_zero hM hk) dvd_rfl o
    refine hl ?_
    rw [value l hP, show eval (φ * x l) (∑ a, c a • G a) = 0 by simpa [smul_eval] using e l, map_zero,
      mul_zero]
  obtain ⟨P, hper⟩ := z.siegelProof.exists_differential_equiv_rat
  obtain ⟨t, rfl⟩ := P.surjective w
  obtain ⟨d, -, hd⟩ := exists_common_theta_series_factor (M := M) z.siegelProof t
  rw [hper, show thetaSeries M z.Ω (remaining_condition z.Ω t) = d • fun b => thetaCharacteristicPhase b * trivialAbelianVariety M z.Ω t b from
    funext fun b => (hd b).trans (mul_assoc ..), eval_smul_of_isHomogeneous (hP.map z.i), congrFun zero t,
    Pi.zero_apply, mul_zero]

end PeriodLatticeRealization
