/- Reading edition
Uses integrality of nonpositive Laurent coefficients to establish componentwise
regularity, local ring membership after clearing poles, and integrality of evaluations at
marked points.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing WithZero
open scoped Classical LaurentSeries
namespace LaurentIntegrality
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem val_eq_exp_neg_one_of_order_one2 {P : Place2 K L} {u : L} (h : P.ord2 u = 1) : P.1 u = exp (-1) := by
  have u0 : u ≠ 0 := fun e => by simp [e, Place2.ord2] at h
  rw [P.v_eq_sum_V u0, h]

theorem le_one_of_ne_pole2 {P x : Place2 K L} {k : ℕ} {z : L} (hz : z ∈ riemannRochSpace (k • point2 x)) (h : P ≠ x) : P.1 z ≤ 1 := by
  simpa [Finsupp.single_eq_of_ne h] using mem_riemann_roch_iff_valuation_le.1 hz P

theorem abs_le_exp_of_mem {x : Place2 K L} {k : ℕ} {z : L} (hz : z ∈ riemannRochSpace (k • point2 x)) : x.1 z ≤ exp (k : ℤ) := by
  simpa using mem_riemann_roch_iff_valuation_le.1 hz x

theorem coeff_map_smul (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (l : ℤ) : (J (a • z)).coeff l = a * (J z).coeff l := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

variable [IsAlgClosed K] [hasGraphSizeBound K L]

theorem eq_zero_of_integral_vanishing {y : L} (h : ∀ P : Place2 K L, P.1 y ≤ 1) {P : Place2 K L} (hP : P.1 y < 1) : y = 0 := by
  have : y ∈ riemannRochSpace (-point2 P) := mem_riemann_roch_iff_valuation_le.2 fun R => by
    rcases eq_or_ne R P with rfl | c
    · simpa using DivisorTheory.lt_one_iff_le_exp_neg_one.1 hP
    · simpa [Finsupp.single_eq_of_ne c] using h R
  rwa [riemann_roch_eq_bot_of_degree_neg (by simp), Submodule.mem_bot] at this

variable [CharZero K] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → Place2 K L} {ν : MarkedReductionData W f Q} {i : Fin m}
  {k : ℕ} {z : L} (h : WithPoleWitness) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem mem_local_ring_after_clearing_pole (ht : ν.HasSimpleMarkedFibersAndDivisor) (hz : z ∈ riemannRochSpace (k • point2 (Q i))) (hV : z ∈ (ν.points9 i).1.V) :
    z * centerAt (Q i) f ^ k ∈ markedSubring ν i := by
  obtain ⟨⟨o, u, -⟩, -, p, -⟩ := h.hExistsPoint K L W hW f m Q ν ht i
  obtain ⟨u1, huVal⟩ := (p _).1 u
  refine (p _).2 ⟨mul_mem hV (pow_mem u1 k), fun P hP => ?_⟩
  rw [map_mul, map_pow]
  rcases eq_or_ne P (Q i) with rfl | c
  · rw [val_eq_exp_neg_one_of_order_one2 o]
    refine (mul_le_mul_left (abs_le_exp_of_mem hz) _).trans_eq ?_
    rw [← exp_nsmul, ← exp_add]; simp
  · exact mul_le_one' (le_one_of_ne_pole2 hz c) (pow_le_one' (huVal P hP) k)

theorem mem_localization_iff (hz : z ∈ riemannRochSpace (k • point2 (Q i))) (hV : ∀ V ∈ residualTranscendenceLocus W f, z ∈ V.V) {U : ValuationSubring L}
    (hU : LiesOver3 W U) (hf : ¬ HasTranscendentalResidue K U f) (c : localizedCoordinateSubring W f U ≠ markedSubring ν i) : z ∈ localizedCoordinateSubring W f U :=
  h.locality K L W hW f ν.tr U hU hf z (fun b hb _ => hV _ hb) fun P hP => le_one_of_ne_pole2 hz fun e =>
    c (by rw [← hP, e]; exact (ν.centre i).symm)

theorem reduce_eq_zero_iff2 (ht : ν.HasSimpleMarkedFibersAndDivisor) {J : L →ₐ[K] K⸨X⸩} (hIndexJ : IsCompatibleExpansion (Q i) (centerAt (Q i) f) J)
    (hz : z ∈ riemannRochSpace (k • point2 (Q i))) (hV : ∀ V ∈ residualTranscendenceLocus W f, z ∈ V.V) (hc : ∀ l ≤ 0, W.valuation ((J z).coeff l) < 1) :
    ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 z = 0 := by
  obtain ⟨⟨-, u, o⟩, one, p, -⟩ := h.hExistsPoint K L W hW f m Q ν ht i
  obtain ⟨_, _, bV, hBasic, -⟩ := h.basic K L W hW
  have z0 := hV _ (ν.memCover i)
  have a0 : (ν.points9 i).2.1 ((ν.points9 i).1.reduce2 z) < 1 := by
    have := ((h.hPairBounds2 K L W hW f m Q ν ht i J hIndexJ _ (mem_local_ring_after_clearing_pole h hW ht hz z0)).2 (k + 1)).1 fun l hl => by
      have := ((h.hLaw2 K L _ _).2 J hIndexJ z).2.2 k (l - k)
      rw [zpow_natCast, sub_add_cancel] at this
      rw [this]
      exact hc _ (by omega)
    have u1 := ((p _).1 u).1
    rw [ResidualTranscendentalValuation.residue_mul2 _ z0 (pow_mem u1 k), ResidualTranscendentalValuation.reduce_pow5 _ u1, map_mul, map_pow, val_eq_exp_neg_one_of_order_one2 o, ← exp_nsmul,
      ← le_div_iff₀ exp_pos, ← exp_sub] at this
    refine DivisorTheory.lt_one_iff_le_exp_neg_one.2 (this.trans_eq ?_)
    congr 1; simp
  have hzMem : ∀ b : GoodReductionData L W, b.localizedCoordinateSubring f ≠ markedSubring ν i → z ∈ b.localizedCoordinateSubring f := fun b c =>
    mem_localization_iff h hW hz hV (hBasic b).1 ((hBasic b).2 f).1 c
  have reg : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.2.1 (b.1.reduce2 z) ≤ 1 := fun b hb => by
    by_cases c : b.localizedCoordinateSubring f = markedSubring ν i
    · rw [one b hb c]; exact a0.le
    · exact (((hBasic b).2 z).2.1.1 ((h.valuationBounds K L W hW f ν.tr _ (hBasic b).1).2.2.1 (hzMem b c))).2
  have zero : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.2.1 (b.1.reduce2 z) < 1 → b.1.reduce2 z = 0 := fun b hb hl => by
    have := (bV b.1).1
    exact eq_zero_of_integral_vanishing (fun P => reg ⟨b.1, P⟩ hb) hl
  have := h.connected K L W hW f ν.tr {V ∈ residualTranscendenceLocus W f | V.reduce2 z = 0} (fun _ a => a.1)
    ⟨_, ν.memCover i, zero _ (ν.memCover i) a0⟩ fun b b' hb hb' e => by
      by_cases c : b.localizedCoordinateSubring f = markedSubring ν i
      · rw [one b' hb' (e ▸ c), ← one b hb.1 c]; exact hb
      · have := ((h.valuationBounds K L W hW f ν.tr _ (hBasic b).1).2.2.2.2.2.2.2.1 _ (hBasic b').1).1 e z (hzMem b c)
        exact ⟨hb', zero b' hb' (((hBasic b').2 z).2.2.1 (this.2 (((hBasic b).2 z).2.2.2 ⟨hV _ hb.1, by
          rw [hb.2]; simp⟩))).2⟩
  exact fun V a => (this.ge a).2

theorem component_mem_of_integral_coeffs (ht : ν.HasSimpleMarkedFibersAndDivisor) {J : L →ₐ[K] K⸨X⸩} (hIndexJ : IsCompatibleExpansion (Q i) (centerAt (Q i) f) J)
    (hz : z ∈ riemannRochSpace (k • point2 (Q i))) (hc : ∀ l ≤ 0, (J z).coeff l ∈ W) : ∀ V ∈ residualTranscendenceLocus W f, z ∈ V.V := by
  obtain ⟨-, -, bV, -⟩ := h.basic K L W hW
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  choose a ha using fun V => (bV V).2.1 z
  obtain ⟨V₀, h₀, hMax⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  have key : ∀ (c : K) V, c * a V ∈ W → c • z ∈ V.V := fun c V e => by
    rw [← V.V.valuation_le_one_iff, Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, V.V.valuation_le_one_iff]
    exact (V.above _).2 e
  rcases le_or_gt (W.valuation (a V₀)) 1 with c | c
  · intro V hV
    simpa using key 1 V (by rw [one_mul, ← W.valuation_le_one_iff]; exact (hMax V hV).trans c)
  have p := zero_lt_one.trans c
  have a0 : a V₀ ≠ 0 := fun e => by simp [e] at p
  refine absurd (reduce_eq_zero_iff2 h hW ht hIndexJ (Submodule.smul_mem _ (a V₀)⁻¹ hz) (fun V hV => key _ V ?_)
    (fun l hl => ?_) V₀ h₀) (V₀.reduce_ne_zero_iff.2 ?_)
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ p]; exact hMax V hV
  · rw [coeff_map_smul, map_mul, map_inv₀, inv_mul_lt_one₀ p]
    exact ((W.valuation_le_one_iff _).2 (hc l hl)).trans_lt c
  · rw [Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one]

end LaurentIntegrality
open LaurentIntegrality

theorem main_estimate (h : WithPoleWitness) : CurveHeightHypotheses.IsogenyLiftStatement := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J hIndexJ k z hz hc
  have hV := component_mem_of_integral_coeffs h hW ht hIndexJ hz hc
  refine ⟨mem_local_ring_after_clearing_pole h hW ht hz (hV _ (ν.memCover i)), fun j => ?_⟩
  rcases eq_or_ne j i with rfl | c
  · rcases le_or_gt ((Q j).1 z) 1 with e | e
    · have := ((h.hLaw2 K L _ _).2 J hIndexJ z).2.1 0 e
      rw [zpow_zero, mul_one] at this
      exact this ▸ hc _ (by simp)
    · rw [Place2.ev_eq_zero_of_one_lt _ e]; exact zero_mem _
  · obtain ⟨a, b⟩ := (h.basic K L W hW).2.2.2.2 (Q j)
    refine ((b z).2.1.1 ((h.valuationBounds K L W hW f ν.tr _ a).2.2.1 (mem_localization_iff (ν := ν) h hW hz hV a (b f).1 fun e =>
      c (ν.inj ?_)))).2
    exact (h.hExistsPoint K L W hW f m Q ν ht i).2.1 _ (ν.memCover j) ((ν.centre j).trans e)

end ArithmeticCore.Pipeline.CurveHeightHypotheses
