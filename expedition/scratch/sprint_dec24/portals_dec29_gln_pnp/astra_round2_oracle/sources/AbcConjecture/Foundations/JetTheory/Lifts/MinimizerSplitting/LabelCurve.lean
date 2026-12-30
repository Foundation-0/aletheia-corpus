module

public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.UpperBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

section Curve
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem inRange_of_intLab {z : M.F} {R : ℕ} (h : HarderNarasimhan.IsIntegerLabel z R) : InRange z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have : ((R : ℤ) : ℝ) + 1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)

theorem dist_intPart (hM : M.mass = 1) (R : ℕ) (z : M.F) : dist z (HarderNarasimhan.intPart R z) ≤ dist z (z.clip R) + 1 := by
  have hm : mass (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.clip R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, HarderNarasimhan.intPart] using Fil.dist_round (θ := 0) one_pos (z.clip R)

def intData {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : HarderNarasimhan.Data M k where
  g v := HarderNarasimhan.nodeMat (c v : OnePoint K)
  det v := nodeMat_det (c v)
  apart := nodeMat_apart h
  z v := HarderNarasimhan.intPart R (z v)
  R _ := R
  int v := HarderNarasimhan.intLab_intPart R (z v)

variable [Infinite K] {hM : M.mass = 1}

theorem degree_hn_le_sq_div_four (hM : M.mass = 1) {k : ℕ} (D : HarderNarasimhan.Data M k) : D.hn.dg ≤ (D.RR : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := nrm (D.hn.fib (0, 1))
  have fib : ∀ p ≠ 0, nrm (D.hn.fib p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _), ← D.hn.genericProduct_self hp, ← D.hn.genericProduct_self pt]
  have con : ∀ v, D.hn.conInt (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (HarderNarasimhan.conInt_bounds (D.det v) D.hn _ _ (D.int v)).2.trans ((le_abs_self _).trans ((abs_coneInner_le _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((inRange_of_intLab (D.int v)).nrm_le hM).1 (nrm_nonneg _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.degree_harderNarasimhan
  rw [HarderNarasimhan.Data.Deg, D.hn.genericProduct_self pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← HarderNarasimhan.Data.RR] at sum
  nlinarith [sq_nonneg (D.RR - 2 * N)]

theorem exists_harderNarasimhan_curve (L : CurveLat M hM) {k : ℕ} (D : HarderNarasimhan.Data M k) : ∃ h : Fil L.S,
    (∀ s, L.evF s h = D.hn.fib (s, 1)) ∧ InRange h D.RR ∧ L.dgF h ≠ ∞ ∧ (L.dgF h).toReal ≤ (D.RR : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.evF s h = D.hn.fib (s, 1) := fun s => Fil.ext (funext (ev s))
  refine ⟨h, fib, (L.inRange_evalFil 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact inRange_of_intLab (D.intLab_fib (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (degree_hn_le_sq_div_four hM D)))
end Curve

theorem exists_curve_near_family {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {hM : M.mass = 1} (L : CurveLat M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).clip R) ≤ τ)
    (hβ : ∀ s, dist (hZ p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : Fil L.S, InRange χ R ∧ L.dgF χ ≠ ∞ ∧ (L.dgF χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.evF (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := intData _ hc R fun v : Fin k => Φ (v : ℕ)
  have RR : (D.RR : ℝ) = k * R := by simp [HarderNarasimhan.Data.RR, D, intData]
  obtain ⟨h, fib, range, fin, dg⟩ := exists_harderNarasimhan_curve L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [RR, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.degreeFil_smul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.degreeFil_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [RR]; ring)
  · have lip : dist (hZ p (fun v : Fin k => (v : ℕ)) D.z s) (hZ p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (lipschitz_dist_integerNodeFiber_le p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (dist_intPart hM R _).trans (add_le_add_left (clip _) 1)
    have unscale : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.evalFil_smul, fib, ← integerNodeFiber_eq_fib p hc hM D (fun _ => rfl) s, unscale, HCone.dist_smul, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (hZ p (fun v : Fin k => (v : ℕ)) D.z s)
      (hZ p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end AbcFoundations.JetTheory.MinimizerSplitting
