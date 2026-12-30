module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import AbcConjecture.Foundations.Places.VolumeMonotonicity
import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Sum
import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Primes
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
open Arith
variable {A : Arith} (d : Degree A) (C : ℝ)

def _root_.AbcFoundations.logPartOn (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def PointEvalLaw : Prop :=
  ∀ {k} (E : IntegerNodeData A k) (p : ℤ × ℤ) (ν : Twist A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.Off (qq p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.degTw ν (E.Gam (2 * E.RR)) + ht p * (nrm (E.fib (qq p)) ^ 2 - E.RR ^ 2) +
        (E.RR + (E.fib (qq p)).mean) * ∑ v, (E.R v - (E.z v).mean) * logPartOn (𝔓 v) (E.u v p) -
        C * E.RR ^ 2 * Real.log (2 * E.RR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.gainAt ℓ (E.u v p) (E.fib (qq p)) (E.z v) - d.Dnu ν (E.fib (qq p))) ∧
    ∀ v₀, E.gz v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.degTw ν (E.Gam (2 * E.RR)) + ht p * (nrm (E.fib (qq p)) ^ 2 - E.RR ^ 2) +
        (E.RR + (E.fib (qq p)).mean) * (∑ v, (E.R v - (E.z v).mean) * logPartOn (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).mean) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.RR ^ 2 * Real.log (2 * E.RR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.gainAt ℓ (E.u v p) (E.fib (qq p)) (E.z v) +
        d.bInf (E.fib (qq p)) (E.z v₀) E.RR (E.R v₀) (p.2 / p.1) - d.Dnu ν (E.fib (qq p))

private theorem log_two_mul_nonneg (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem pointEvalLaw : ∀ᶠ C in atTop, d.PointEvalLaw C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have margin := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.RR : ℝ)) (log_two_mul_nonneg E.RR))
  refine ⟨?_, fun v hv h => ?_⟩
  · have sum := PointEval.sum_le d E ν hc hp hd hν (fun _ => 0) fun _ => PointEval.vol_Gam_le d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [logPartOn]
    linarith
  · have sum := PointEval.sum_le d E ν hc hp hd hν _ fun _ => PointEval.vol_Gam_le_bFin d E hp hv h
    rw [PointEval.sum_bFin d (PointEval.intLab_fib E hp)] at sum
    simp only [logPartOn]
    linarith

section Nodes
variable {k : ℕ} (E : IntegerNodeData A k) {p : ℤ × ℤ}

private theorem abs_gz_le (v : Fin k) (i j : Fin 2) : |E.gz v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.gz v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem one_le_H (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.gz v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((abs_gz_le E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem RR_eq_zero_or_one_le : E.RR = 0 ∨ (1 : ℝ) ≤ E.RR ∧ (1 : ℝ) ≤ E.H := by
  refine E.RR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast one_le_H E v⟩

private theorem abs_add_mul_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem log_u_le (hc : IsCoprime p.1 p.2) (hp : E.Off (qq p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast PointEval.one_le_max hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast one_le_H E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    abs_add_mul_le (abs_gz_le E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (abs_gz_le E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (PointEval.u_ne_zero E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem exists_det (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.gz v 0 0 * E.gz w 0 1 - E.gz v 0 1 * E.gz w 0 0 ≠ 0 := fun e => E.apart h <| by
    simp only [E.cast, intCastMatrix₂, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.gz v 0 0 * E.gz w 0 1 - E.gz v 0 1 * E.gz w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := abs_add_mul_le (abs_gz_le E v 0 0) (abs_gz_le E w 0 1) (abs_gz_le E v 0 1)
      ((abs_neg _).trans_le (abs_gz_le E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => PointEval.dvd_det hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem exists_share (hc : IsCoprime p.1 p.2) (hp : E.Off (qq p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ logPartOn (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.gainAt ℓ (E.u v p) y z ≤
        A.gain (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (nrm z.ctr * nrm y.ctr) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := PointEval.exists_share (PointEval.u_ne_zero E hp)
    (mul_nonneg zero_le_two (log_two_mul_nonneg E.H)) (exists_det E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disj, mem, lost⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← PointEval.sum_log_eq all, Finset.sum_union disj, logPartOn]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (PointEval.abs_gainAt_le ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [gain_eq_sum (PointEval.u_ne_zero E hp v) y z _ all, Finset.sum_union disj]
    linarith [mul_le_mul_of_nonneg_right lost (mul_nonneg (nrm_nonneg z.ctr) (nrm_nonneg y.ctr))]

variable {d C} in
private theorem GamLaw.le_degTw (h : d.GamLaw C) (ν : Twist A) :
    -∑ v, d.Dnu ν (E.z v) - 4 * C * (E.RR ^ 2 * Real.log (2 * E.H) + E.RR ^ 2 * Real.log (2 * E.RR)) ≤
      d.degTw ν (E.Gam (2 * E.RR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases RR_eq_zero_or_one_le E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem middle_le (hp : E.Off (qq p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * nrm (E.fib (qq p)).ctr ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (nrm (E.fib (qq p)) ^ 2 - E.RR ^ 2) +
      (E.RR + (E.fib (qq p)).mean) * ∑ v, (E.R v - (E.z v).mean) * ln v := by
  have RR : (E.RR : ℝ) = k * R := by simp [HarderNarasimhan.Data.RR, hR]
  have inner : t * (E.RR - (E.fib (qq p)).mean) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mean) * ln v := by
    rw [PointEval.mean_fib E hp, HarderNarasimhan.Data.RR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (PointEval.abs_mean_le (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (PointEval.abs_mean_le (PointEval.intLab_fib E hp))
  have outer := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [Fil.norm_centered_sq (show mass (A.M.Sub Unit) = 1 from A.mass)]
  rw [RR] at outer range ⊢
  linarith
end Nodes

theorem fiberHeightLaw : ∀ᶠ C in atTop, d.FiberHeightLaw C := by
  obtain ⟨C₁, gam, h₁⟩ := (d.gamLaw.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.pointEvalLaw.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := gam.le_degTw E (Twist.triv A)
  have main := (star E p (Twist.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (nrm (E.fib (qq p))))
  simp only [logPartOn, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Dnu_triv] at low main
  rw [← ht] at height
  rcases RR_eq_zero_or_one_le E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have logH : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.RR) := Real.log_le_log (by positivity) (by nlinarith)
  have logR : Real.log (2 * E.RR) ≤ Real.log (2 * E.H * E.RR) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.RR : ℝ)
  linarith [mul_le_mul_of_nonneg_left logH (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left logR (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left logR (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((log_two_mul_nonneg E.RR).trans logR))]

private theorem le_errorTerm {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ twistedFiberError C k R H := by
  have cube : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (log_two_mul_nonneg H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (log_two_mul_nonneg (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [twistedFiberError, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right cube (mul_nonneg h₁ X)]

theorem twistedFiberLaw : ∀ᶠ C in atTop, d.TwistedFiberLaw C := by
  obtain ⟨C₁, gam, h₁⟩ := (d.gamLaw.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.pointEvalLaw.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have RR : E.RR = k * R := by simp [HarderNarasimhan.Data.RR, hR]
  obtain ⟨𝔓, hd, share⟩ := exists_share E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hℓ' => hν ℓ hℓ' v ((share v).1 ℓ hℓ)
  have low := gam.le_degTw E ν
  have err := RR ▸ le_errorTerm h₁ h₂ hC k R E.H
  have logH := log_two_mul_nonneg E.H
  have norms : ∀ v, nrm (E.z v).ctr * nrm (E.fib (qq p)).ctr ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (PointEval.norm_centering_le_of_isIntegerLabel (E.int v)) (PointEval.norm_centering_le_of_isIntegerLabel (PointEval.intLab_fib E hp)) (nrm_nonneg _) (by positivity)
    rw [hR, RR, Nat.cast_mul] at this
    linarith
  have gains : ∑ v, ∑ ℓ ∈ 𝔓 v, A.gainAt ℓ (E.u v p) (E.fib (qq p)) (E.z v) ≤
      ∑ v, A.gain (E.u v p) (E.fib (qq p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (norms v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln prox : Fin k → ℝ, (∀ v, 0 ≤ prox v) →
      (∀ v, ht p - prox v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * nrm (E.fib (qq p)).ctr ^ 2 - 4 * k * R ^ 2 * ∑ v, prox v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (nrm (E.fib (qq p)) ^ 2 - E.RR ^ 2) + (E.RR + (E.fib (qq p)).mean) *
          (∑ v, (E.R v - (E.z v).mean) * logPartOn (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).mean) * ln v) := by
    intro ln prox pos h
    have := middle_le E hp hR (ht p) (ln := fun v => logPartOn (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => prox v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have prox : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hv h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) prox
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have gain := (le_abs_self _).trans (abs_gain_le (PointEval.u_ne_zero E hp v) (E.fib (qq p)) (E.z v))
    have err := le_errorTerm (C := C) le_rfl le_rfl (by linarith) k R E.H
    have cube : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) logH
    linarith [mul_le_mul_of_nonneg_right (log_u_le E hc hp v)
        (mul_nonneg (nrm_nonneg (E.z v).ctr) (nrm_nonneg (E.fib (qq p)).ctr)),
      mul_le_mul_of_nonneg_left (norms v) logH, mul_le_mul_of_nonneg_right cube X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [IntegerNodeData.u, hv]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ PointEval.u_ne_zero E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, PointEval.ht_of_lt h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using prox v
    have main := inf v₀ hv h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.bInf (E.fib (qq p)) (E.z v₀) (k * R) R = d.bInf _ _ E.RR (E.R v₀) by rw [RR, hR]]
    linarith

end Degree
end AbcFoundations
