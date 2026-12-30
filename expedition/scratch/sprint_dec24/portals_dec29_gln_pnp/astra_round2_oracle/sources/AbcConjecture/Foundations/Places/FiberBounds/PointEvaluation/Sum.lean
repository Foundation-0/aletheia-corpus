module

public import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.LocalTorsion
public import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Volume

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace PointEval
open Arith HarderNarasimhan
variable {A : Arith} (d : Degree A) {k : ℕ} (E : IntegerNodeData A k) {p : ℤ × ℤ} (ν : Twist A) {𝔓 : Fin k → Finset Nat.Primes}

theorem step_le (hc : IsCoprime p.1 p.2) (hp : E.Off (qq p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.degTw ν (E.Gam (j + 1)) - d.degTw ν (E.Gam j) + FiniteLengthSystem.lg (E.Gam j) * ht p - 2 * mg (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        FiniteLengthSystem.lg ((E.fib (qq p)).step (E.RR - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.bAt ℓ ((E.fib (qq p)).step (E.RR - j))
        ((A.pl ℓ).nu ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.vol (E.Gam (j + 1)) (evRow p (j + 1)) ≤ d.degTw ν ((E.fib (qq p)).step (E.RR - j)) := by
  classical
  have vol := d.degTw_le_vol ν (evRow p (j + 1)) (word_Gam _ E.fin (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := degTw_mulLin_le d ν hc (word_Gam _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (le_tauAt_evRow ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, ker_evRow E hp, img_evRow E hp] at vol
  simp only [img_evRow E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      FiniteLengthSystem.lg ((E.fib (qq p)).step (E.RR - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).mean) * padicValInt ℓ (E.u v p) * FiniteLengthSystem.lg ((E.fib (qq p)).step (E.RR - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem sum_le (hc : IsCoprime p.1 p.2) (hp : E.Off (qq p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.RR, d.vol (E.Gam (j + 1)) (evRow p (j + 1)) ≤
      j * ht p * FiniteLengthSystem.lg ((E.fib (qq p)).step (E.RR - j)) + V j + 3 * mg (4 * E.RR + 1)) :
    d.degTw ν (E.Gam (2 * E.RR)) + ht p * (nrm (E.fib (qq p)) ^ 2 - E.RR ^ 2) +
      (E.RR + (E.fib (qq p)).mean) * ∑ v, (E.R v - (E.z v).mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.RR ^ 2 * Real.log (2 * E.RR) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.gainAt ℓ (E.u v p) (E.fib (qq p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.RR), V j -
      d.Dnu ν (E.fib (qq p)) := by
  have int := intLab_fib E hp
  set y := E.fib (qq p)
  set L := ∑ v, (E.R v - (E.z v).mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.bAt ℓ (y.step (E.RR - j))
    ((A.pl ℓ).nu ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.RR), ((d.degTw ν (E.Gam (j + 1)) - d.degTw ν (E.Gam j)) +
      ht p * (FiniteLengthSystem.lg (E.Gam j) - j * FiniteLengthSystem.lg (y.step (E.RR - j))) + FiniteLengthSystem.lg (y.step (E.RR - j)) * L -
      5 * mg (4 * E.RR + 1)) ≤ ∑ j ∈ Finset.range (2 * E.RR), (b j + V j + d.degTw ν (y.step (E.RR - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [step_le d E ν hc hp hd hν j, hV j hj, margin_mono₂ (show 2 * j + 1 ≤ 4 * E.RR + 1 by omega)]
  have gains : ∑ j ∈ Finset.range (2 * E.RR), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.gainAt ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [gainAt, b_eq_sum ℓ int _ ((A.pl ℓ).nu_ray_laws _ 0).2.1, ← Finset.mul_sum,
      sum_Ioc_eq_sum_range _ fun a => A.bAt ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.RR), d.degTw ν (y.step (E.RR - j)) = -d.Dnu ν y := by
    rw [d.Dnu_eq_sum ν (fin_fib _ E.fin _) int, neg_neg, sum_Ioc_eq_sum_range _ fun a => d.degTw ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * mg _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.degTw ν (E.Gam j), PP.Sub.eq_of_isEmpty (E.Gam 0) ⊥, d.degTw_bot,
    sum_length_Gamma_sub E hp, sum_length_step int, gains, height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at steps
  linarith [margin_le E.RR]

theorem vol_Gam_le (hc : IsCoprime p.1 p.2) (hp : E.Off (qq p)) {j : ℕ} (hj : j < 2 * E.RR) :
    d.vol (E.Gam (j + 1)) (evRow p (j + 1)) ≤
      j * ht p * FiniteLengthSystem.lg ((E.fib (qq p)).step (E.RR - j)) + 0 + 3 * mg (4 * E.RR + 1) := by
  have vol := vol_evRow_le d hc (word_Gam _ E.fin (j + 1))
  rw [img_evRow E hp] at vol
  linarith [margin_mono₂ (show j + 2 ≤ 4 * E.RR + 1 by omega), margin_nonneg₂ (4 * E.RR + 1)]

theorem vol_Gam_le_bFin (hp : E.Off (qq p)) {v : Fin k} (hv : E.gz v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.RR) :
    d.vol (E.Gam (j + 1)) (evRow p (j + 1)) ≤ j * ht p * FiniteLengthSystem.lg ((E.fib (qq p)).step (E.RR - j)) +
      (d.bFin (towerSub (E.z v) (E.R v)) (towerRow (p.2 / p.1) (E.R v)) ((E.fib (qq p)).step (E.RR - j)) -
        FiniteLengthSystem.lg ((E.fib (qq p)).step (E.RR - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * mg (4 * E.RR + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [IntegerNodeData.u, hv] using u_ne_zero E hp v
  have range : E.R v ≤ E.RR := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have vol := vol_evRow_le_bFin d h₀ h (E.fin v) (E.int v) (word_Gam _ E.fin (j + 1)) (Gamma_le_tensorDirectSum E hv _)
  rw [img_evRow E hp] at vol
  linarith [margin_mono₂ (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.RR + 1 by omega)]

theorem sum_bFin {y : A.M.F} {R' : ℕ} (hy : IsIntegerLabel y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.bFin (towerSub z R) (towerRow x R) (y.step (R' - j)) -
      FiniteLengthSystem.lg (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.bInf y z R' R x - (R' + y.mean) * ((R - z.mean) * Real.log |(x : ℝ)|) := by
  rw [Degree.bInf, sum_Ioc_eq_sum_range _ fun a => d.bFin (towerSub z R) (towerRow x R) (y.step a) -
    FiniteLengthSystem.lg (y.step a) * (z.mean * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_length_step hy]
  ring

end PointEval
end AbcFoundations
