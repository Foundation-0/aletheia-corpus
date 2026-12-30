import AbcConjecture.NumberFields.Effective.Fiber.Statement
import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Forms
import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight

open scoped NNReal BigOperators

namespace AbcNumberFields.E.Fiber.FiberCurveBound.FibFinAux1
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem sum_lev (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, lev a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold Heights.lev
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem mass_eq (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    mass n κ a = κ * ∑ l ∈ Finset.range n, (lev a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (sum_lev n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h
  rw [h, Heights.mass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem massSub : MassSub := by
  intro n κ a a' hκ il
  simp only [mass_eq]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (lev a l : ℝ) - lev a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (il l).1)
  have h1 : ∀ l ∈ Finset.range n, (lev a l : ℝ) - lev a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (il l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((lev a l : ℝ) - lev a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

theorem fibFin (hoff : OffNodesOfAdmissible) : FibFin := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.Off (qq s) := hoff F s hs
  have RR : F.E.RR = k * ρ := by
    simp only [HarderNarasimhan.Data.RR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨Arith.fin_fib F.E.toData F.E.fin (qq s), ?_, ?_, ?_⟩
  · have h := PointEval.intLab_fib F.E off
    rw [RR] at h
    exact h
  · show (F.E.fib (qq s)).mean = k * y.mean
    rw [PointEval.mean_fib F.E off]
    have e : ∀ v, (F.E.z v).mean = y.mean := fun v => by
      rw [F.lab v]
      exact LeveledPartitionPartyModel.mean_mv A.toLeveledPartitionPartyModel (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.fiberHeight F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.D_mv (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, RR, F.H_eq] at h
    show d.D (F.E.fib (qq s)) ≤ _
    unfold Datum.tot
    push_cast at h ⊢
    linarith

end AbcNumberFields.E.Fiber.FiberCurveBound.FibFinAux1
