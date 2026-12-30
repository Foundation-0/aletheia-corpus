import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace CurveHeight

theorem one_le_supNorm {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ supNorm t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold supNorm at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem off {A : Host} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) {s : A.O}
    (hs : ∀ v, s ≠ N v) : C.E.Off ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.lin v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [HarderNarasimhan.Data.lin, C.E.cast v, C.gz v, intCastMatrix₂, FiberClasses.node, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem neg_sum_le (step : CurveA.TelescopeStep) (zero : CurveA.DegFinZero) {A : Host} {k : ℕ} (E : A.B.IntegerNodeData₂ k)
    (s : A.O) (hp : E.Off ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.deg ((E.Gam (j + 1)).map (evRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (CurveA.shiftGam E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end CurveHeight

open CurveHeight in
theorem curveHeight : CurveA.FiberObject → CurveA.HeightEqSum → CurveA.DegFinZero → CurveA.TelescopeStep →
    CurveA.TaylorImage → CurveA.GamLower → CurveHeight := by
  intro fiber sum zero step taylor gam A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := off C hs
  have hR : C.E.RR = k * R := by simp [HarderNarasimhan.Data.RR, C.range]
  have hx : (C.E.RR : ℝ) = k * R := by exact_mod_cast hR
  rw [Host.Curve.fib, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.D_nonneg (C.lab v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.RR with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, curveMargin, hk]
    simpa using hD
  · have tel := neg_sum_le step zero C.E s hp (2 * C.E.RR)
    have hw : A.B.toLeveledPartitionPartyModel.Word (C.E.Gam (2 * C.E.RR)) :=
      (C.E.word_hFam (fun v => (C.E.fin v).2) (2 * C.E.RR) (2 * C.E.RR)).2
    have tay := taylor A s (2 * C.E.RR) (C.E.Gam (2 * C.E.RR)) hw
    have gm := gam A C.E (2 * C.E.RR) ∅ h1 (by omega)
    simp only [C.lab, C.H_eq, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gm
    unfold CurveA.shiftGam at tel
    push_cast at tel tay gm
    rw [hx] at tel tay gm
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp [HarderNarasimhan.Data.RR] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (one_le_supNorm (C.E.one v)).trans (C.H_eq ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have hl2 := Real.log_two_gt_d9
    have hlog := log_one_add_le (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold curveMargin
    nlinarith

end AbcNumberFields.DegreeFree.Laws
