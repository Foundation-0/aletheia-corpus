module

public import AbcConjecture.Foundations.Places.FiltrationHeights

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.NodeGain
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {k : ℕ}

structure Equal (d : Degree A) (E : Arith.IntegerNodeData A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  gz : ∀ v, E.gz v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, nrm (E.z v).ctr = n₀

variable {E : Arith.IntegerNodeData A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

namespace Equal

theorem u_eq (h : Equal d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [Arith.IntegerNodeData.u, h.gz]

theorem off (h : Equal d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.Off (qq p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.lin v (qq p) = p.1 + (v : ℕ) * p.2 := by simp [HarderNarasimhan.Data.lin, E.cast, h.gz, intCastMatrix₂, qq]
  rw [this]
  positivity

theorem sum_gain_le (h : Equal d E ρ D₀ n₀) (hF : d.TwistedFiberLaw C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (cop : IsCoprime p.1 p.2) : ∑ v, A.gain (E.u v p) (E.fib (qq p)) (E.z v) ≤
      A.gain p.1 (E.fib (qq p)) (E.z 0) +
        k * (ht p * n₀ * nrm (E.fib (qq p)).ctr + twistedFiberError C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range cop (h.off h₁ h₂) (by simp [Arith.Twist.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.u_eq 0]
  simpa [mul_add] using tail

theorem sum_height (h : Equal d E ρ D₀ n₀) : ∑ v, d.Dnu (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.Dnu_triv, h.height]
end Equal

theorem ht_left {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem ht_right {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]

theorem max_log_sub_log_eq_zero {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))

theorem Equal.fin (h : Equal d E ρ D₀ n₀) (hF : d.TwistedFiberLaw C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * nrm (E.fib (qq (u, 1))).ctr ^ 2 - k * (Real.log u * n₀ * nrm (E.fib (qq (u, 1))).ctr) +
      d.D (E.fib (qq (u, 1))) - (k + 1) * D₀ - (k + 1) * twistedFiberError C (k + 1) ρ E.H ≤
    A.gain u (E.fib (qq (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.off h₁ one_pos)
    (by simp [Arith.Twist.triv])).1
  have gains := h.sum_gain_le hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have prox : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [ht_left (by omega)]
      exact max_log_sub_log_eq_zero (by omega) (by rw [h.u_eq]; simp)
  rw [prox, h.sum_height, d.Dnu_triv] at main
  rw [ht_left (by omega)] at main gains
  linarith

theorem Equal.inf (h : Equal d E ρ D₀ n₀) (hF : d.TwistedFiberLaw C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * nrm (E.fib (qq (1, u))).ctr ^ 2 - k * (Real.log u * n₀ * nrm (E.fib (qq (1, u))).ctr) +
      d.D (E.fib (qq (1, u))) - (k + 1) * D₀ - (k + 1) * twistedFiberError C (k + 1) ρ E.H ≤
    d.bInf (E.fib (qq (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.off one_pos h₂)
    (by simp [Arith.Twist.triv])).2.2 0 (by rw [h.gz, Matrix.one_fin_two]; simp) (by simp; omega)
  have gains := h.sum_gain_le hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.gain 1 (E.fib (qq (1, u))) (E.z 0) = 0 := by
    simpa using Arith.abs_gain_le one_ne_zero (E.fib (qq (1, u))) (E.z 0)
  have prox : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v hv => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 hv).2 (Fin.ext e)
        omega
      rw [ht_right (by omega)]
      exact max_log_sub_log_eq_zero (by omega) (by rw [h.u_eq]; nlinarith)
  rw [prox, h.sum_height, d.Dnu_triv] at main
  rw [ht_right (by omega)] at main gains
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main gains
  linarith

end AbcFoundations.Heights.NodeGain
