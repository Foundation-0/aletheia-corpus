import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality

namespace Numerators

theorem val_const_mul {A : Host} {n : ℕ} (K : Ctx A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.O) * K.val f := by
  simp only [Ctx.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem exp_le {A : Host} {n : ℕ} {K : Ctx A n} (hK : K.Nums) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hQ'0 : (0 : ℝ) < (Q' : ℝ) := (hK.pow_pos' 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.J_pos (hK.pow_pos' 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' hQ'0).2 h).trans (div_le_div_of_nonneg_left hK.J_pos.le (hK.pow_pos' 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.mul_div_le hK.J_pos.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end Numerators

theorem numeratorsOf : NumeratorsOf := by
  classical
  intro A T K a Q' M occ y e hK hQ hocc hι hV
  have hN := hK.num
  have hq0 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hlog : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.express (Fin occ.length × T.ι) (fun p => y (occ.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hocc hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ occ then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ occ, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + lh (y v l)) := by
    intro v hv l
    have hs := (List.mem_iff_get.1 hv).choose_spec
    have := hc' ((List.mem_iff_get.1 hv).choose, l)
    simp only [hs] at this
    simp only [d, hv, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := Numerators.exp_le hN hQ hq0 (e v l) (hV.adm v l).2
    by_cases hv : v ∈ occ
    · exact ((hd v hv l).2.2 I).trans hx
    · simp only [d, hv, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.Mx l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.mx l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.J_pos.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.Mx l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 hlog
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.Mx l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hv => ?_, fun v hv l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.Mx l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.Mx l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.Mx l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.Mx l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg hq0.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.Mx l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases hv : v ∈ occ
      · exact (hd v hv l).2.1 hy
      · funext I
        simp only [d, hv, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v hv
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v hv l).1
    rw [Numerators.val_const_mul, ← h1]
    push_cast
    ring

end AbcNumberFields.DegreeFree.Layer.Bounded
