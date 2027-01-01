import Ising.Shared.DifferentialEquations.Frobenius.Definitions

/-!
# The leading term of an expansion (stage H1.3 of the asymptotic comparison)

A nonempty sum `Σ_{(μ,k) ∈ L} s^μ log^k s · G_{μ,k}(s)` with coefficients continuous at `0` is
asymptotic, as `s → 0⁺`, to `G_p(0) s^μ log^k s` for the pair `p = (μ, k) ∈ L` with the smallest
exponent `μ` and, among those, the largest power `k` of the logarithm.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- For `ε > 0` and every `j`, `s^ε log^j s → 0` as `s → 0⁺`. -/
theorem frob_lead_tendsto_rpow_mul_log_pow {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    Tendsto (fun s : ℝ ↦ s ^ ε * Real.log s ^ j) (𝓝[>] 0) (𝓝 0) := by
  have hδ : 0 < ε / (j + 1) := by positivity
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero hδ
  have h2 : Tendsto (fun s : ℝ ↦ s ^ (ε / (j + 1))) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (ε / (j + 1)) (Or.inr hδ.le)).tendsto
    rw [Real.zero_rpow hδ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s : ℝ ↦ (Real.log s * s ^ (ε / (j + 1))) ^ j * s ^ (ε / (j + 1)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.pow j).mul h2
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hpow : (s ^ (ε / (j + 1))) ^ (j + 1) = s ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    field_simp
  rw [← hpow]
  ring

/-- If `b < a`, or `a = b` and `j < k`, then `s^a log^j s / (s^b log^k s) → 0` as `s → 0⁺`. -/
theorem frob_lead_tendsto_ratio {a b : ℝ} {j k : ℕ} (h : b < a ∨ (a = b ∧ j < k)) :
    Tendsto (fun s : ℝ ↦ s ^ a * Real.log s ^ j / (s ^ b * Real.log s ^ k))
      (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun s : ℝ ↦ (Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ Real.log s ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    exact ⟨hs.1, (Real.log_neg hs.1 hs.2).ne⟩
  rcases h with h | ⟨rfl, h⟩
  · have := (frob_lead_tendsto_rpow_mul_log_pow (sub_pos.2 h) j).mul (hinv.pow k)
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [hev] with s ⟨hs, hl⟩
    have := Real.rpow_pos_of_pos hs b
    rw [Real.rpow_sub hs, inv_pow]
    field_simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have := hinv.pow (d + 1)
    rw [zero_pow (Nat.succ_ne_zero d)] at this
    refine this.congr' ?_
    filter_upwards [hev] with s ⟨hs, hl⟩
    have := Real.rpow_pos_of_pos hs a
    rw [inv_pow]
    field_simp
    ring

/-- **H1.3 (leading term).** For a nonempty finite set `L` of pairs `(μ, k)` and coefficients
`G_p` continuous at `0`, there is `p = (μ, k) ∈ L` (the lexicographic minimum of `(μ, -k)`) with
`frobExpSum L G s / (s^μ log^k s) → G_p(0)` as `s → 0⁺`. -/
theorem frobExpSum_lead (L : Finset (ℚ × ℕ)) (G : ℚ × ℕ → ℝ → ℝ) (hL : L.Nonempty)
    (hG : ∀ p ∈ L, ContinuousAt (G p) 0) :
    ∃ p ∈ L, Tendsto (fun s ↦ frobExpSum L G s / (s ^ ((p.1 : ℚ) : ℝ) * Real.log s ^ p.2))
      (𝓝[>] 0) (𝓝 (G p 0)) := by
  obtain ⟨p, hp, hmin⟩ := L.exists_min_image (fun q : ℚ × ℕ ↦ toLex (q.1, -(q.2 : ℤ))) hL
  refine ⟨p, hp, ?_⟩
  have hterm : ∀ q ∈ L, Tendsto (fun s ↦ s ^ ((q.1 : ℚ) : ℝ) * Real.log s ^ q.2 * G q s /
      (s ^ ((p.1 : ℚ) : ℝ) * Real.log s ^ p.2)) (𝓝[>] 0) (𝓝 (if q = p then G p 0 else 0)) := by
    intro q hq
    have hGq : Tendsto (G q) (𝓝[>] 0) (𝓝 (G q 0)) :=
      (hG q hq).tendsto.mono_left nhdsWithin_le_nhds
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
      refine hGq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      have h1 := Real.rpow_pos_of_pos hs.1 (q.1 : ℝ)
      have h2 := (Real.log_neg hs.1 hs.2).ne
      field_simp
    · simp only [hqp, ↓reduceIte]
      have hlt : ((p.1 : ℚ) : ℝ) < q.1 ∨ (((q.1 : ℚ) : ℝ) = p.1 ∧ q.2 < p.2) := by
        have := hmin q hq
        rw [Prod.Lex.toLex_le_toLex] at this
        rcases this with h | ⟨h1, h2⟩
        · left
          exact_mod_cast h
        · right
          refine ⟨by rw [h1], ?_⟩
          have : q.2 ≤ p.2 := by omega
          rcases this.lt_or_eq with h | h
          · exact h
          · exact absurd (Prod.ext (by simpa using h1.symm) h) hqp
      have := (frob_lead_tendsto_ratio hlt).mul hGq
      rw [zero_mul] at this
      refine this.congr' (Eventually.of_forall fun s ↦ ?_)
      ring
  have := tendsto_finsetSum L hterm
  simp only [Finset.sum_ite_eq', hp, ↓reduceIte] at this
  refine this.congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [frobExpSum, Finset.sum_div]

end Ising3D
