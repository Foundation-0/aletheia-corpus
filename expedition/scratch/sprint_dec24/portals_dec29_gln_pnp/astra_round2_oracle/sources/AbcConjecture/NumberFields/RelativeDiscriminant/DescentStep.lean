import AbcConjecture.NumberFields.RelativeDiscriminant.Descent
import AbcConjecture.NumberFields.RelativeDiscriminant.DescentStep.Sizes

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht)

namespace StepDown

theorem ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤ height c := by
  unfold height
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (c k)]

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : AbcNumberFields.V.EffectiveHeightInequalities.Bounded g P) (hg : g ≤ g') :
    AbcNumberFields.V.EffectiveHeightInequalities.Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem size_mono {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : Locus σ r} {g g' : ℕ} (h : 𝓛.Size g)
    (hg : g ≤ g') : 𝓛.Size g' :=
  ⟨h.1.trans hg, fun i => bounded_mono (h.2.1 i) hg, fun i => bounded_mono (h.2.2 i) hg⟩

theorem hasRelation_mono {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : HasRelation e r t) (he : e ≤ e') (hr : r ≤ r') : HasRelation e' r' t := by
  obtain ⟨H, hH, hdeg, hc, hev⟩ := h
  exact ⟨H, hH, hdeg.trans he, fun α => (hc α).trans hr, hev⟩

theorem hasRelation_of_eq_zero {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ} {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : HasRelation e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [AbcVojtaHyperbolicity.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem linearIndependent_of_isTangentBasis {k : Type} [Field k] {d : ℕ} {𝓛 : Locus (Fin d) 0} {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (hv : IsTangentBasis 𝓛 c a v) : LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv.1, Pi.zero_apply] at h0
  simpa using h0

theorem gain_le {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJ0 : 0 ≤ J) (hv : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hA0 : 0 ≤ A := le_trans (div_nonneg hJ0 (by positivity)) hv
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hA0 hs1
  have hhalf : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCle : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_le_cube_mul {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (hterm : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C) (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (hJ : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hcard' : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have hM0 : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have hC3 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := Finset.sum_le_sum fun i _ => hterm i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right hcard' hM0
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem mul_le_div {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hJ : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast succ_mul_le_pow hG
  push_cast at h1 hJ
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := hJ

theorem le_of_pow_mul_le {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (hJ : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast le_pow_pow Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end StepDown

theorem stepDownOf : StepDownOf := by
  intro hSL hFL hTB hAR hSys hCH hGM hSym hTor k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize hstate hs hL hviol
    hJ
  have hC6 : 6 ≤ symbolSize d := StepDown.six_le_symbolSize d
  have hCd : 16 * d ^ 2 ≤ symbolSize d := StepDown.sq_le_symbolSize d
  have hMC : 4 * (n + 2) * symbolSize d ≤ stepLog d n L := (StepDown.le_stepLog d n L).2
  have hS0 : 0 ≤ scaleLoss (2 ^ 2 ^ stepLog d n L) k := le_trans zero_le_one ((hSL k).2 _).1
  obtain ⟨hJM, hJ1⟩ := StepDown.le_of_pow_mul_le (StepDown.one_le_height c) hS0 hJ
  have hJ0 : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, charCoeff k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact StepDown.hasRelation_of_eq_zero (t := charCoeff k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg hJ0 (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, hv⟩ := hTB k d 𝓛 c _ hstate
  obtain ⟨N, ξ, hN, hξ, hgain⟩ := hSym d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (symbolSize d) := le_max_left _ _
  have hg2 : symbolSize d ≤ max (2 ^ 2 ^ L) (symbolSize d) := le_max_right _ _
  have hsize' := StepDown.size_mono hsize hg1
  rcases hAR d k d _ N 𝓛 c _ v ξ le_rfl hsize' hstate hv fun i => StepDown.bounded_mono (hξ i) hg2 with
    hrel | harcs
  ·
    have hlev := StepDown.level_max_le hFL d n L
    exact StepDown.hasRelation_mono hrel hlev
      (StepDown.mul_le_div hlev (by linarith [StepDown.one_le_height c]) hS0 hJ)
  have hG := hgain k F x₀ 𝓛.s v hd hx0 hx1 (StepDown.linearIndependent_of_isTangentBasis hv) harcs
  obtain ⟨r, 𝓛', c', x, V, A, f, hr, hsr, h𝓛s, h𝓛size, hc', hAt, hxin, hxf, hxP⟩ :=
    hSys k d _ (symbolSize d) N 𝓛 c _ v ξ (by omega) hg2 hsize' hstate hv hξ hz
  have hCJ : 2 * ((n : ℝ) + 2) * (symbolSize d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * symbolSize d : ℕ) : ℝ) ≤ (stepLog d n L : ℝ) := by exact_mod_cast hMC
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (symbolSize d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * excess x₀ - symbolSize d :=
    StepDown.gain_le hs hJ0 hviol hCJ
  have hG' : LatticeGain x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine hGM k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (charCoeff k d x₀) (ξ i) ≠ 0} => aeval (charCoeff k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (charCoeff k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (charCoeff k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have hterm : ∀ l, ht (x l) ≤ (symbolSize d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + symbolSize d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (hCH k F d x₀ hd).2 _ P hP
  have hdd : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * symbolSize d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := StepDown.sum_le_cube_mul _ hterm hcard hC6 hCd hJ1
  have hC3 : 2 * symbolSize d ≤ symbolSize d ^ 3 := by
    have e : symbolSize d ^ 3 = symbolSize d * symbolSize d * symbolSize d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul hC6 hC6))
  have hrel := hTor k (symbolSize d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r 𝓛' c' x V A (ht x₀) (by omega)
    (StepDown.two_mul_le_two_pow d n L hL) hs hr (by omega) h𝓛s
    (StepDown.size_mono h𝓛size (StepDown.two_mul_max_add_one_le d L)) hAt (by rw [hc']; exact hJ) hsum hG'
  rw [hxin] at hrel
  exact hrel

end AbcNumberFields.Relative
