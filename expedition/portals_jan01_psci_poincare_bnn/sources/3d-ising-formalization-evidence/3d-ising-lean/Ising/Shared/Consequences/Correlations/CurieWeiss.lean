import Ising.Shared.Lattice.GibbsStates.CurieWeissLimit
import Ising.Shared.Lattice.GibbsStates.CurieWeissCalc

/-!
# The Curie–Weiss obstruction: statement C52 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- `tanh` is positive on `(0, ∞)`. -/
private theorem tanh_pos_of_pos (l : ℝ) (hl : 0 < l) : 0 < Real.tanh l := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hl) (Real.cosh_pos l)

/-- The derivative of `tanh` is `1 - tanh²`. -/
private theorem hasDerivAt_tanh_aux (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : Real.sinh / Real.cosh = Real.tanh := by
    funext y
    exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [he] at h
  convert h using 1
  have hc := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The Curie–Weiss pressure along the curve `β = l / tanh l`, `l > 0`. -/
private theorem pressure_div_tanh (l : ℝ) (hl : 0 < l) :
    curieWeissPressure (l / Real.tanh l) =
      Real.log 2 + (Real.log (Real.cosh l) - l * Real.tanh l / 2) := by
  have ht := (tanh_pos_of_pos l hl).ne'
  rw [curieWeissPressure_eq_of_isMax _ (by linarith [one_lt_div_tanh l hl]) l
    (log_cosh_sub_le_of_tanh l hl)]
  congr 2
  field_simp

/-- A local inverse of `l ↦ l / tanh l` near a point `l > 0`, with its derivative. -/
private theorem exists_localInverse_div_tanh (l : ℝ) (hl : 0 < l) :
    ∃ g : ℝ → ℝ, g (l / Real.tanh l) = l ∧
      HasDerivAt g ((Real.tanh l - l * (1 - Real.tanh l ^ 2)) / Real.tanh l ^ 2)⁻¹
        (l / Real.tanh l) ∧
      ∀ᶠ y in 𝓝 (l / Real.tanh l), g y / Real.tanh (g y) = y ∧ 0 < g y := by
  have hb := hasStrictDerivAt_div_tanh l hl
  have hne : (Real.tanh l - l * (1 - Real.tanh l ^ 2)) / Real.tanh l ^ 2 ≠ 0 :=
    (div_pos (tanh_sub_mul_pos l hl) (pow_pos (tanh_pos_of_pos l hl) 2)).ne'
  have hg := hb.to_localInverse hne
  have hgl : hb.localInverse _ _ _ hne (l / Real.tanh l) = l :=
    (hb.eventually_left_inverse hne).self_of_nhds
  refine ⟨hb.localInverse _ _ _ hne, hgl, hg.hasDerivAt, ?_⟩
  have hpos := hg.hasDerivAt.continuousAt.tendsto.eventually_const_lt (by rw [hgl]; exact hl)
  filter_upwards [hb.eventually_right_inverse hne, hpos] with y h1 h2
  exact ⟨h1, h2⟩

/-- `ψ'(l / tanh l) = tanh² l / 2` for `l > 0`. -/
private theorem hasDerivAt_pressure (l : ℝ) (hl : 0 < l) :
    HasDerivAt curieWeissPressure (Real.tanh l ^ 2 / 2) (l / Real.tanh l) := by
  obtain ⟨g, hgl, hg, hev⟩ := exists_localInverse_div_tanh l hl
  have hF : HasDerivAt (fun x ↦ Real.log 2 + (Real.log (Real.cosh x) - x * Real.tanh x / 2))
      ((Real.tanh l - l * (1 - Real.tanh l ^ 2)) / 2) (g (l / Real.tanh l)) := by
    rw [hgl]
    have h1 := (Real.hasDerivAt_cosh l).log (Real.cosh_pos l).ne'
    have h2 := (hasDerivAt_id l).mul (hasDerivAt_tanh_aux l)
    convert (h1.sub (h2.div_const 2)).const_add (Real.log 2) using 1
    · rfl
    · rw [Real.tanh_eq_sinh_div_cosh]
      simp only [id]
      ring
  have ht := (tanh_pos_of_pos l hl).ne'
  have hs := (tanh_sub_mul_pos l hl).ne'
  refine ((hF.comp _ hg).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev] with y hy
    have := pressure_div_tanh (g y) hy.2
    rw [hy.1] at this
    exact this
  · field_simp

/-- `ψ''(l / tanh l) = tanh³ l (1 - tanh² l) / (tanh l - l (1 - tanh² l))` for `l > 0`. -/
private theorem hasDerivAt_deriv_pressure (l : ℝ) (hl : 0 < l) :
    HasDerivAt (deriv curieWeissPressure)
      (Real.tanh l ^ 3 * (1 - Real.tanh l ^ 2) / (Real.tanh l - l * (1 - Real.tanh l ^ 2)))
      (l / Real.tanh l) := by
  obtain ⟨g, hgl, hg, hev⟩ := exists_localInverse_div_tanh l hl
  have hT : HasDerivAt (fun x ↦ Real.tanh x ^ 2 / 2)
      (2 * Real.tanh l * (1 - Real.tanh l ^ 2) / 2) (g (l / Real.tanh l)) := by
    rw [hgl]
    convert ((hasDerivAt_tanh_aux l).pow 2).div_const 2 using 1
    ring
  have ht := (tanh_pos_of_pos l hl).ne'
  have hs := (tanh_sub_mul_pos l hl).ne'
  refine ((hT.comp _ hg).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev] with y hy
    have := (hasDerivAt_pressure (g y) hy.2).deriv
    rw [hy.1] at this
    exact this
  · field_simp

/-- Every `β > 1` is of the form `l / tanh l` with `l > 0`. -/
private theorem exists_div_tanh_eq (β : ℝ) (hβ : 1 < β) :
    ∃ l : ℝ, 0 < l ∧ l / Real.tanh l = β := by
  have hβ0 : (0 : ℝ) < β := by linarith
  obtain ⟨ε, ⟨hε0, hεβ⟩, hbε⟩ : ∃ ε : ℝ, ε ∈ Set.Ioo 0 β ∧ ε / Real.tanh ε < β := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x / Real.tanh x < β :=
      tendsto_div_tanh_zero.eventually (gt_mem_nhds hβ)
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 β := Ioo_mem_nhdsGT hβ0
    exact (h2.and h1).exists
  have hcont : ContinuousOn (fun x : ℝ ↦ x / Real.tanh x) (Set.Icc ε β) := fun x hx ↦
    (hasStrictDerivAt_div_tanh x (by linarith [hx.1])).hasDerivAt.continuousAt
      |>.continuousWithinAt
  have hbβ : β ≤ β / Real.tanh β := by
    rw [le_div_iff₀ (tanh_pos_of_pos β hβ0)]
    nlinarith [Real.tanh_lt_one β]
  obtain ⟨l, hl, hlβ⟩ := intermediate_value_Icc hεβ.le hcont ⟨hbε.le, hbβ⟩
  exact ⟨l, by linarith [hl.1], hlβ⟩

/-- **C52** (Curie–Weiss obstruction): the high-temperature germ of the Curie–Weiss pressure is
the constant `log 2`, while `ψ''` jumps from `0` to `3/2` at `β_c = 1`. -/
theorem curieWeiss_obstruction :
    (∀ β ∈ Set.Icc (0 : ℝ) 1, curieWeissPressure β = Real.log 2) ∧
      Tendsto (deriv (deriv curieWeissPressure)) (𝓝[>] 1) (𝓝 (3 / 2)) := by
  refine ⟨fun β hβ ↦ ?_, ?_⟩
  · rcases hβ.1.eq_or_lt with h | h
    · rw [← h]
      exact curieWeissPressure_zero
    · rw [curieWeissPressure_eq_of_isMax β h 0 (log_cosh_sub_le_of_le_one β h hβ.2 ·)]
      simp
  · intro U hU
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (tendsto_tanh_cube_div hU)
    have hδ0 : (0 : ℝ) < δ := hδ
    rw [Filter.mem_map]
    filter_upwards [Ioo_mem_nhdsGT (one_lt_div_tanh δ hδ0)] with β hβ
    obtain ⟨l, hl, rfl⟩ := exists_div_tanh_eq β hβ.1
    have hlδ : l < δ := by
      by_contra h
      have := strictMonoOn_div_tanh.monotoneOn hδ0 hl (not_lt.1 h)
      linarith [hβ.2]
    rw [Set.mem_preimage, (hasDerivAt_deriv_pressure l hl).deriv]
    exact hsub ⟨hl, hlδ⟩

end Ising3D
