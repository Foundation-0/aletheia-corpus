module

public import AbcConjecture.Foundations.Tiling.WeightedTensors.Products
import AbcConjecture.Foundations.Tiling.PlacedValues.ChainRule

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.WeightedValue
open WeightedPlacedTensor PlacedValues
open Flat (V1)

theorem sum_exp_le_of_scale {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G) (h : G ≤ g)
    (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) : ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hsplit (x : ℝ) : Real.exp (x / G) = Real.exp (x / g) * Real.exp (x * (1 / G - 1 / g)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hle (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) ≤ ∑ i, Real.exp (γ i / g) * Real.exp (Γ * (1 / G - 1 / g)) :=
        sum_le_sum fun i _ => by
          rw [hsplit]
          gcongr
          exact hle i
    _ ≤ Real.exp (Γ / G) := by
        rw [← sum_mul, hsplit Γ]
        gcongr

theorem chain_slices (F : Flat) (a : WeightedPlacedTensor) {M ι : Type} [DecidableEq M] [Fintype ι] (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ V1 fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0) (he : Function.Injective e) :
    ∑ i, Real.exp ((a.withTensor fun x => if c v₀ (x v₀) = e i then a.T x else 0).rv F / G) ≤
      Real.exp (a.rv F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa using (Real.exp_pos _).le
  set T : ι → (∀ v, a.X v) → ℚ := fun i x => if c v₀ (x v₀) = e i then a.T x else 0
  rw [← g_eq_V1 F] at h
  have hg := hG.trans_le h
  have h1 := weightedValue_labelSum_chain_rule F.toPFun T a.y S hT hg i₀ fun v x => a.wt v x.1
  have hp (z : ∀ v, a.X v × ι) (hz : labelSum S i₀ T z ≠ 0) (v : a.V) :
      if v ∈ S then c v (z v).1 = e (z v).2 else (z v).2 = i₀ := by
    rw [labelSum_apply h₀] at hz
    obtain ⟨⟨h2, h3⟩, h4⟩ := ite_ne_right_iff.1 hz
    obtain ⟨h5, h6⟩ := ite_ne_right_iff.1 h4
    split_ifs with hv
    · rw [h2 v hv, ← h5]
      exact hc _ h6 v hv v₀ h₀
    · exact h3 v hv
  have h2 := (toIntegralFunctional F.toPFun a.y).weightedValue_projection_le (labelSum_ne_zero ⟨v₀, h₀⟩ (hT i₀))
    (fun v x => if v ∈ S then c v x.1 = e x.2 else x.2 = i₀) (fun _ x => x.1) (T := a.T) (fun z hz => ?_) hp a.wt
  · have h3 := h1.trans h2
    rw [← le_div_iff₀' hg, Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)] at h3
    have h4 := mul_le_mul_of_nonneg_right (sum_exp_le_of_scale hG h h3) (Real.exp_pos (a.w0 / G)).le
    rw [sum_mul] at h4
    simp only [rv, add_div, Real.exp_add]
    exact h4
  · have hS (v) (hv : v ∈ S) : c v (z v).1 = e (z v).2 := (ite_eq_left hv).mp (hz v)
    rw [labelSum_apply h₀]
    by_cases h0 : a.T (fun v => (z v).1) = 0
    · simp only [T, h0, ite_self]
    · rw [ite_eq_left ⟨fun u hu => he ((hS u hu).symm.trans ((hc _ h0 u hu v₀ h₀).trans (hS v₀ h₀))),
        fun u hu => (ite_eq_right hu).mp (hz u)⟩]
      exact ite_eq_left (hS v₀ h₀)

end AbcFoundations.Tiling.WeightedValue
