import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.StatementNamedBounds

namespace AbcNumberFields.E.MachineQ
open AbcFoundations

theorem lp_nonneg_small (x : ℤ) : 0 ≤ AbcNumberFields.lp x := by
  unfold AbcNumberFields.lp
  exact Real.log_nonneg (le_max_left _ _)

theorem place_depth_bound : PlaceDepthBound := by
  intro T Q J q y e hWF hJ hV r hr f hf
  have h := (hV.plc r hr).1 f hf
  have ht := (hWF.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := lp_nonneg_small (y r.z f.ϖ)
  refine ⟨div_nonneg h0 hJ.le, ?_⟩
  rw [div_le_one hJ]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ hJ.le
    linarith
  linarith [h.2.2]

theorem scale_parameter_pos : ScaleParameterPos := by
  intro q J hq hJ hle
  by_contra hne
  have h0 : J = 0 := le_antisymm (not_lt.mp hne) hJ
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem place_sum_bound : PlaceSumBound := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end AbcNumberFields.E.MachineQ
