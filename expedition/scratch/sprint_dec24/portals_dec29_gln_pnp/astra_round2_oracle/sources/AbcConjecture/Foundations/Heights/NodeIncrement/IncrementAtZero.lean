module

public import AbcConjecture.Foundations.Heights.NodeIncrement.Limit

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.NodeGain
variable {R : Regime} {S : Setup R}

theorem quad_lower {n X m tl k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tl * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tl * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * tl * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * tl * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem lipschitz_busemann_nu_sub_le {v : S.LimPlace} (h : v.Laws) (x z z' : S.X) :
    v.auxiliaryFunction₃ x (v.ν z) - v.auxiliaryFunction₃ x (v.ν z') ≤ nrm x * dist z z' := by
  have zero : ∀ p, v.auxiliaryFunction₃ 0 p = 0 := fun p => by simpa [BoxCone.zero_smul'] using h.b_smul 0 x p
  have := h.b_lip x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.ν_lip z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem step (hn : 0 < R.n) {𝔭 : LimitPlaceIndex} (hne : α ≠ γ) (hZ : R.Config Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h𝔭 : 𝔭.IsAdmissiblePlace R)
    (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ zL, R.HasSize (𝔭.form (Z α) (Z γ)) zL)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let tl := dist z₀ (S.clip a z₀)
    let m := mass R.n S.κ (fun j => w (α, j)) - mass R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.form (Z α) (Z γ))) w) ≤ tl + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (nrm z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tl * nrm z₀) ≤
        𝔭.depth R * (S.place 𝔭).auxiliaryFunction₃ x ((S.place 𝔭).ν z₀) := by
  intro z₀ tl m
  obtain ⟨F⟩ := S.exists_fibData hZ hne hz w (nodes_injective k) a
  rw [form_eq] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, near⟩ := S.fiber_bounds hn F hZ hne k.succ_pos (nodes_injective k) hw 𝔭.mult (den 𝔭)
    (exp_mult_den h𝔭).1 (exp_mult_den h𝔭).2 (off_nodes h𝔭 k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendsto_depth h𝔭).2
  have laws := S.laws h𝔭
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast near, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (place_ineq F h𝔭 hy e) pos.le
  have quad := mul_le_mul_of_nonneg_left (quad_lower k.cast_nonneg lower) depth
  have move : (S.place 𝔭).auxiliaryFunction₃ x ((S.place 𝔭).ν (S.clip a z₀)) / (k + 1) ≤
      (S.place 𝔭).auxiliaryFunction₃ x ((S.place 𝔭).ν z₀) / (k + 1) + tl * nrm z₀ := by
    have lip := lipschitz_busemann_nu_sub_le laws x (S.clip a z₀) z₀
    rw [dist_comm] at lip
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ tl)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have move' := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * nrm x ^ 2 - k * (𝔭.depth R * nrm z₀ * nrm x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((nrm x ^ 2 - k * (nrm z₀ * nrm x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.D_smul, laws.b_smul]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end AbcFoundations.Heights.NodeGain
