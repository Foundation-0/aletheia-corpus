import PCurvature.Hull.Boxes.Defs
import PCurvature.Hull.Discs.Main

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter NumberField Real

variable {F : Type} [Field F] [NumberField F] {σ α I J : Type} [Fintype σ] [DecidableEq σ] [Finite I] [Fintype J] {b : ℝ}

theorem exists_size (hb : 0 < b) (T : Matrix I J (Word F σ Cut α)) :
    ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, ∀ᶠ s : Stage F α in late F α b, Digits ((D : F) ^ s.M) (exp (C * s.N)) (s.env.mat s.M T) := by
  obtain ⟨D, C, S, hD, h⟩ := Env.exists_digits T
  refine ⟨D, hD, C * b + 1, ?_⟩
  filter_upwards [S.eventually_all.2 fun a _ => boxes_lemma3 a (half_pos hb), boxes_lemma7 (half_lt_self hb) 0,
    (boxes_lemma1 hb).eventually_gt_atTop 0, boxes_lemma8 C one_pos] with s hS h1 h0 h2
  refine (h s.env s.M h0 fun a ha => (hS a ha).trans (exp_le_exp.2 ?_)).mono (exp_le_exp.2 ?_) <;> linarith [(abs_le.1 h2).2]

def strips (K : ℕ) (c : ℕ × ℕ) : Cut := .share (c.1 / K)

theorem boxes_lemma5 (hb : 0 < b) {K : ℕ} (hK : 0 < K) : ∀ᶠ s : Stage F α in late F α b, Grid K s.M (s.env.cut ∘ strips K) := by
  filter_upwards [boxes_lemma4 hK, (boxes_lemma1 hb).eventually_gt_atTop 0] with s ⟨n, hn⟩ h0
  refine ⟨n, 0, Nat.pos_of_mul_pos_left (hn ▸ h0), hn, fun c => ?_⟩
  have : (c.1 / K * (K * n) : ℝ) = (c.1 * n : ℕ) := by push_cast; field_simp
  simp only [Function.comp, Stage.env, strips, Cut.eval, hn, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_mul K, this, Nat.floor_natCast]
  simp

end PCurvatureTheory.Hull.Boxes
