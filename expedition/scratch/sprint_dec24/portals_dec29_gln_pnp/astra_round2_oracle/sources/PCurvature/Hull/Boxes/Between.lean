import PCurvature.Hull.Boxes.Body.Main
import PCurvature.Hull.Boxes.Test
import PCurvature.Hull.Boxes.Trunc

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter Topology NumberField Real

variable {F : Type} [Field F] [NumberField F] {m σ α : Type} [Fintype m] [Fintype σ] [DecidableEq σ] [Nonempty σ] {ι : F →+* ℂ}

omit [Nonempty σ] in
theorem map_hull_le {W M N : ℕ} {B : Set (Jet m σ W ℂ)} {B' : Set (Jet m σ M ℂ)} {L a a' : ℝ} (ha : a ≤ a')
    (h : ∀ y ∈ B, ∃ x ∈ B', exp ((a - L) * N) + ‖resize M (exp (a * N) • y) - exp (a' * N) • x‖ ≤ exp ((a' - L) * N)) :
    (hull ι B L a N).map (resize M) ≤ hull ι B' L a' N := by
  rw [hull, hull, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨v, ⟨hv, y, hy, hvy⟩, rfl⟩
  obtain ⟨x, hx, h⟩ := h y hy
  refine ⟨forall_resize (P := fun x : F => IsIntegral ℤ x ∧ house x ≤ exp (a' * N)) ⟨isIntegral_zero, Discs.house_zero.trans_le (exp_nonneg _)⟩
    fun k => ⟨(hv k).1, (hv k).2.trans (by gcongr)⟩, x, hx, le_trans ?_ h⟩
  grw [norm_sub_le_norm_sub_add_norm_sub _ (resize M (exp (a * N) • y)), comp_resize, ← map_sub, norm_resize_le, hvy]

theorem exists_between (hι : ¬ComplexEmbedding.IsReal ι) (B : Box m σ) (num : B.I → B.J → α) (den : α) (w : ℕ) (L : ℝ) {a a' : ℝ} (h : a < a') :
    ∀ᶠ b : ℝ in atTop, ∃ (R : Recipe F m σ Cut α) (c c' : ℝ), c < c' ∧ ∀ᶠ s : Stage F α in late F α b, ∀ A, s.Names num den A →
      (B.hull ι A w L a s.N).map (resize s.M) ≤ R.hull s.env s.M c ∧ R.hull s.env s.M c' ≤ (B.hull ι A w L a' s.N).map (resize s.M) := by
  classical
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, a' = a + ε + ε := ⟨(a' - a) / 2, by linarith, by ring⟩
  filter_upwards [exists_body hι B num den w, eventually_gt_atTop 0, eventually_gt_atTop (w : ℝ)] with b hB hb hw
  obtain ⟨R, hR⟩ := hB ε hε L
  obtain ⟨R', c, c', hc, hR'⟩ := exists_hull hι hb R L (lt_add_of_pos_right a hε)
  refine ⟨push (.diagonal fun _ => trunc fun _ => .width w) R', c, c', hc, ?_⟩
  filter_upwards [hR, hR', boxes_lemma9 2 0 hε, late_width hw] with s hR hR' h2 hw A hA
  have e : (s.env.mat s.M (.diagonal fun _ : m => trunc fun _ : σ => .width w)).mulVecLin = resize s.M ∘ₗ resize (w * s.N) := by
    refine LinearMap.ext fun x => funext fun k => ?_
    rw [Matrix.mulVecLin_apply, diagonal_mulVec, eval_trunc, Matrix.mulVec_diagonal]
    by_cases h : ∀ l, (k.2 l : ℕ) < w * s.N <;> simp [resize_apply, Stage.env, Cut.eval, h]
  simp only [hull_push, e, Submodule.map_comp]
  refine ⟨Submodule.map_mono fun v hv => Submodule.mem_map.2 ⟨_, hR'.1 ?_, resize_resize hw v⟩,
    Submodule.map_mono ((Submodule.map_mono hR'.2).trans (map_hull_le (by linarith) fun y hy => ?_))⟩
  · exact map_hull_le le_rfl (fun x hx => ⟨_, (hR A hA).1 x hx, by simp⟩) (Submodule.mem_map_of_mem hv)
  obtain ⟨x, hx, hyx⟩ := (hR A hA).2 y hy
  refine ⟨x, hx, ?_⟩
  rw [← resize_resize hw x, ← LinearMap.map_smul_of_tower, ← map_sub]
  grw [norm_resize_le, add_mul (a + ε), exp_add, mul_smul, ← smul_sub, norm_smul, hyx, norm_of_nonneg (exp_nonneg _), ← exp_add,
    show (a + ε + ε - L) * s.N = ε * s.N + (a + ε - L) * s.N by ring, exp_add (ε * _), ← h2]
  exact le_of_eq (by ring_nf)

end PCurvatureTheory.Hull.Boxes
