import PCurvature.Hull.Boxes.Body.Cauchy
import PCurvature.Hull.Boxes.Scalar

noncomputable section
namespace PCurvatureTheory.Hull.Boxes.Body
open Filter NumberField Real

variable {F : Type} [Field F] [NumberField F] {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {ι : F →+* ℂ} {b t t' : ℝ}

theorem exists_norm (hι : ¬ComplexEmbedding.IsReal ι) (h0 : 0 ≤ t) (h : t < t') : ∃ x : F, t < ‖ι x‖ ∧ ‖ι x‖ < t' := by
  obtain ⟨u, hu⟩ := exists_between h
  exact (denseRange hι).exists_mem_open (isOpen_Ioo.preimage continuous_norm) ⟨u, by simpa [abs_of_nonneg (h0.trans hu.1.le)]⟩

theorem body_lemma4 (α : Type) (hι : ¬ComplexEmbedding.IsReal ι) (hb : 0 < b) (a ρ : σ → F) (hρ : ∀ l, ρ l ≠ 0) (h : t < t') :
    ∃ G : Word F σ Cut α, ∀ᶠ s in late F α b, ∀ x, ∃ y : (σ → Fin s.M) → ℂ, (∀ z, value z y = value (fun l => ι (a l) + ι (ρ l) * z l) x) ∧
      exp (t * s.N) * ‖y‖ ≤ ‖s.act ι G x‖ ∧ ‖s.act ι G x‖ ≤ exp (t' * s.N) * ‖y‖ := by
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, t' = t + 7 * ε := ⟨(t' - t) / 7, by linarith, by ring⟩
  obtain ⟨β, h1, h2⟩ := exists_norm hι (exp_nonneg ((t + 3 * ε) / b)) (t' := exp ((t + 4 * ε) / b)) (by gcongr; norm_num)
  have h0 := (exp_pos _).trans h1
  rw [← lt_log_iff_exp_lt h0, div_lt_iff₀ hb] at h1
  rw [← log_lt_iff_lt_exp h0, lt_div_iff₀ hb] at h2
  obtain ⟨K, hK, G, hG⟩ : ∃ K > 0, ∃ G : Word F σ (ℕ × ℕ) α, ∀ (k : α → 𝓞 F) (M cut), Grid K M cut →
      ∃ D, Alike D (exp (ε / b * M)) (Word.eval ⟨1, cut, k⟩ M G) (β ^ M • disc M a ρ) := by
    obtain ⟨D, -, h⟩ := exists_disc α id a ρ hρ (β := β) (by simpa using h0) zero_le_one
    obtain ⟨K, hK, -, G, hG⟩ := ((eventually_gt_atTop 0).and (h _ (div_pos hε hb))).exists
    exact ⟨K, hK, G, fun k M cut h => ⟨_, hG ⟨1, cut, k⟩ M M h (by simp; positivity)⟩⟩
  use Word.rename (strips K) id G
  filter_upwards [boxes_lemma5 hb hK, boxes_lemma8 (ε / b) hε, boxes_lemma8 (log ‖ι β‖) hε] with s hs n1 n2 x
  obtain ⟨D, h⟩ := hG s.const _ _ hs
  replace h : Alike D (exp (ε / b * s.M)) (Word.eval s.env s.M (Word.rename (strips K) id G)) (β ^ s.M • disc s.M a ρ) := by rwa [Word.eval_rename]
  rw [div_mul_cancel₀ _ hb.ne'] at n1
  rw [abs_le] at n1 n2
  have hN := s.N.cast_nonneg (α := ℝ)
  have e : ‖((β ^ s.M • disc s.M a ρ).map ι).mulVec x‖ = exp (log ‖ι β‖ * s.M) * ‖(disc s.M (ι ∘ a) (ι ∘ ρ)).mulVec x‖ := by
    rw [Matrix.map_smul' _ _ _ (map_mul ι), disc_map, Matrix.smul_mulVec, norm_smul, mul_comm (log _), exp_nat_mul, exp_log h0, map_pow, norm_pow]
  refine ⟨_, fun z => sum_disc_mulVec (ι ∘ a) (ι ∘ ρ) z x, le_of_mul_le_mul_left (le_trans ?_ (h.symm.norm_le ι x)) (exp_pos _),
    (h.norm_le ι x).trans ?_⟩
  all_goals rw [e, ← mul_assoc, ← exp_add]; gcongr exp ?_ * _; nlinarith

end PCurvatureTheory.Hull.Boxes.Body
