import PCurvature.ZeroEstimate.Liouville.Tempered
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace PCurvatureTheory.Zero
open Filter Module Real
variable {F κ μ : Type*} [Field F] {N : κ → ℕ}

theorem Minor.exists_independent {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {v : κ → V} {m : ℕ}
    (h : m ≤ finrank F (Submodule.span F (Set.range v))) : ∃ f : Fin m → κ, LinearIndependent F fun a => v (f a) := by
  obtain ⟨g, hg, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range v)
  choose f hf using hg
  exact ⟨fun a => f (Fin.castLE h a), by simp only [hf]; exact li.comp _ (Fin.castLE_injective h)⟩

theorem Minor.independent_iff [Fintype μ] {m : ℕ} (v : Fin m → μ → F) :
    LinearIndependent F v ↔ ∃ g : Fin m → μ, (Matrix.of fun a b => v a (g b)).det ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨g, h⟩ => .of_comp (LinearMap.funLeft F F g) (Matrix.linearIndependent_rows_of_det_ne_zero h)⟩
  have := LinearIndependent.rank_matrix (M := .of v) h
  rw [Matrix.rank_eq_finrank_span_cols, Fintype.card_fin] at this
  obtain ⟨g, hg⟩ := exists_independent this.ge
  exact ⟨g, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 (by exact hg))).ne_zero⟩

theorem Minor.det_sub_le (m : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (M Z : Fin m → Fin m → ℂ) (r δ : ℝ), ‖M‖ ≤ r → ‖M - Z‖ ≤ δ → δ ≤ 1 →
    ‖(Matrix.of M).det - (Matrix.of Z).det‖ ≤ K * (r + 1) ^ (m - 1) * δ := by
  let f : ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin m → ℂ) ℂ :=
    ⟨Matrix.detRowAlternating.toMultilinearMap, continuous_id.matrix_det⟩
  refine ⟨‖f‖ * m + 1, le_add_of_nonneg_left (by positivity), fun M Z r δ hM h hδ => (f.norm_image_sub_le M Z).trans ?_⟩
  have := (norm_nonneg M).trans hM
  rw [Fintype.card_fin]
  gcongr ?_ * ?_ ^ _ * ?_
  · linarith
  · exact max_le (by linarith) (by linarith [norm_le_insert M Z])

variable [NumberField F] (φ : F →+* ℂ)

theorem Tempered.det_eq_zero {m : ℕ} {M : κ → Fin m → Fin m → F} (h : ∀ a b, Tempered N (M · a b)) :
    ∀ᶠ L : ℝ in atTop, ∀ i, 0 < N i → ∀ Z : Fin m → Fin m → ℂ, (∀ a b, ‖φ (M i a b) - Z a b‖ ≤ exp (-L * N i)) →
      (Matrix.of Z).det = 0 → (Matrix.of (M i)).det = 0 := by
  have hd : Tempered N fun i => (Matrix.of (M i)).det := by
    simp only [Matrix.det_apply']
    exact sum _ fun σ => (const _).mul (prod _ fun a => h _ _)
  obtain ⟨C, hC, low⟩ := hd.one_le φ
  obtain ⟨r, hr, up⟩ := (pick (fun ab : Fin m × Fin m => (h ab.1 ab.2).comp (N' := fun p : κ × Fin m × Fin m => N p.1) Prod.fst 1
    (by simp)) Prod.snd).norm_le φ
  obtain ⟨K, hK, lip⟩ := Minor.det_sub_le m
  have ev : ∀ᶠ L : ℝ in atTop, C * K * (r + 1) ^ (m - 1) * exp (-(L / 2)) < 1 :=
    ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)).const_mul _).eventually_lt_const (by simp)
  filter_upwards [ev, eventually_ge_atTop 0] with L hL L0 i hi Z near zero
  by_contra ne
  have hi : (1 : ℝ) ≤ N i := mod_cast hi
  have := lip (fun a b => φ (M i a b)) Z (r ^ (N i + 1)) (exp (-(L / 2)) ^ (N i + 1))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => up (i, a, b))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b =>
      (near a b).trans (by rw [← exp_nat_mul, exp_le_exp]; push_cast; nlinarith))
    (pow_le_one₀ (by positivity) (exp_le_one_iff.2 (by linarith)))
  rw [zero, sub_zero] at this
  refine (low i ne).not_gt (lt_of_le_of_lt ?_ (pow_lt_one₀ (by positivity) hL (Nat.succ_ne_zero (N i))))
  rw [RingHom.map_det]
  calc _ ≤ C ^ (N i + 1) * (K ^ (N i + 1) * ((r + 1) ^ (N i + 1)) ^ (m - 1) * exp (-(L / 2)) ^ (N i + 1)) := by
        refine mul_le_mul_of_nonneg_left (this.trans ?_) (by positivity)
        gcongr ?_ * ?_ ^ _ * _
        · exact le_self_pow₀ hK (by omega)
        · simpa using pow_add_pow_le hr zero_le_one (Nat.succ_ne_zero (N i))
    _ = _ := by rw [pow_right_comm]; simp only [mul_pow, mul_assoc]

theorem Tempered.finrank_le [Fintype μ] {ν : κ → Type*} {x : ∀ i, ν i → μ → F}
    (h : ∀ α, Tempered (fun p : Σ i, ν i => N p.1) fun p => x p.1 p.2 α) :
    ∀ᶠ L : ℝ in atTop, ∀ i, 0 < N i → ∀ I : Submodule ℂ (μ → ℂ), (∀ j, ∃ z ∈ I, ∀ α, ‖φ (x i j α) - z α‖ ≤ exp (-L * N i)) →
      finrank F (Submodule.span F (Set.range (x i))) ≤ finrank ℂ I := by
  have (m : ℕ) := det_eq_zero φ (N := fun p : Σ i, (Fin (m + 1) → ν i) × (Fin (m + 1) → μ) => N p.1)
    (M := fun p a b => x p.1 (p.2.1 a) (p.2.2 b)) fun a b =>
      pick (x := fun α (p : Σ i, (Fin (m + 1) → ν i) × (Fin (m + 1) → μ)) => x p.1 (p.2.1 a) α)
        (fun α => (h α).comp (fun p : Σ i, (Fin (m + 1) → ν i) × (Fin (m + 1) → μ) => ⟨p.1, p.2.1 a⟩) 1 fun _ => by simp) (·.2.2 b)
  filter_upwards [(Set.finite_Iic (finrank ℂ (μ → ℂ))).eventually_all.2 fun m _ => this m] with L hL i hi I near
  choose z hz near using near
  by_contra! lt
  obtain ⟨f, hf⟩ := Minor.exists_independent lt
  obtain ⟨g, hg⟩ := (Minor.independent_iff _).1 hf
  have li := (Minor.independent_iff fun a => z (f a)).2 ⟨g, mt (hL _ I.finrank_le ⟨i, f, g⟩ hi _ fun a b => near _ _) hg⟩
  simpa using (LinearIndependent.of_comp (v := fun a => (⟨z (f a), hz _⟩ : I)) I.subtype li).fintype_card_le_finrank

end PCurvatureTheory.Zero
