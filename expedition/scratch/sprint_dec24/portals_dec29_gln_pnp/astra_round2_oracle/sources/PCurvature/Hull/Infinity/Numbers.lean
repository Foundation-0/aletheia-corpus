import PCurvature.Hull.Infinity.Core
import PCurvature.Hull.Infinity.Compare.Ranks

noncomputable section
namespace PCurvatureTheory.Hull.Infinity
open GaussianFoundations Filter Topology GaussianVarieties Setting Ground NumberField RankTwoForms.Planes Real
open Fintype (card)
variable [Ground] {F Λ : Type} [Field F] [NumberField F] [Fintype Λ] {φ : F →+* ℂ} {n : τ → ℕ} {Q : Width τ} {a b t : ℝ}

theorem below_ratio (r : Q.Ratio n t) (l : a * t < b) : ∀ᶠ i in τ.𝒰, a * n i ≤ b * Q i :=
  ((r.const_mul a).eventually_lt_const l).mono fun i h => (div_le_iff₀ (mod_cast Q.pos i)).1 (mul_div_assoc a .. ▸ h.le)

theorem above_ratio (r : Q.Ratio n t) (l : b < a * t) : ∀ᶠ i in τ.𝒰, b * Q i ≤ a * n i := by
  simpa using below_ratio (a := -a) (b := -b) r (by linarith)

theorem mul_exp_le (c : ℝ) (l : a < b) : ∀ᶠ i in τ.𝒰, c * exp (a * τ.N i) ≤ exp (b * τ.N i) := by
  filter_upwards [(tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp τ.tendsto_N).const_mul_atTop (sub_pos.2 l))).eventually_ge_atTop c] with i h
  grw [h]; simp [← exp_add, sub_mul]

open scoped Matrix.Norms.Elementwise in
theorem exists_norm_le {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] {ι : Type} [Finite ι] (U : Space Q I ι) {e : F →+* Qbar}
    {A : ∀ i, Matrix (J i) (I i) F} (h : Entries Adm fun i => (A i).map e) (φ : F →+* ℂ) :
    ∃ C : ℝ, ∀ᶠ i in τ.𝒰, ∀ y, ‖y‖ ≤ 1 → ‖((A i).map φ).mulVec y‖ ≤ exp (C * τ.N i) := by
  obtain ⟨s, ⟨h⟩⟩ := Compare.tiny_of_adm φ h
  refine ⟨1 + -(s - 1), ?_⟩
  filter_upwards [h (s - 1) (by linarith), U.poly.le_exp one_pos] with i h p y l
  refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun j => (norm_sum_le_of_le _ fun k _ =>
    norm_mul_le_of_le ((Matrix.norm_entry_le_entrywise_sup_norm _).trans h) ((norm_le_pi_norm y k).trans l)).trans ?_
  grw [add_mul, exp_add, ← p]; simp

theorem exists_graded [Algebra F Qbar] {𝒰 : Ultrafilter ℕ} (top : (𝒰 : Filter ℕ) ≤ atTop) (lim : Tendsto n τ.𝒰 𝒰) (r : (Width.N τ).Ratio n 1)
    (complex : ¬ComplexEmbedding.IsReal φ) {c : Λ → ℕ → ℂ} (h : Orthogonal 𝒰 φ c) (D : ℝ) :
    ∃ x e, Graded (.mk φ) x e ∧ ∀ᶠ i in τ.𝒰, ∀ l, ‖φ (x l i) - c l (n i)‖ ≤ exp (-D * τ.N i) := by
  obtain ⟨C, size⟩ := h.moderate
  have ex (l) : ∃ e ∈ Set.Icc (-C) C, Tendsto (fun N : ℕ => log ‖c l N‖ / N) 𝒰 (𝓝 e) := by
    refine isCompact_Icc.ultrafilter_le_nhds (𝒰.map _) (le_principal_iff.2 (mem_map.2 ?_))
    filter_upwards [size, top (eventually_gt_atTop 0)] with N h (p : 0 < N)
    have q := (exp_pos _).trans_le (h l).1
    exact ⟨(le_div_iff₀ (mod_cast p)).2 ((le_log_iff_exp_le q).2 (h l).1), (div_le_iff₀ (mod_cast p)).2 ((log_le_iff_le_exp q).2 (h l).2)⟩
  choose e mem tends using ex
  obtain ⟨f, near, adm⟩ := exists_rounding (algebraMap F Qbar) complex (max D (C + 1))
  refine ⟨fun l i => f i (c l (n i)), (-e ·), ⟨fun l => adm _ (C + 1) ?_, fun k => ?_⟩, near.mono fun i h l => by grw [h, ← le_max_left]⟩
  · filter_upwards [lim.eventually size, below_ratio (a := C) (b := C + 1) r (by linarith)] with i h k using (h l).2.trans (exp_le_exp.2 k)
  · exact h.unrelated (s := max D (C + 1)) lim r (.subtype _) (fun l => by simpa [neg_inj.1 l.2] using tends l)
      (lt_max_of_lt_right (by linarith [(mem k).1])) fun l => near.mono fun i h => h _

end PCurvatureTheory.Hull.Infinity
