import PCurvature.Hull.Boxes.Parts.Length
import PCurvature.Hull.Boxes.Parts.Runs
import PCurvature.Hull.Boxes.Between
import Mathlib.Algebra.Order.Floor.Semifield

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter Topology NumberField Module Real
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {m σ Λ γ α : Type} [Fintype σ] [DecidableEq σ] {W M : ℕ} {ι : F →+* ℂ}

theorem mat_const (e : Env F γ α) (f : Matrix Λ m α) :
    e.mat M (f.map fun a => FreeRing.of (.const a)) = onJets (σ := σ) (f.map fun a => (e.const a : F)) M := by
  ext q p
  simp [Env.mat, Word.eval, Letter.eval, onJets, Matrix.blockDiagonal_apply, Matrix.one_apply, -algebraMap_smul]

variable [Fintype m]

omit [NumberField F] in
theorem map_onJets_resize (f : Matrix Λ m F) (Z : Submodule F (Jet m σ W F)) :
    (Z.map (resize M)).map (onJets f M).mulVecLin = (Z.map (onJets f W).mulVecLin).map (resize M) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (Z.map ·) (LinearMap.ext (onJets_resize f))

omit [NumberField F] [Fintype m] [DecidableEq σ] in
theorem finrank_pad (h : W ≤ M) (Z : Submodule F (Jet m σ W F)) : finrank F (Z.map (resize M)) = finrank F Z :=
  (Z.equivMapOfInjective _ (Function.LeftInverse.injective (resize_resize h))).finrank_eq.symm

theorem partTwo [Nonempty σ] (hι : ¬ComplexEmbedding.IsReal ι)
    (H : ∀ (m : Type) [Fintype m] (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop → WordsTwo F m σ 𝒰) : PartTwo m σ ι := by
  intro B A w L a a' ha τ Λ _ f ε hε Z Z' f'
  obtain ⟨num, den, hA⟩ := exists_names A
  obtain ⟨b, hb, hw, R, c, c', hc, hR⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_gt_atTop (w : ℝ)).and (exists_between hι B num den w L ha))).exists
  obtain ⟨M, hM⟩ := exists_runs_one le_rfl hb
  have low := ((hM.late (slight_const le_rfl id)).eventually hR).mono fun N h => (h A (hA 1 _ _)).1
  have high := ((hM.late (slight_const le_rfl (τ • ·))).eventually hR).mono fun N h => (h _ (hA τ _ _)).2
  have H {m} [Fintype m] (R) (𝒰 hU) := H m 𝒰 hU Cut _ _ _ (slight_const hU id) M _
    ⟨hM.fits.1.imp fun _ => .imp_right (·.mono_left hU), fun c => (hM.fits.2 c).mono_left hU⟩ R c c' hc τ⁻¹
  have he (N) : move τ ⟨τ⁻¹, Cut.eval N (M N), id⟩ = ⟨1, Cut.eval N (M N), (τ • ·)⟩ := by simp [move]
  dsimp only [Stage.env] at low high
  refine ⟨mem_iff_ultrafilter.2 fun 𝒰 hU => ?_, fun 𝔞 h𝔞 h => ?_⟩
  · filter_upwards [(H (push (f.map fun a => FreeRing.of (.const a)) R) 𝒰 hU ε hε).1, hU low, hU high, hU (hM.width hw)] with N h low high hW
    beta_reduce at h
    grw [finrank_conj_le τ fun _ => conj_mem_hull τ (he N)] at h
    rw [hull_push, hull_push, mat_const, mat_const] at h
    grw [← Submodule.finrank_mono (Submodule.map_mono low), Submodule.finrank_mono (Submodule.map_mono high)] at h
    rwa [map_onJets_resize, map_onJets_resize, finrank_pad hW, finrank_pad hW] at h
  obtain hh | hh := le_or_gt h 0
  · refine .of_forall fun N => le_add_of_le_of_nonneg ?_ (by positivity)
    refine length_le_length (pow_ne_zero _ h𝔞) (pow_ne_zero _ h𝔞) 0 (fun _ _ => (Z' N).zero_mem) ?_
    simp [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hh N.cast_nonneg)]
  obtain ⟨d, hd, β, hβ, e⟩ := exists_pow_eq_span h𝔞
  have h0 (n) : 𝔞 ^ n ≠ ⊥ := pow_ne_zero n h𝔞
  refine mem_iff_ultrafilter.2 fun 𝒰 hU => ?_
  filter_upwards [(H R 𝒰 hU _ (half_pos hε)).2 Λ f β hβ (h / d) (by positivity), hU low, hU high, hU (hM.width hw),
    hU ((tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε)).eventually_ge_atTop (card Λ * w ^ card σ * log (𝔞 ^ d).absNorm))]
    with N h1 low high hW hN
  rw [div_mul_eq_mul_div, Nat.floor_div_natCast] at h1
  generalize ⌊h * N⌋₊ = n at h1 ⊢
  grw [length_conj_le τ (pow_ne_zero _ ((smul_ne_zero_iff_ne τ⁻¹).2 hβ)) _ fun _ => conj_mem_hull τ (he N)] at h1
  rw [smul_pow', smul_inv_smul, ← Ideal.span_singleton_pow, ← e, ← pow_mul,
    show (onJets (σ := σ) f (M N)).map (τ • ·) = onJets f' _ from Matrix.blockDiagonal_map _ _ (smul_zero _)] at h1
  grw [length_anti (mul_ne_zero (h0 (d * (n / d))) (h0 d)) (pow_add 𝔞 _ _ ▸ Ideal.pow_le_pow_right (Nat.lt_mul_div_succ n hd).le) _ (Z N),
    length_mul_le (h0 _) (h0 _), length_le_pad (h0 _) hW f (Z := Z N) low, h1, length_pad_le (h0 _) hW f' (Z := Z' N) high,
    length_anti (h0 n) (Ideal.pow_le_pow_right (n.mul_div_le d))]
  have := mul_le_mul_of_nonneg_right hN (by positivity : (0 : ℝ) ≤ N ^ card σ)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow, pow_succ]
  linarith

end PCurvatureTheory.Hull.Boxes
