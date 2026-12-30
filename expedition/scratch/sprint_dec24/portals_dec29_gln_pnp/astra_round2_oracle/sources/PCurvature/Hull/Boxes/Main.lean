import PCurvature.Hull.Words.Scales
import PCurvature.Hull.Boxes.Parts.One
import PCurvature.Hull.Boxes.Parts.Three

namespace PCurvatureTheory.Hull
open Filter Topology NumberField Module Boxes
open Fintype (card)

theorem theoremK_of_words (h : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : F →+* ℂ), ¬ComplexEmbedding.IsReal ι →
    ∀ (m σ : Type) [Fintype m] [Fintype σ] [DecidableEq σ] [Nonempty σ] (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop →
    WordsOne F m σ 𝒰 ι ∧ WordsTwo F m σ 𝒰 ∧ WordsThree F m σ 𝒰) : TheoremK := fun F _ _ _ ι hι m σ _ _ _ _ =>
  ⟨partOne hι fun 𝒰 hU => (h F ι hι m σ 𝒰 hU).1, partTwo hι fun m _ 𝒰 hU => (h F ι hι m σ 𝒰 hU).2.1,
    partThree hι fun 𝒰 hU => (h F ι hι m σ 𝒰 hU).2.2⟩

theorem scales_of_words {F m σ : Type} [Field F] [NumberField F] [Fintype m] [Fintype σ] [DecidableEq σ] [Nonempty σ] {ι : F →+* ℂ}
    (hι : ¬ComplexEmbedding.IsReal ι) (H : ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → WordsScales F m σ 𝒰) : Scales m σ ι := by
  intro B A w L a a' ha t ht t' ht' ε hε rank
  refine mem_iff_ultrafilter.2 fun 𝒰 hU => ?_
  choose num den hA using fun i => exists_names (A i)
  obtain ⟨b, hb, hw, hR⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (w : ℝ)).and
    (eventually_all.2 fun i => exists_between hι (B i) (num i) (den i) w (L i) (ha i)))).exists
  choose R c c' hc hR using hR
  let rank' (c : Bool → ℝ) cut (M : ℕ) : ℝ := finrank F ↥(⨆ i, (R i).hull ⟨1, cut, id⟩ M (c i)) / M ^ card σ
  have key {t : ℝ} (ht : 0 < t) : ∃ M cut, Fits 𝒰 (Cut.limit b) M cut ∧ ∃ u : ℕ → ℝ, Tendsto u 𝒰 (𝓝 (b ^ card σ)) ∧ ∀ᶠ N : ℕ in 𝒰,
      0 ≤ u N ∧ rank' c' (cut N) (M N) ≤ card m ∧
      rank a ⌊t * N⌋₊ ≤ rank' c (cut N) (M N) * u N ∧ rank' c' (cut N) (M N) * u N ≤ rank a' ⌊t * N⌋₊ := by
    obtain ⟨M, hM⟩ := exists_runs hU hb ht
    refine ⟨M, _, hM.fits, _, hM.ratio.pow _, ?_⟩
    filter_upwards [(hM.late (slight_const hU id)).eventually ((eventually_all.2 hR).and ((boxes_lemma1 hb).eventually_gt_atTop 0)), hM.width hw]
      with N ⟨h, h0⟩ hW
    have h0 : (0 : ℝ) < M N ^ card σ := pow_pos (mod_cast h0) _
    have h (i) := h i (A i) (hA i 1 _ _)
    simp only [rank, rank', div_pow, div_mul_div_cancel₀ h0.ne', div_le_iff₀ h0]
    refine ⟨by positivity, mod_cast (Submodule.finrank_le _).trans (by simp), ?_, ?_⟩ <;> gcongr ((?_ : ℕ) : ℝ) / _ <;> rw [← finrank_pad hW, Submodule.map_iSup]
    exacts [Submodule.finrank_mono (iSup_mono fun i => (h i).1), Submodule.finrank_mono (iSup_mono fun i => (h i).2)]
  obtain ⟨M, cut, hM, u, hu, h⟩ := key ht
  obtain ⟨M', cut', hM', u', hu', h'⟩ := key ht'
  obtain ⟨δ, hδ, hε⟩ := exists_pos_mul_lt hε (b ^ card σ)
  filter_upwards [H 𝒰 hU Cut _ _ id M M' cut cut' hM hM' R c c' hc δ hδ, h, h',
    (((hu.sub hu').abs.const_mul (card m : ℝ)).add (hu.mul_const δ)).eventually_le_const (u := ε) (by simpa)]
    with N (H : rank' c _ _ ≤ rank' c' _ _ + δ) ⟨h0, _, h1, _⟩ ⟨_, h2, _, h3⟩ h4
  have : rank' c' (cut' N) (M' N) * (u N - u' N) ≤ card m * |u N - u' N| := by grw [← h2, ← le_abs_self]
  show rank _ _ ≤ _
  linarith [mul_le_mul_of_nonneg_right H h0]

end PCurvatureTheory.Hull
