import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree

namespace NearUnitSplit
variable {F : Type} [Field F] [NumberField F]

theorem place_le_house (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem house_le_of_places (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem logHouse_le_log_add_log_of_places {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : lh x ≤ Real.log C + Real.log K := by
  unfold lh
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (house_le_of_places _ (by positivity) h))

theorem log_le_coverLog (hμ : 2 ≤ coverRadius F) : Real.log (coverRadius F) ≤ coverLog F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem place_mul (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem place_sub_le (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end NearUnitSplit

open NearUnitSplit in
theorem nearUnitSplit (hR : SmallRemainder) (hC : CoverFacts) : NearUnitSplit := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ coverRadius F := (hC F).2.1
  have hlog := log_le_coverLog hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := logHouse_le_log_add_log_of_places (x := ζ - c * φ) (by linarith) (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((place_le_house _ w).trans (le_max_right _ _)) (by linarith))
    have e : lh φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * coverRadius F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (place_le_house (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (place_le_house (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have hprod := place_mul w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at hprod
      have hsub := place_sub_le w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [place_mul] at hsub
      have hr := hc w
      have hβ0 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have hρ0 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have hφ0 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤ w (φ : F) * (w (s₀ : F) + coverRadius F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr hβ0]
      have key2 : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + coverRadius F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have m2 : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have m3 : coverRadius F * w (β : F) ≤ coverRadius F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans m2) (by linarith)
      have m4 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := logHouse_le_log_add_log_of_places (by linarith) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : lh β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : lh s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have e3 : coverLog F = Real.log (3 * coverRadius F) := rfl
    linarith

end AbcNumberFields.DegreeFree.Form.Data
