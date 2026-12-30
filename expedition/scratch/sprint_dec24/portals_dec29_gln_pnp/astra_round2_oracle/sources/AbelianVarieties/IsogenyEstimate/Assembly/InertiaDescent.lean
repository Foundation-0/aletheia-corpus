import Mathlib
import AbelianVarieties.IsogenyEstimate.Assembly.Inertia
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Places
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightsAndPlaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.DiscriminantValuationBound

open NumberField IsDedekindDomain

theorem pow_eq_one_iff' {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c = 1 ↔ t = 1 :=
  pow_eq_one_iff_of_nonneg ht hc.ne'

theorem pow_lt_one_iff' {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c < 1 ↔ t < 1 :=
  pow_lt_one_iff_of_nonneg ht hc.ne'

theorem pow_le_one_iff' {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c ≤ 1 ↔ t ≤ 1 :=
  pow_le_one_iff_of_nonneg ht hc.ne'

theorem prime_mem_below {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (φ : E →+* L) (w : HeightOneSpectrum (𝓞 L)) (w0 : HeightOneSpectrum (𝓞 E)) (c : ℕ)
    (hc : 0 < c) (hwc : ∀ x : E, Core.finitePlaceAbs w (φ x) = Core.finitePlaceAbs w0 x ^ c) (p : ℕ)
    (hpw : (p : 𝓞 L) ∈ w.asIdeal) : (p : 𝓞 E) ∈ w0.asIdeal := by
  obtain ⟨_, _, _, hL4, _, _⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds L w
  obtain ⟨_, _, _, hE4, _, _⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds E w0
  have h1 : Core.finitePlaceAbs w ((p : ℤ) : L) < 1 := ((hL4 (p : ℤ)).2).mp (by simpa using hpw)
  have h2 : Core.finitePlaceAbs w0 ((p : ℤ) : E) < 1 := by
    have h3 := hwc ((p : ℤ) : E)
    rw [map_intCast] at h3
    rw [h3] at h1
    exact (pow_lt_one_iff' (AbsoluteValue.nonneg _ _) hc).1 h1
  simpa using ((hE4 (p : ℤ)).2).mpr h2

theorem part_one : ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L]
    [NumberField L] [IsGalois ℚ L] (ι : F →+* L),
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (RatAdjoinSimple lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (EmbeddingCompositum₃ ι τ)),
          (p : 𝓞 (EmbeddingCompositum₃ ι τ)) ∈ w.asIdeal ∧ Cong w (EmbeddingCompositum₃.left ι τ lam) (EmbeddingCompositum₃.right ι τ lam) ∧
          ∀ a : F, Core.finitePlaceAbs w (EmbeddingCompositum₃.left ι τ a) ≤ 1 →
            Core.finitePlaceAbs w (EmbeddingCompositum₃.right ι τ a - EmbeddingCompositum₃.left ι τ a) < 1) := by
  intro F _ _ lam L _ _ _ ι p hp hp2 hdvd
  rcases IsogenyEstimate.F.F2L_holds F lam L ι p hp hp2 hdvd with ⟨v, hpv, hv⟩ | ⟨s, hs, w, hpw, hcong, hin⟩
  · left
    obtain ⟨w0, c, hc, hwc⟩ := IsogenyEstimate.G.PlaceDown_holds F L ι v
    obtain ⟨hF1, _, _, _, hF5, _⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds F w0
    have hp0 := prime_mem_below ι v w0 c hc hwc p hpv
    refine ⟨w0, hp0, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_not] at hno
      have e1 : Core.finitePlaceAbs w0 lam = 1 := (hF1 lam).2 hno.1
      have e2 : Core.finitePlaceAbs w0 (1 - lam) = 1 := (hF1 _).2 hno.2
      rcases hv with h | h
      · exact h (by rw [hwc, e1, one_pow])
      · exact h (by rw [← map_one ι, ← map_sub, hwc, e2, one_pow])
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (hF5 p hp hp0).1
  · right
    set τ : F →+* L := (s : L →+* L).comp ι with hτ
    refine ⟨τ, hs, ?_⟩
    obtain ⟨w0, c, hc, hwc⟩ := IsogenyEstimate.G.PlaceDown_holds (EmbeddingCompositum₃ ι τ) L (algebraMap (EmbeddingCompositum₃ ι τ) L) w
    have hl : ∀ a : F, algebraMap (EmbeddingCompositum₃ ι τ) L (EmbeddingCompositum₃.left ι τ a) = ι a := fun _ => rfl
    have hr : ∀ a : F, algebraMap (EmbeddingCompositum₃ ι τ) L (EmbeddingCompositum₃.right ι τ a) = s (ι a) := fun _ => rfl
    have hnn : ∀ y : EmbeddingCompositum₃ ι τ, 0 ≤ Core.finitePlaceAbs w0 y := fun _ => AbsoluteValue.nonneg _ _
    have hdiff : ∀ a : F, algebraMap (EmbeddingCompositum₃ ι τ) L (EmbeddingCompositum₃.right ι τ a - EmbeddingCompositum₃.left ι τ a) = s (ι a) - ι a :=
      fun a => by rw [map_sub, hl, hr]
    refine ⟨w0, prime_mem_below _ w w0 c hc hwc p hpw, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hcong.1
      rw [show (2 : L) = algebraMap (EmbeddingCompositum₃ ι τ) L 2 from (map_ofNat _ 2).symm, hwc] at h
      exact (pow_eq_one_iff' (hnn _) hc).1 h
    · have h := hcong.2.1
      rw [← hl, hwc] at h
      exact (pow_eq_one_iff' (hnn _) hc).1 h
    · have h := hcong.2.2.1
      rw [← hl, ← map_one (algebraMap (EmbeddingCompositum₃ ι τ) L), ← map_sub, hwc] at h
      exact (pow_eq_one_iff' (hnn _) hc).1 h
    · have h := hcong.2.2.2
      rw [← hdiff, hwc] at h
      exact (pow_lt_one_iff' (hnn _) hc).1 h
    · intro a ha
      have h1 : Core.finitePlaceAbs w (ι a) ≤ 1 := by
        rw [← hl, hwc]
        exact (pow_le_one_iff' (hnn _) hc).2 ha
      have h2 := hin (ι a) h1
      rw [← hdiff, hwc] at h2
      exact (pow_lt_one_iff' (hnn _) hc).1 h2

end IsogenyEstimate.F.DiscriminantValuationBound
