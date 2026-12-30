import PCurvature.Monodromy.HullContainsProducts
import PCurvature.Monodromy.Scales.Main
import PCurvature.Monodromy.SiegelLemma.Main

noncomputable section
namespace PCurvatureTheory.Monodromy
open Hull Filter Real MvPolynomial Module NumberField
open Fintype (card)
variable {F ξ σ Λ X X' R : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Λ] [Fintype X] [Fintype X'] {ι : F →+* ℂ}
  [NormedCommRing R] [NormedAlgebra ℂ R]

theorem FromFamily.comp {p : X → MvPolynomial ξ ℂ} {rel d ν B β} {Q : Λ → X → ℂ} (h : FromFamily p rel d ν B β Q) (e : X' → X) :
    FromFamily (p ∘ e) rel d ν B β (Q · ∘ e) := by
  obtain ⟨ζ, a, b, h⟩ := h
  refine ⟨ζ, a, b, fun l => combo_subset ((h l).map (.funLeft ℂ ℂ e)) ?_⟩
  rintro _ ⟨_, ⟨t, ht, i, j, rfl⟩, rfl⟩
  exact ⟨t, ht, i, j, rfl⟩

theorem Controls.inr {p : X' ⊕ X → R} {I β η} {Q : Λ → _} (h : Controls p I β η Q) (hη : 0 ≤ η) : Controls (p ∘ .inr) I β η (Q · ∘ .inr) := by
  intro o a
  obtain ⟨i, hi, h⟩ := h o (Sum.elim 0 a)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, mul_zero, Finset.sum_const_zero, zero_add] at h
  refine ⟨i, hi, h.trans ?_⟩
  gcongr _ * (_ + _ * ?_)
  simp [pi_norm_le_iff_of_nonneg, norm_le_pi_norm]

theorem Approx.Reaches.close {A : Approx ξ ι} {θ : MvPolynomial ξ ℂ →ₐ[ℂ] R} {w L Y C} (h : A.Reaches θ w L Y) (hC : A.Bounded w C) {H T : ℝ} (h₀ : 0 ≤ L)
    (hL : card σ * (C + 4) + H + T + 3 ≤ L) : ∀ᶠ N : ℕ in atTop, ∀ (I : Submodule ℂ R) (Q : Λ → _),
      Controls (A.vals σ θ) I (exp (1 * N)) (exp (-(card σ * C + card σ + H + T + 3) * N)) Q → ∀ ℓ : Jet Unit σ (w * N) ℂ, (∀ k, ‖ℓ k‖ ≤ exp (H * N)) →
      (∀ x ∈ A.body w N Q, ‖∑ k, ℓ k * x k‖ ≤ exp (-(card σ + T + 3) * N)) → ∀ y : σ → _, (∀ s, y s ∈ Y N) → ∀ o : R, ‖o‖ ≤ 1 →
      Close I (exp (-T * N)) (o * ∑ k, ℓ k • Monodromy.tens (fun s => cut _ (y s)) k) := by
  filter_upwards [h.tens σ hC h₀, hC.coord σ, card_le σ 1 w, eventually_ge_atTop 1] with N h b hc hN I Q hQ ℓ hℓ kills y hy o ho
  rw [one_mul] at hc
  obtain ⟨x, hx, le⟩ := h y hy
  let φ : Jet Unit σ (w * N) R →ₗ[ℂ] R := o • ∑ k, ℓ k • LinearMap.proj k
  have e x : φ x = o * ∑ k, ℓ k • x k := by simp [φ]
  rw [← e]
  refine ((Close.combo φ hx (exp_nonneg (-(card σ + T + 1) * N)) ?_).of_norm_le (η' := exp (-(T + 1) * N)) ?_).mono
    (add_le_exp hN le_rfl (mul_le_exp le_rfl le_rfl le_rfl))
  swap
  · rw [← map_sub, e]
    refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ho).trans
      ((norm_sum_le_card (x := exp (-(T + 2) * N)) fun k => ?_).trans (mul_le_exp hc le_rfl)))
    rw [norm_smul]; exact mul_le_exp (hℓ k) ((norm_le_pi_norm _ k).trans le)
  rintro _ ⟨o', ho', f, hf, rfl⟩
  have : φ (o' • pair _ f (A.vals σ θ)) = o * o' * ∑ μ, (∑ k, ℓ k • coord f k) μ • A.vals σ θ μ := by
    rw [e, mul_assoc]; congr 1
    simp only [Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]; simp [pair, Finset.mul_sum, Finset.smul_sum, mul_smul]
  rw [this]
  refine Close.mono (hQ _ _) ((mul_le_of_le_one_left (by positivity) (by simpa using norm_mul_le_of_le ho ho')).trans
    (add_le_exp hN (mul_le_exp (b := -(card σ + T + 3)) le_rfl ?_ le_rfl) (mul_le_exp (b := 1 + (H + card σ * C)) le_rfl ?_ le_rfl)))
  · refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun l => le_of_eq_of_le ?_ (kills _ ⟨l, f, hf, rfl⟩)
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; simp [pair, Finset.mul_sum, mul_comm (Q l _), mul_assoc]
  refine (norm_sum_le_card (x := exp ((H + card σ * C) * N)) fun k => ?_).trans (mul_le_exp hc le_rfl)
  rw [norm_smul]; exact mul_le_exp (hℓ k) (b f hf k)

theorem criterion [Fintype ξ] [IsGalois ℚ F] (K : TheoremK) (hι : ¬ComplexEmbedding.IsReal ι) {z : ξ → ℂ} (hz : ∃ i, Transcendental ℚ (z i))
    {rel : Finset (MvPolynomial ξ F)} (hrel : ∀ h ∈ rel, eval₂ ι z h = 0) {Y : ℕ → Set (PowerSeries F)} {b : ℝ} (hb : 0 ≤ b)
    (short : ∀ w : ℕ, 1 ≤ w → ∀ᶠ N : ℕ in atTop, ∀ y ∈ Y N, Short (exp (b * w * N)) (cut (w * N) y))
    (thin : ∀ (n : ℕ) [NeZero n] (d ν B : ℕ), d ≤ 2 * n → ∀ G : ℝ, ∀ ε > 0, ∀ᶠ w : ℕ in atTop, ∃ C, ∀ᶠ L in atTop, ∃ A : Approx ξ ι,
      A.Bounded w C ∧ A.Reaches (aeval z) w L (PowerSeries.map ι '' Y ·) ∧ A.Thin (Fin n) rel d ν B w (G * w + 2) ε) :
    ∃ (n d : ℕ) (_ : NeZero n), 2 * n ≤ d + 1 ∧ ∀ ε > (0 : ℝ), ∀ᶠ w : ℕ in atTop, ∃ H : ℝ,
      ∀ (k₀ : ℕ) (R : Type) [NormedCommRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R] (θ : MvPolynomial ξ ℂ →ₐ[ℂ] R),
      Function.Surjective θ → RingHom.ker θ ≤ point z ^ k₀ ⊔ closure ι z → ∀ Y' : ℕ → Set (PowerSeries R),
      (∃ C, ∀ L, ∃ A : Approx ξ ι, A.Bounded w C ∧ A.Inside (aeval z) w L (PowerSeries.map ι '' Y ·) ∧ A.Reaches θ w L Y') →
      ∀ T : ℝ, ∃ᶠ N : ℕ in atTop, ∃ Φ : Set (Jet Unit (Fin n) (w * N) F), (∀ ℓ ∈ Φ, Low (exp (H * N)) ℓ) ∧
        (1 - 5 * ε) * (w * N) ^ n ≤ finrank F (Submodule.span F Φ) ∧
        ∀ k ≤ k₀, ∃ I : Submodule ℂ R, (∀ f ∈ point z ^ k, θ f ∈ I) ∧ finrank ℂ I + (k + d - 1).choose d ≤ finrank ℂ R ∧
          ∀ ℓ ∈ Φ, ∀ y : Fin n → _, (∀ s, y s ∈ Y' N) → ∀ o : R, ‖o‖ ≤ 1 →
            Close I (exp (-T * N)) (o * ∑ k, ι (ℓ k) • tens (fun s => cut _ (y s)) k) := by
  obtain ⟨d, hd, ν, B, scale⟩ := exists_scale ι z hz
  obtain ⟨n, _, le, ge⟩ : ∃ n, NeZero n ∧ d ≤ 2 * n ∧ 2 * n ≤ d + 1 := ⟨(d + 1) / 2, ⟨by omega⟩, by omega⟩
  refine ⟨n, d, inferInstance, ge, fun ε hε => ?_⟩
  have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  set G : ℝ := 2 * finrank ℚ F * (card (Fin n) * b + card (Fin n) + 4) with hG
  filter_upwards [thin n d ν B le G ε hε, eventually_ge_atTop 1] with w ⟨C, thin⟩ hw
  obtain ⟨L, ⟨A, hC, reach, thin⟩, h₀, hL⟩ := (thin.and ((eventually_ge_atTop 0).and (eventually_ge_atTop (card (Fin n) * (C + 4) + G * w + 2)))).exists
  obtain ⟨δ, hδ, δ₁, thin⟩ := thin.near
  obtain ⟨H, forms⟩ := exists_forms ι (card (Fin n) * (b * w) + (card (Fin n) + 2) + 1)
  refine ⟨H, fun k₀ R _ _ _ θ surj ker Y' ⟨C', deep⟩ T => ?_⟩
  obtain ⟨ρ, forms⟩ := forms (card (Fin n) + T + 3)
  obtain ⟨D, forms⟩ := forms (card (Fin n) * C' + 1 + 1)
  obtain ⟨η, hη, hD⟩ := exists_pos_mul_lt (show 0 < ε * w ^ n by positivity) D
  obtain ⟨L', h₁, h₂, h₃⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop (card (Fin n) * (C' + 3) + ρ + 4)).and
    (eventually_ge_atTop (card (Fin n) * (C' + 4) + H + T + 3)))).exists
  obtain ⟨A', hC', inside, reach'⟩ := deep L'
  obtain ⟨𝒰, Λ, _, c, Q, top, orth, small, scale⟩ := scale _ (Sum.elim (A.pp (Fin n)) (A'.pp (Fin n))) rel hrel k₀ R θ surj ker δ hδ
  have size : ∀ᶠ N : ℕ in 𝒰, ∀ l, exp (-1 * N) ≤ ‖c l N‖ ∧ ‖c l N‖ ≤ exp (1 * N) :=
    (scale 0).mono fun N h l => ⟨(exp_le (by linarith)).trans (h.1 l).1, (h.1 l).2.trans (exp_le δ₁)⟩
  have h : A.Coords 𝒰 c z (Q · · ∘ .inl) := ⟨top, orth, size, fun _ _ => small .., fun L => (scale L).mono fun N h μ => h.2.1 (.inl μ)⟩
  have h' : A'.Coords 𝒰 c z (Q · · ∘ .inr) := ⟨top, orth, size, fun _ _ => small .., fun L => (scale L).mono fun N h μ => h.2.1 (.inr μ)⟩
  refine (Eventually.frequently ?_).filter_mono top
  filter_upwards [h.near K hι h' hC' (h.mem_hull hC (short w hw) reach h₀ hL) inside h₁ h₂ hη, top thin, top forms, top (hC'.pair (Fin n)),
    top (reach'.close (Λ := Λ) hC' h₁ h₃), top (card_le (Fin n) 1 w), top (card_le (Fin n) 6 w), scale (card (Fin n) * C' + card (Fin n) + H + T + 3),
    eventually_all.2 fun l => eventually_all.2 fun x => (small l x).norm_le top ι one_pos]
    with N near thin forms bound close c₁ c₄ ⟨_, _, family, jets⟩ hQ
  obtain ⟨Φ, hΦ, rank⟩ := forms _ (by simpa using c₁) _ (fun _ h => h.1) _ _ (by rintro _ ⟨l, f, hf, rfl⟩; exact bound f hf _ _ fun _ => hQ ..) near
  refine ⟨Φ, fun ℓ h => (hΦ ℓ h).1, ?_, fun k hk => ?_⟩
  · have := (thin Λ _ (family.comp .inl)).finrank_hull_le (a := card (Fin n) * (b * w) + (card (Fin n) + 2) + 1) (by positivity) (by simpa using c₄)
    set s : ℕ := finrank F (hull ι (conv (A.body w N fun l => (fun x => ι (Q N l x)) ∘ .inl)) (G * w) (card (Fin n) * (b * w) + (card (Fin n) + 2) + 1) N)
    change _ ≤ _ + 2 * (s : ℝ) + _ at rank
    have w₁ : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have : (s : ℝ) - ε * (w * N) ^ n ≤ s / 2 := le_of_mul_le_mul_left (a := G * w) (by
      simp only [finrank_bot, Nat.cast_zero, zero_add, Fintype.card_fin] at this hG
      refine this.trans ?_
      rw [hG]; linarith [mul_le_mul_of_nonneg_left w₁ (show (0 : ℝ) ≤ finrank ℚ F * (n + 4) * s by positivity)]) (by positivity)
    simp [mul_pow] at rank this ⊢
    linarith [mul_le_mul_of_nonneg_right hD.le (show (0 : ℝ) ≤ N ^ n by positivity)]
  obtain ⟨I, mem, rank, hI⟩ := jets k hk
  refine ⟨I, mem, rank, fun ℓ hℓ => close I _ (fun o a => Close.mono (hI.inr (exp_nonneg _) o a) ?_) _
    (fun k => (norm_embedding_le_house _ ι).trans ((hΦ ℓ hℓ).1 k).2) (hΦ ℓ hℓ).2⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (exp_le δ₁) (norm_nonneg _)) le_rfl) (norm_nonneg _)

end PCurvatureTheory.Monodromy
