import AbcConjecture.NumberFields.RelativeDiscriminant.RationalProductFormula

noncomputable section
namespace AbcNumberFields.Relative
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four
open AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.V.Rational (specialize Family HasForm Free Dependent Presents)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded QuotHeight)
open AbcNumberFields.V.EffectiveHeightInequalities.Gate.BoundedAssemblyReduction (quotBound bounded_mono coverSize_mono ht_quot_le)
open Fintype (card)

private theorem sq_add_le_pow_four {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem sq_le_eight_mul (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem natCast_le_pow {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem one_le_pow_mul_ratio {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (hρ' : 1 ≤ P ^ E * ρ') (hgδ : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have hPE : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have hPT : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (natCast_le_pow hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hρ'0 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hT0 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ hT0, mul_min_of_nonneg _ _ hT0, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right hPT hρ'0.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left hρ' (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right hPT hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right hPE (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left hgδ hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem rationalPowerFromParts : RationalPowerFromParts := by
  intro levels conclusion scale denominator a G G' hS master merge system input _special quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn hnσ _etale hforms hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hδ0 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := sq_add_le_pow_four (s := g + a) (by omega)
  obtain ⟨den, cof, num, hdenB, hcofB, hnumB, hpres⟩ :=
    system γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (coverSize_mono hcover (by omega))
  obtain ⟨gI, hgI⟩ : ∃ gI : ℕ, gI = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = quotBound G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, hNG, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G gI + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨gM, hgM⟩ : ∃ gM : ℕ, gM = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have hlev := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ hNG)
  rw [← hgI, ← hk', ← hgM] at hlev
  have hφζ : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h8 := sq_le_eight_mul (g + a)
  obtain ⟨ρ', hρ'G, hmaster⟩ := master (Option γ) (Free (σ ⊕ ν) φ) (Dependent ζ φ) (Option σ)
    den num Free.coordinate (.inr (.inr 0)) n k' e gM Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (bounded_mono hdenB (by omega)) (fun l => bounded_mono (hnumB l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have hρG : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact one_le_pow_mul_ratio (by linarith [Nat.cast_nonneg (α := ℝ) Q]) hρ'G hδ hlev
  have hρ'0 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G gM * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hApos : (0 : ℝ) < card γ + 3 := by positivity
  have hBpos : (0 : ℝ) < 4 * N + 1 := by positivity
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have hργ : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hApos).mp h1
    linarith
  have hρδ : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hBpos).mp h1
    linarith
  have hCk : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have hδk : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ0.le]
  refine ⟨ρ, hρG, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G gI) (G gM) (G' g) N den
    cof num δ C H r ρ ρ' hpres hforms ?_ hN hmaster ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) hCk (by omega) hδk hρ0 hρ1 hργ hρδ⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e gI den cof num hn hW hpres (by omega)
      (coverSize_mono hcover (by omega)) (bounded_mono hdenB (by omega))
      (bounded_mono hcofB (by omega)) (fun l => bounded_mono (hnumB l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ hJ hc ht' hϑ
    have hcov := coverSize_mono hcover (show g ≤ g + a by omega)
    have hJ0 : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left hJ0 (by linarith)
    have hCJ : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this hJ0
    rw [hH]
    exact ⟨fun f i => ht_quot_le quot (hcov.2.2.1 f i) hcov.1 hcard hJ c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hCJ) (hϑ.trans hCJ),
      fun f => ht_quot_le quot (hcov.2.2.2 f) hcov.1 hcard hJ c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hCJ) (hϑ.trans hCJ)⟩

end AbcNumberFields.Relative
