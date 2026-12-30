import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements

noncomputable section
namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open MvPolynomial AbcVojtaHyperbolicity Height AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)
open AbcNumberFields.Relative (At TangentTo height)
variable {F : Type} [Field F]

namespace TorusViolatorOf

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨P, hP, ⟨hdeg, hsum⟩, hev⟩ := h
  exact ⟨P, hP, ⟨hdeg.trans he, hsum.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hev⟩

theorem one_le_height [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 1 ≤ height c₀ := by
  have : 0 ≤ ∑ k, ht (c₀ k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  simp only [height]
  linarith

theorem add_le_apply {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by positivity) _) (hG.2 b)

theorem iterate_mono {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] g) fun n => ?_) h
  have := add_le_apply hG (G^[n] g)
  simp only [Function.iterate_succ_apply']
  omega

end TorusViolatorOf

open TorusViolatorOf in
theorem torusViolatorOf : TorusViolatorOf := by
  intro loss init ratios a G hfair step hiso F _ _ σ _ _ r K k δ l y g ρ x v hr hk hK hρ hy hl ha hx
    hv hH hgain
  set H := ∑ i, ht (x i)
  set M := G^[3 * K + 3] g
  set η := scaleLoss M F
  have η1 : 1 ≤ η := ((loss F).2 M).1
  have hKl : K + 1 ≤ l := by
    have h1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 100 * k := by omega
    have h3 : 1 ≤ y + K + 1 := by omega
    calc K + 1 ≤ (K + 1) ^ 2 := h1
      _ = 1 * (K + 1) ^ 2 * 1 := by ring
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := by gcongr
      _ ≤ l := hl
  have hla : l + 1 < a := lt_of_lt_of_le (Nat.lt_two_pow_self) ha
  have haK : card σ + r ≤ a := by omega
  have hcard : card σ < K := by omega
  have hM10 : 10 ≤ M := by
    have h1 := add_le_apply hfair g
    have h2 : G^[1] g ≤ M := iterate_mono hfair g (by omega)
    simp only [Function.iterate_one] at h2
    have h8 : 2 ^ 3 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨B, Q, hB0, hBM, hrat⟩ := ratios M K hM10
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hBpos : ∀ j ≤ K, 0 < B j := fun j hj => hM0.trans (hBM j hj)
  have hB0H : B 0 * (1 + η) ≤ H := (mul_le_mul_of_nonneg_right hB0 (by linarith)).trans (by exact_mod_cast hH)
  have hH0 : 0 ≤ H := (mul_pos (hBpos 0 (Nat.zero_le _)) (by linarith)).le.trans hB0H
  have hnone : ∀ j ≤ K, ∀ (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) A, 𝓛.Size (G^[3 * j] g) →
      At 𝓛 c₀ x (Matrix.of v) A → 𝓛.s = 0 →
      height c₀ ≤ H / B j → False := by
    intro j hj 𝓛 c₀ A hS hA hs hht
    have h1 := hiso F σ r _ 𝓛 c₀ x _ A haK hS hA hs
    have hGle : (G (G^[3 * j] g) : ℝ) ≤ M := by
      have : G (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_succ_apply' G]
        exact iterate_mono hfair g (by omega)
      exact_mod_cast this
    have hBj := hBpos j hj
    have h2 : height c₀ * B j ≤ H := (le_div_iff₀ hBj).1 hht
    have h3 := one_le_height c₀
    have h4 : (M : ℝ) * height c₀ < B j * height c₀ := mul_lt_mul_of_pos_right (hBM j hj) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hGle (by linarith : (0 : ℝ) ≤ height c₀)]
  have hmain : ∀ j ≤ card σ, Exceptional (2 ^ M) (x ∘ .inl) ∨ ∃ (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F)
      (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Size (G^[3 * j] g) ∧ At 𝓛 c₀ x (Matrix.of v) A ∧
      𝓛.s + j ≤ card σ ∧ (∀ i, 𝓛.ρ i = rename .inr (ρ i)) ∧ height c₀ + η ≤ H / B j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨𝓛, c₀, A, hS, hA, hs, hh, hρ'⟩ := init F σ r g ρ x v (fun i => (hρ i).2) hx hv
      refine Or.inr ⟨𝓛, c₀, A, by simpa using hS, hA, by omega, hρ', ?_⟩
      rw [hh, le_div_iff₀ (hBpos 0 (Nat.zero_le _)), mul_comm]
      exact hB0H
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hE | ⟨𝓛, c₀, A, hS, hA, hs, hρ', hht⟩
      · exact Or.inl hE
      have hjK : j < K := by omega
      rcases Nat.eq_zero_or_pos 𝓛.s with hs0 | hs0
      · exact (hnone j hjK.le 𝓛 c₀ A hS hA hs0 (by linarith)).elim
      have hGG : G (G (G^[3 * j] g)) ≤ M := by
        have e : G^[3 * j + 1 + 1] g = G (G (G^[3 * j] g)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [← e]
        exact iterate_mono hfair g (by omega)
      have hG1 : G (G^[3 * j] g) ≤ M := le_trans (by have := add_le_apply hfair (G (G^[3 * j] g)); omega) hGG
      have hG3 : G^[3] (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_add_apply]
        exact iterate_mono hfair g (by omega)
      have hh1 := one_le_height c₀
      have hBj := hBpos j hjK.le
      have hQ : (0 : ℝ) < (Q j : ℝ) + 1 := by positivity
      have hbase : ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (height c₀ + η) ≤ H := by
        calc ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (height c₀ + η)
            ≤ ((Q j : ℝ) + 2) ^ M * (1 + 2 ^ M) * (height c₀ + η) := by
              gcongr
              · linarith [(Nat.cast_nonneg (Q j) : (0 : ℝ) ≤ Q j)]
              · norm_num
          _ ≤ B j * (height c₀ + η) := mul_le_mul_of_nonneg_right (hrat j hjK).1 (by linarith)
          _ ≤ H := by rw [mul_comm]; exact (le_div_iff₀ hBj).1 hht
      rcases step F σ r K k δ l y (G^[3 * j] g) (Q j) 𝓛 c₀ x (Matrix.of v) A H η hr hs0
          hk hK (fun i => ⟨ρ i, hρ' i, (hρ i).1⟩) hy hl ha hS hA rfl hgain (((loss F).2 _).2.2 _ hGG) hbase with
        hE | ⟨𝓛', c', A', hS', hA', hs', hρ'', hht'⟩
      · exact Or.inl (exceptional_mono hE (Nat.pow_le_pow_right (by norm_num) hG1))
      refine Or.inr ⟨𝓛', c', A', ?_, hA', by omega, fun i => hρ'' i _ (hρ' i), ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply]
        exact hS'
      have hN : ((G^[3] (G^[3 * j] g) : ℕ) : ℝ) ≤ M := by exact_mod_cast hG3
      have hfirst : (2 : ℝ) ^ G (G^[3 * j] g) * (height c₀ + η) ≤ 2 ^ M * (H / B j) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two hG1) hht (by linarith) (by positivity)
      have hmax : max ((2 : ℝ) ^ G (G^[3 * j] g) * (height c₀ + η)) (H / ((Q j : ℝ) + 1)) ≤
          2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1) :=
        max_le (le_add_of_le_of_nonneg hfirst (div_nonneg hH0 hQ.le))
          (le_add_of_nonneg_left (by positivity))
      have hmax0 : 0 ≤ max ((2 : ℝ) ^ G (G^[3 * j] g) * (height c₀ + η)) (H / ((Q j : ℝ) + 1)) :=
        le_max_of_le_right (div_nonneg hH0 hQ.le)
      calc height c' + η ≤ height c₀ + η + (G^[3] (G^[3 * j] g) : ℕ) *
            max (2 ^ G (G^[3 * j] g) * (height c₀ + η)) (H / ((Q j : ℝ) + 1)) := by linarith
        _ ≤ H / B j + (M : ℝ) * (2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1)) :=
          add_le_add hht (mul_le_mul hN hmax hmax0 hM0.le)
        _ = H * ((1 + M * 2 ^ M) / B j + M / ((Q j : ℝ) + 1)) := by ring
        _ ≤ H * (1 / B (j + 1)) := mul_le_mul_of_nonneg_left (hrat j hjK).2 hH0
        _ = H / B (j + 1) := by ring
  rcases hmain (card σ) le_rfl with hE | ⟨𝓛, c₀, A, hS, hA, hs, -, hht⟩
  · exact hE
  · exact (hnone (card σ) hcard.le 𝓛 c₀ A hS hA (by omega) (by linarith)).elim

end AbcNumberFields.Points
