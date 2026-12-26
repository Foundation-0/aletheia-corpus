/- Reading edition
Defines effective normal-form bounds for non-exceptional multiplicity-six dominant parts
and combines sign-threshold and window hypotheses to prove an effective negativity
theorem.
-/

import P.Roth.C.ClassificationProofPlanStatements
import P.Roth.C.CriticalClassNegativeSearch

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

def MultSixNormalFormBounds (a b c g κ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a' : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a' u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      dominantMultiplicitySum β Q = 6 → ¬IsCriticalClass2 7 β Q → ¬IsStableClass2 β Q → ¬IsOscillatingClass2 β Q →
        ∃ (l z : ℂ) (A B C g₀ : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 1 / ((a k H : ℝ) + 1) ≤ A ∧
          A ≤ b k H ∧ |B| ≤ b k H ∧ |C| ≤ c k H ∧
          (∀ q : ℕ, 0 < q → 1 / ((κ k H : ℝ) + 1) ^ q ≤ ‖l ^ q - 1‖) ∧
          (∀ m : ℕ, l ^ m ≠ z → 1 / ((κ k H : ℝ) + 1) ^ (m + 1) ≤ ‖l ^ m - z‖) ∧
          (1 / ((g k H : ℝ) + 1) ≤ -g₀ ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) ∧
          ∀ (x : ℝ) (m : ℕ), realDominantPart β Q x m = dominantModulus2 β ^ m *
            ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀)

def HasComputableMultSixBounds : Prop :=
  ∃ a b c g κ : ℕ → ℕ → ℕ, Computable₂ a ∧ Computable₂ b ∧ Computable₂ c ∧ Computable₂ g ∧
    Computable₂ κ ∧ MultSixNormalFormBounds a b c g κ

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computable_mult_six_neg_bound {α : Type} [Primcodable α] {M a b c g κ : α → ℕ}
    (hM : Computable M) (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (hg : Computable g) (hκ : Computable κ) :
    Computable fun x => criticalSearchBound (M x) (a x) (b x) (c x) (g x) (κ x) := by
  have add := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_add.to_comp.comp hf hf' : Computable fun x => f x + f' x)
  have mul := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_mul.to_comp.comp hf hf' : Computable fun x => f x * f' x)
  have pow := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (primrec_nat_pow.to_comp.comp hf hf' : Computable fun x => f x ^ f' x)
  have hComputableNatConst := fun n : ℕ => (Computable.const n : Computable fun _ : α => n)
  unfold criticalSearchBound
  exact mul (hComputableNatConst 16) (pow hκ (add (add (add (add hM (mul hg (add (mul (hComputableNatConst 72) hb)
    (mul (hComputableNatConst 32) hc)))) (mul (hComputableNatConst 16) (pow hκ hM))) (mul (mul (hComputableNatConst 18) ha) hc)) (hComputableNatConst 24)))

theorem pos_card_and_radius_of_mult_six {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : ∀ i, β i ≠ 0) (hD : dominantMultiplicitySum β Q = 6) : 0 < s ∧ 0 < dominantModulus2 β := by
  obtain ⟨i, hi⟩ : (maximalModulusIndices β).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    simp [dominantMultiplicitySum, h] at hD
  refine ⟨Fin.pos i, ?_⟩
  have : ‖β i‖ = dominantModulus2 β := (Finset.mem_filter.mp hi).2
  rw [← this]
  exact norm_pos_iff.mpr (hβ i)

theorem mult_six_negative_witness_computable (hThreshold6 : ComputableSignAgreementThreshold) (hOscillating2 : OscillatingWindowEffective)
    (hMultSix : HasComputableMultSixBounds) : CriticalNegativeEffective := by
  obtain ⟨threshold, hThresholdAux, hS⟩ := hThreshold6
  obtain ⟨hLinear, W, hOscThresholdComp, hW, hL⟩ := hOscillating2
  obtain ⟨a, b, c, g, κ, ha, hb, hc, hg, hκ, hP⟩ := hMultSix
  refine ⟨fun p => max (max p.1 (hLinear p.2.1 p.2.2) + W p.2.1 p.2.2)
    (criticalSearchBound (max p.1 (threshold p.2.1 p.2.2)) (a p.2.1 p.2.2 + 1) (b p.2.1 p.2.2)
      (c p.2.1 p.2.2) (g p.2.1 p.2.2 + 1) (κ p.2.1 p.2.2 + 1)), ?_, ?_⟩
  · have hN : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have hk : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have two := fun {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) =>
      (hf.comp hk hH : Computable fun p : ℕ × ℕ × ℕ => f p.2.1 p.2.2)
    have succ := fun {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) =>
      (Primrec.nat_add.to_comp.comp hf (Computable.const 1) :
        Computable fun p : ℕ × ℕ × ℕ => f p + 1)
    have hComputableCombine := fun {f f' : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hf' : Computable f') =>
      (Primrec.nat_max.to_comp.comp hf hf' : Computable fun p => max (f p) (f' p))
    exact hComputableCombine (Primrec.nat_add.to_comp.comp (hComputableCombine hN (two hOscThresholdComp)) (two hW))
      (computable_mult_six_neg_bound (hComputableCombine hN (two hThresholdAux)) (succ (two ha)) (two hb) (two hc)
        (succ (two hg)) (succ (two hκ)))
  · intro N k H a' u hu r hr s β Q hf hD hStabilityInput hstab
    by_cases hCond22 : IsOscillatingClass2 β Q
    · obtain ⟨m, hm1, hmLe16, hneg⟩ := hL k H a' u hu r hr s β Q hf hCond22
        (max N (hLinear k H)) (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, le_trans hmLe16.le (le_max_left _ _), hneg⟩
    obtain ⟨hs, hρ⟩ := pos_card_and_radius_of_mult_six hf.2.1 hD
    obtain ⟨l, z, A, B, C, g₀, hl, hz, hA, hAStep, hBb, hC, hLamBound, hLogNonneg, hCases, hV⟩ :=
      hP k H a' u hu r hr s β Q hf hD hStabilityInput hstab hCond22
    have hCastSucc : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := fun n => by push_cast; ring
    obtain ⟨m, hm1, hmLe16, hneg⟩ := exists_negative_critical_index (a := a k H + 1) (g := g k H + 1)
      (κ := κ k H + 1) hl hz (Nat.succ_pos _) (by rw [hCastSucc]; exact hA) hAStep hBb hC (by omega)
      (by rw [hCastSucc]; exact hLamBound) (by rw [hCastSucc]; exact hLogNonneg)
      (hCases.imp (fun h => ⟨Nat.succ_pos _, by rw [hCastSucc]; exact h⟩) id) (max N (threshold k H))
    refine ⟨m, le_trans (le_max_left _ _) hm1, le_trans hmLe16 (le_max_right _ _), ?_⟩
    have hDiagonalNeg : realDominantPart β Q m m < 0 := by
      rw [hV]
      exact mul_neg_of_pos_of_neg (pow_pos hρ m) hneg
    have hpos := hS k H a' u hu r hr s β Q hf hs m (le_trans (le_max_right _ _) hm1)
    have : (u (skolemResiduePeriod k * m + r) : ℝ) < 0 := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) hDiagonalNeg.le
      linarith
    exact_mod_cast this

end ArithmeticCore.Roth2.Positivity2
