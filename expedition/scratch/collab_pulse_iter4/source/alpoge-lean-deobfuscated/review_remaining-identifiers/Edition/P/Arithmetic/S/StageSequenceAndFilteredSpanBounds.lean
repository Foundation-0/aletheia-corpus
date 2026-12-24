/- Reading edition
Defines a sequence of stage spaces, bounds its length and parameters, and combines earlier
span inclusions with filtration estimates to establish the stage sequence bound.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework
import P.Arithmetic.W.WittSpanBoundCalculus

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (UniformCoordPolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound weightedSpanLawsStatement)
open ArithmeticCore.FixedDegree2.WittSpanCalculus

namespace StageSequenceBound

theorem le_of_power_le_hundred {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) : x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)

theorem stage_parameters_le_sixth_power {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + stageWeightParameter m D n + stageThresholdBound m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold stageThresholdBound stageWeightParameter
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega

theorem enlarged_size_le_seventh_power {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith

theorem stage_sequence_length_le {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (stageThresholdBound m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold stageThresholdBound stageWeightParameter
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith


theorem twice_depth_add_two_le_parameter (m D n : ℕ) : 2 * m + 2 ≤ stageWeightParameter m D n := by
  unfold stageWeightParameter
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega

theorem twice_mul_product_le_fourth_power {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith

theorem product_le_shifted_square {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith

theorem power_sum_le_power_thirty_six {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤ (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 := Nat.pow_le_pow_left (by have := enlarged_size_le_seventh_power hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have hPowSucc : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith

theorem eleventh_power_le_power_seventy_seven {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (enlarged_size_le_seventh_power hw) 11
  rwa [← pow_mul] at h

def stageSlot (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none

def stageSequence {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : Wiring s r φ) (z : SystemData2 s r φ (WittVector p S)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then stageSpace p m Γ T (a / L) (s - a % L) P z Q else {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}

theorem stage_space_subset_prior_span {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type} [Field K]
    [CommRing S] [Algebra K S] {P : Wiring s r φ} {z : SystemData2 s r φ (WittVector p S)} {Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (hSLt : s < j + L) (ha : θ' * L + (s - j) < a) :
    stageSpace p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, stageSequence p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have hDivEq : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have hMod3 : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold stageSequence
  simp only [hc, ↓reduceIte, hDivEq, hMod3, Nat.sub_sub_self hjs]
  exact hy

section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]

omit [CharP K p] in
theorem relation_space_mono (hReindexMono2 : FilteredSpanReindexMono) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : SystemData2 s r φ (WittVector p S)) (h : k ≤ k') :
    differenceEquationSpan p m k ρ z ≤ differenceEquationSpan p m k' ρ z := by
  unfold differenceEquationSpan
  exact hReindexMono2 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (differenceChartEquations (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h

theorem combined_span_mono (hL : weightedSpanLawsStatement) (hReindexMono2 : FilteredSpanReindexMono) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : SystemData2 s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k) (hk : k' ≤ k) :
    Submodule.span K {b} * evalSpace p K (m + 1) y c ⊔ (𝔄 ⊔ differenceEquationSpan p m k' ρ z) * evalSpace p K (m + 1) w c ≤
      Submodule.span K {b} * evalSpace p K (m + 1) y k ⊔ (𝔄 ⊔ differenceEquationSpan p m k ρ z) * evalSpace p K (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (eval_space_monotone hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (relation_space_mono hReindexMono2 ρ z hk) _) (eval_space_monotone hL w (by exact_mod_cast hc)))

theorem combined_span_mul_le (hL : weightedSpanLawsStatement) {n baseDeg c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S) (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : baseDeg + c₄ ≤ k) :
    Submodule.span K {b} * evalSpace p K n y c₄ ⊔ 𝔄 * evalSpace p K n w baseDeg * evalSpace p K n w c₄ ≤
      Submodule.span K {b} * evalSpace p K n y k ⊔ (𝔄 ⊔ 𝓡) * evalSpace p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (eval_space_monotone hL _ (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact eval_space_monotone hL w (show (baseDeg : ℝ) + c₄ ≤ k by exact_mod_cast hc) (mul_mem_filtration hL w hy hy')

end Spaces

end StageSequenceBound


theorem stage_sequence_component : StageSequenceBound := by
  intro hChain hL hDomainAux hAEstimate hReindexMono2 _ hEnergy hAddStep G hGlobal m D
  obtain ⟨e, he, hE⟩ := hGlobal m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN hStageAux hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := stageWeightParameter m D (s + r)
  set Θ := stageThresholdBound m D (s + r)
  set L := s + 1 - P.j₁
  have hLPos : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, StageSequenceBound.stage_sequence_length_le (by omega) (by omega), StageSequenceBound.stageSlot s L Θ, ?_, ?_⟩
  · intro a j h
    unfold StageSequenceBound.stageSlot at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a hLPos
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ hAuxiliaryPolynomials hAnalyticOn hDir hSizeParams hBase hInvSize hSpanBounds k hk
  have hC : P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, hStageAux, hB, by omega, hp, hρ, hAuxiliaryPolynomials, hAnalyticOn, hDir, hSizeParams, hBase, hInvSize, hSpanBounds⟩
  have hWeightBounds : ∀ l, WittWeightBound p K (m + 1) w g (z.x l) ∧ ∀ levelStepCount, WittWeightBound p K (m + 1) w g (z.ν l levelStepCount) := hSpanBounds.1
  obtain ⟨-, hDegBound, -⟩ := hAuxiliaryPolynomials
  set kw := m + Γ + Θ + (g + 1) ^ 3 with hWeightAux2
  have hKwBound : kw ≤ (g + 2) ^ 6 := StageSequenceBound.stage_parameters_le_sixth_power (by omega) (by omega) (by omega)
  have hGammaLower : 2 * m + 2 ≤ Γ := StageSequenceBound.twice_depth_add_two_le_parameter m D (s + r)
  set gen := StageSequenceBound.stageSequence p m Γ T Θ L e P z Q with hgen
  set filtration := evalSpace p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have hCutMem : ∀ a theta11, theta11 ≤ Θ → theta11 * L + (s - P.j₁) < a →
      ActiveKeysBounded p m Γ (theta11 + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * filtration) := fun a theta11 hθ hlt =>
    hAddStep p m D W T θ B e t g Γ theta11 kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (StageSequenceBound.stage_space_subset_prior_span hθ hjs (by omega) hlt)
  have hOneMem : (1 : S) ∈ evalSpace p K (m + 1) w k :=
    eval_space_monotone hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := hDomainAux p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, slotDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => hDegBound b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l levelStepCount, WittWeightBound p K (m + 1) w (2 * g : ℕ) (P.auxiliary z j l levelStepCount) := by
    intro j l levelStepCount
    have hf : WittWeightBound p K (m + 1) w g (P.eventual_base_mem z j l levelStepCount) := by
      unfold Wiring.eventual_base_mem
      split_ifs
      · exact (hWeightBounds l).2 _
      · exact weighted_span_bound_one hL w g
      · exact weighted_span_bound_zero hL w g
    rw [two_mul]
    exact weighted_span_bound_mul3 hL w (hWeightBounds l).1 hf
  have hSubset : ∀ θ' j, stageSpace p m Γ T θ' j P z Q ⊆ (evalSpace p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, WittWeightBound p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      weighted_span_bound_mono6 hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (hWeightBounds l).1
    refine eval_space_monotone hL w ?_ (hAEstimate p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x (P.auxiliary z j) w Q I hQ hx
      fun l levelStepCount => hcols j l levelStepCount)
    exact_mod_cast StageSequenceBound.le_of_power_le_hundred (StageSequenceBound.twice_mul_product_le_fourth_power (by omega) (by omega)) (by norm_num) hk
  have hCoeffMem : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ evalSpace p K (m + 1) w k := by
    have h0 := pow_mem_evaluated_filtration hL w ((hWeightBounds P.l₁).1 0 (by omega)) (e * p ^ m)
    refine eval_space_monotone hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast StageSequenceBound.le_of_power_le_hundred (StageSequenceBound.product_le_shifted_square (by omega)) (by norm_num) hk
  have hkBound : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    StageSequenceBound.le_of_power_le_hundred (StageSequenceBound.power_sum_le_power_thirty_six hKwBound) (by norm_num) hk
  refine hChain K S φ (evalSpace p K (m + 1) w k) (differenceEquationSpan p m k ρ z) _ _ gen hOneMem ?_ ?_
  · intro a ha y hy
    by_cases hALt : a < (Θ + 1) * L
    · have hy' : y ∈ stageSpace p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, StageSequenceBound.stageSequence, hALt, ↓reduceIte] using hy
      refine ⟨hSubset _ _ hy', fun f => ?_⟩
      have hMod3 := Nat.mod_lt a hLPos
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hALt))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have hSlot4 : StageSequenceBound.stageSlot s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [StageSequenceBound.stageSlot, hALt]
      have hSpanProp : ActiveKeysBounded p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * filtration) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact hCutMem a q (by omega) (by omega)
      have hst := hEnergy p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC hGammaLower
        (by rw [hWeightAux2]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) hSpanProp
        (by simp only; omega)
        (fun j' hj' hjLt => by
          simp only at hj'
          exact StageSequenceBound.stage_space_subset_prior_span hθ hjLt (by omega) (by omega)) hy'
      have hkLarge : (2 * g + kw + 2) ^ 11 ≤ k :=
        StageSequenceBound.le_of_power_le_hundred (StageSequenceBound.eleventh_power_le_power_seventy_seven hKwBound) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (StageSequenceBound.stageSlot s L Θ a) f).coeff 0 ^ p ^ m} *
          evalSpace p K (m + 1) (P.variableAssignment z (StageSequenceBound.stageSlot s L Θ a) f) k ⊔ _
      rw [hSlot4]
      exact StageSequenceBound.combined_span_mono hL hReindexMono2 ρ z w _ _ _ hkLarge
        (StageSequenceBound.le_of_power_le_hundred hKwBound (by norm_num) hk) hst
    · have haEq : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, StageSequenceBound.stageSequence,  hALt, ↓reduceIte, Set.mem_singleton_iff] using hy
      subst hy'
      refine ⟨hCoeffMem, fun f => ?_⟩
      have hSlot4 : StageSequenceBound.stageSlot s      L Θ a = none := by simp [StageSequenceBound.stageSlot, hALt]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * filtration) hC (by omega) le_rfl
        (hCutMem a Θ le_rfl (by rw [haEq, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (StageSequenceBound.stageSlot s L Θ a) f).coeff 0 ^ p ^ m} *
          evalSpace p K (m + 1) (P.variableAssignment z  (StageSequenceBound.stageSlot s L Θ a) f) k ⊔ _
      rw [hSlot4]
      exact StageSequenceBound.combined_span_mul_le hL w _          _ _ _ hkBound (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * filtration) hC (by omega) le_rfl
      (hCutMem _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_)) (eval_space_monotone hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, StageSequenceBound.stageSequence, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast StageSequenceBound.le_of_power_le_hundred le_rfl (by norm_num) hk

end ArithmeticCore.FixedDegree2
