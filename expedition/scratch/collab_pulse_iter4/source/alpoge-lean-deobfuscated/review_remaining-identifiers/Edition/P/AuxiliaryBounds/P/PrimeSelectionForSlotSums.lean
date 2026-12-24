/- Reading edition
Provides a numeric power inequality and zero lemmas for cones and box sums. It then shows
a suitable prime and nondegenerate residues exist so that a slot-extension norm is
approximated by a box sum of cones.
-/

module
public import P.AuxiliaryBounds.S.SelectorSlotCombinedGoodPoints
public import P.AuxiliaryBounds.G.GaloisTwistedApproximantCombinations
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.B.BoxSumReindexingLemmas
public import P.AuxiliaryBounds.R.RenamingEquivariance
public import P.ZeroEstimates.M.MixedRadixArithmeticHelpers
public import P.AuxiliaryBounds.F.FiniteBasicFlowsAndHeight
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.SlotExtension.SlotApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

namespace PrimeSelection2

theorem log_error_bound_le_pow_twenty {d supportedSet G e : ℝ} (hd : 1 ≤ d) (hDLeG : d ≤ G) (hc1 : 1 ≤ supportedSet) (hCLeG : supportedSet ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + supportedSet * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := by
  have hGNonneg : 0 < G := by linarith
  have hDPos : 0 < d := by linarith
  have hS0 : 0 < d * (G + 2) := by positivity
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hx0 : 0 < 2 * (d * (G + 2)) / e := by positivity
  have hx1 : 1 ≤ 2 * (d * (G + 2)) / e := by
    rw [le_div_iff₀ he]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (d * (G + 2)) / e) := Real.log_nonneg hx1
  have hLogLe : Real.log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := by
    have h1 := Real.log_le_sub_one_of_pos hx0
    have h2 : 2 * (d * (G + 2)) / e ≤ 4 * G ^ 2 / e := by
      apply div_le_div_of_nonneg_right _ he.le; linarith
    linarith
  have hGSqLe : G * G ≤ G ^ 6 := by
    calc G * G = G ^ 2 := by ring
      _ ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hGSixLe : G ^ 6 ≤ G ^ 6 / e := le_div_self (by positivity) he he1
  have hI0 : 0 ≤ d * G + supportedSet * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) := by
    have : 0 ≤ supportedSet * d * (d * (G + 2)) := by positivity
    have := mul_nonneg this hLogNonneg
    nlinarith
  have hI : d * G + supportedSet * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤ 9 * G ^ 6 / e := by
    have h1 : supportedSet * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤
        G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) := by
      apply mul_le_mul _ hLogLe hLogNonneg (by positivity)
      apply mul_le_mul _ hS hS0.le (by positivity)
      exact mul_le_mul hCLeG hDLeG hDPos.le (by linarith)
    have h2 : G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 8 * (G ^ 6 / e) := by ring
    have h3 : d * G ≤ G * G := mul_le_mul_of_nonneg_right hDLeG hGNonneg.le
    have h4 : 9 * G ^ 6 / e = 9 * (G ^ 6 / e) := by ring
    rw [h4]; linarith
  have hA : d * (8 * (d * (G + 2)) * d ^ 3 *
      (d * G + supportedSet * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) ≤
      G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) := by
    apply mul_le_mul hDLeG _ (by positivity) hGNonneg.le
    apply mul_le_mul _ hI hI0 (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ hDPos.le hDLeG 3) (by positivity) (by positivity)
    linarith
  have hB : G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 = 144 * G ^ 12 / e ^ 4 := by
    field_simp; ring
  have hGEightGe : (144 : ℝ) ≤ G ^ 8 := by
    calc (144 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hC : 144 * G ^ 12 ≤ G ^ 20 := by
    calc 144 * G ^ 12 ≤ G ^ 8 * G ^ 12 := mul_le_mul_of_nonneg_right hGEightGe (by positivity)
      _ = G ^ 20 := by ring
  have hEPowTwentyLeFourth : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hA (by positivity)
    _ = 144 * G ^ 12 / e ^ 4 := hB
    _ ≤ G ^ 20 / e ^ 4 := div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ G ^ 20 / e ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) hEPowTwentyLeFourth
    _ = (G / e) ^ 20 := (div_pow G e 20).symm

theorem admissible_zero4 (n : ℕ) : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem cone_zero_profile (w0 : ZeroEstimates.Setup2) (P : Nat.Primes) (n : ℕ) {E : SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : Uniform2 E) : w0.cone2 P n 0 E = 0 := by
  unfold ZeroEstimates.Setup2.cone2
  split_ifs with h7
  · have h := ZeroEstimates.Cone.layeredDigitSum_smul (w0.sys P h7) (admissible_zero4 n) 0 hE
    rw [zero_smul] at h
    rw [h, Core.shift_increment_smul]
    exact MetricCone.zero_smul' _
  · rfl

theorem finset_box_sum_zero3 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (s : Finset σ) :
    coneSum s (fun _ => (0 : X)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero]

theorem finsetBoxSum_empty3 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (u : σ → X) :
    coneSum (∅ : Finset σ) u = 0 := by
  unfold coneSum
  simp

end PrimeSelection2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

open Classical in
theorem exists_prime_approx_slotSum {sc : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc i.1.2 (AlgNumbers i.1.1) (a i.1)) (hc : w.supportedSet ≤ sc.T) (γ : ν)
    {X : SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 X) :
    ∃ P ∈ sc.ω.S, ∃ E : (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun o τ' => E τ' o) ∧
      |norm2 (w.selectorSlotSum stepSet2 J γ X) - norm2 (coneSum (Finset.univ.filter fun τ' => (γ, τ') ∈ stepSet2)
        fun τ' => w.toBase5.cone2 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  have he0 := sc.tPowInvPos
  have hHundredLeT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hBoundNonneg : 0 ≤ 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T :=
    mul_nonneg (mul_nonneg (by positivity) he0.le) hTPos.le
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.weightSum3]; norm_num)
  by_cases hNonzero : ∃ τ₀, (γ, τ₀) ∈ stepSet2
  swap
  · push_neg at hNonzero
    obtain ⟨pairSet, -, -, hPairSpec, -⟩ := exists_disjoint_uniform_copy ((L ≃ₐ[ℚ] L) → ZMod ((P₀ : ℕ) ^ sc.n)) ∅
    refine ⟨P₀, hP₀, fun τ' o => pairSet o τ', hPairSpec, ?_⟩
    have h1 : w.selectorSlotSum stepSet2 J γ X = 0 := by
      unfold Setup2.selectorSlotSum
      rw [show (fun τ' => if h : (γ, τ') ∈ stepSet2 then (J ⟨(γ, τ'), h⟩).Y X else 0) = fun _ => 0 from
        funext fun τ' => dif_neg (hNonzero τ')]
      exact PrimeSelection2.finset_box_sum_zero3 _
    have h2 : (Finset.univ.filter fun τ' => (γ, τ') ∈ stepSet2) = ∅ := by
      ext τ'; simp [hNonzero τ']
    rw [h1, h2, PrimeSelection2.finsetBoxSum_empty3]
    simpa [norm2] using hBoundNonneg
  obtain ⟨τ₀, h₀⟩ := hNonzero
  have hω : w.Support2 sc.ω := (J ⟨(γ, τ₀), h₀⟩).supported4
  have hAutCardEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, w.card_index_eq_finrank2]; exact IsGalois.card_aut_eq_finrank ℚ L
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hETLeOne : sc.e * sc.T ≤ 1 := by
    have := sc.power_bound; rw [le_div_iff₀ hTPos] at this; linarith
  have he1 : sc.e ≤ 1 / 100 := by nlinarith
  have hOmega := sc.threshold_le_half
  have hTauSmall : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ hTPos]; nlinarith
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tLe
      _ ≤ sc.e / sc.T := pow_le_of_le_one h2 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := h1
  have hTwoLeY : (2 : ℝ) ≤ sc.Y := by
    have h := (sc.bounded2 P₀ hP₀).2
    have h2 : (2 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast P₀.2.two_le
    linarith
  have hOneLeYPow : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have hHat := (J ⟨(γ, τ₀), h₀⟩).hat
  have hLogQLe := (J ⟨(γ, τ₀), h₀⟩).q_le
  have hAlgNonneg : (0 : ℝ) ≤ (AlgNumbers γ : ℝ) := Nat.cast_nonneg _
  have hEightLe : (8 : ℝ) ≤ (AlgNumbers γ : ℝ) := by
    have : 10 ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by nlinarith
    nlinarith
  have hTwoLeLog : 2 ≤ Real.log (AlgNumbers γ : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hde : (Fintype.card w.D : ℝ) * sc.e ≤ 1 / 2 := by
    have : (Fintype.card w.D : ℝ) * 2 ≤ sc.T := by nlinarith
    nlinarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun τ' => if h : (γ, τ') ∈ stepSet2 then (J ⟨(γ, τ'), h⟩).Y X else 0
  have hRestrictEq : w.selectorSlotSum stepSet2 J γ X = coneSum Finset.univ x := rfl
  have hGNonneg : (0 : ℝ) ≤ sc.G := by linarith
  have hx0 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i).mean2 = 0 := by
    intro i _
    by_cases h : (γ, i) ∈ stepSet2
    · simp only [x, dif_pos h]; exact Setup2.RationalApproximantFamily.mean2 w (J ⟨(γ, i), h⟩).toRationalApproximantFamily hX
    · simp only [x, dif_neg h]; exact Filtration2.first_moment_eq_zero2
  have hxA : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), w.PathApproximation (x i) sc.G sc.G sc.e := by
    intro i _
    by_cases h : (γ, i) ∈ stepSet2
    · simp only [x, dif_pos h]; exact (J ⟨(γ, i), h⟩).approx X hX
    · simp only [x, dif_neg h]
      exact ⟨0, ExtHeight.mono ExtHeight.topPath hGNonneg hGNonneg, by simp; exact he0.le⟩
  have hΛ := PrimeSelection2.log_error_bound_le_pow_twenty hOneLeCardD (hdc.trans (hc.trans hOmega)) (hOneLeCardD.trans hdc) (hc.trans hOmega)
    (hHundredLeT.trans hOmega) he0 (by linarith)
  obtain ⟨-, hcomm⟩ := w.weighted_box_sum_path_approx Finset.univ (N := Fintype.card w.D)
    (by rw [Finset.card_univ, hAutCardEqCardD]) w.one_le_card_index x (fun _ => 1) sc.ω hω hx0 hxA (fun _ _ => le_rfl)
    (by linarith) hGNonneg he0 (by linarith) he0 rfl (hΛ.trans sc.card_le2)
  have hn : ∀ τ' ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ stepSet2), sc.ω.ForMostGoodPrimes sc.e fun P =>
      ∀ h : (γ, τ') ∈ stepSet2, ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        w.nearResidues P sc.n sc.τ E (fun o => lift2 (w.galoisConjugateBasis τ') (X o)) →
          dist (w.reduce2 P ((J ⟨(γ, τ'), h⟩).Y X)) (w.toBase5.cone2 P sc.n (a (γ, τ')) E) ≤ sc.e := by
    intro τ' hτ'
    have h := (Finset.mem_filter.1 hτ').2
    exact PrimeWeights2.ForMostGoodPrimes.mono _ ((J ⟨(γ, τ'), h⟩).names X hX) le_rfl fun P _ hP _ E hE => hP E hE
  have hSplit := sc.ω.forMostGoodPrimes_finset_conj _ (fun _ => sc.e) _ hn
  have hBound := PrimeWeights2.ForMostGoodPrimes.conj2 _ hSplit hcomm
  have hFilterCard : ((Finset.univ.filter fun τ' => (γ, τ') ∈ stepSet2).card : ℝ) ≤ Fintype.card w.D := by
    rw [← hAutCardEqCardD]; exact_mod_cast Finset.card_filter_le _ _
  have hSumLtOne : ∑ automorphism3 ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ stepSet2), sc.e + sc.e < 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hFilterCard he0.le
    linarith
  obtain ⟨P, hPGood, hPSpec, hPc⟩ := PrimeWeights2.ForMostGoodPrimes.exists _ hBound hSumLtOne
  simp only [one_smul] at hPc
  have hPIn2 : P ∈ w.SubFamily := hω (Finset.mem_coe.2 hPGood)
  have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hPGood).2
  have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
  have hCardYPowLe : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ (AlgNumbers γ : ℝ) / 10 := by nlinarith
  have hPQ : (P : ℕ) ^ sc.n ≤ AlgNumbers γ := by
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (AlgNumbers γ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hDenomPos : (0 : ℝ) < (AlgNumbers γ : ℝ) := by linarith
  have hRatioLeTau : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (AlgNumbers γ : ℝ) ≤ sc.τ := by
    rw [div_le_iff₀ hDenomPos]; push_cast
    have h1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      mul_le_mul_of_nonneg_left hPPowLeYPow (by linarith)
    nlinarith
  obtain ⟨witness, hApprox⟩ := w.exists_conjugates_near_residues hPIn2 sc.n (q := fun _ : Unit => AlgNumbers γ) (AlgNumbers γ) hPQ (fun _ => le_rfl)
    (fun _ => X) (RenamingEquivariance2.nondegenerate_unit_family2 hX)
  let E : (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n) := fun τ' => witness ((), τ')
  have hbij : Function.Bijective fun (g : Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) (τ' : L ≃ₐ[ℚ] L) =>
      g ((), τ') :=
    ⟨fun g₁ g₂ hg => funext fun i => congrFun hg i.2, fun g => ⟨fun i => g i.2, rfl⟩⟩
  have hJointNondegE : Uniform2 (fun o τ' => E τ' o) := by
    have h1 := hApprox.1
    exact MixedRadixSplit.nondegenerate_comp_bijective2 (by convert h1) hbij
  have hNondegE : ∀ τ', Uniform2 (E τ') := by
    intro τ'
    have h1 := hApprox.1
    exact (nondegenerate_family_iff.1 (by convert h1)).1 ((), τ')
  have hCondE : ∀ τ', w.nearResidues P sc.n sc.τ (E τ') (fun o => lift2 (w.galoisConjugateBasis τ') (X o)) := by
    intro τ'
    refine ⟨hNondegE τ', ?_⟩
    have h := hApprox.2 () τ'
    simp only [← w.galoisIntegerLift_eq_smul] at h
    exact h.trans hRatioLeTau
  have hDistLe : ∀ τ', dist (w.reduce2 P (x τ')) (w.toBase5.cone2 P sc.n (a (γ, τ')) (E τ')) ≤ sc.e := by
    intro τ'
    by_cases h : (γ, τ') ∈ stepSet2
    · simp only [x, dif_pos h]
      exact hPSpec τ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) h (E τ') (hCondE τ')
    · simp only [x, dif_neg h, w.primeReduction_zero, ha0 _ h]
      rw [PrimeSelection2.cone_zero_profile w.toBase5 P sc.n (hNondegE τ')]
      exact (le_of_eq (dist_self _)).trans he0.le
  have hsum : dist (coneSum Finset.univ fun τ' => w.reduce2 P (x τ'))
      (coneSum Finset.univ fun τ' => w.toBase5.cone2 P sc.n (a (γ, τ')) (E τ')) ≤ Fintype.card w.D * sc.e := by
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    calc _ ≤ ∑ automorphism3 : L ≃ₐ[ℚ] L, sc.e := Finset.sum_le_sum fun τ' _ => hDistLe τ'
      _ = Fintype.card w.D * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hAutCardEqCardD]
  have hst : ∀ α, IsDecreasingProfile sc.n (a (γ, α)) := by
    intro α
    by_cases h : (γ, α) ∈ stepSet2
    · exact (J ⟨(γ, α), h⟩).toBoundedStep
    · rw [ha0 _ h]; exact PrimeSelection2.admissible_zero4 sc.n
  have hAZeroOutside : ∀ α, (∀ i ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ stepSet2), id i ≠ α) → a (γ, α) = 0 := by
    intro α hα
    by_contra hne'
    refine hα α (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) rfl
    by_contra hl
    exact hne' (ha0 _ hl)
  have hcone : (coneSum (Finset.univ.filter fun τ' => (γ, τ') ∈ stepSet2)
      fun τ' => w.toBase5.cone2 P sc.n (a (γ, τ')) (E τ')) =
      coneSum Finset.univ fun τ' => w.toBase5.cone2 P sc.n (a (γ, τ')) (E τ') :=
    w.toBase5.boxSum_cone_reindex_eq_univ P sc.n (fun τ' => a (γ, τ')) hst E hJointNondegE _ id (fun i _ j _ h => h) hAZeroOutside
  refine ⟨P, hPGood, E, hJointNondegE, ?_⟩
  rw [hcone, hRestrictEq, ← (w.reduceAt_firstMoment_and_norm hPIn2 (coneSum Finset.univ x)).2]
  refine (Branch2.abs_norm_from_zero_sub_le_dist _ _).trans ?_
  refine (dist_triangle _ (coneSum Finset.univ fun τ' => w.reduce2 P (x τ')) _).trans ?_
  have hfin : 20 * (Fintype.card w.D : ℝ) * sc.e + sc.e + Fintype.card w.D * sc.e ≤
      100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
    rw [hAutCardEqCardD]
    have h1 : 0 ≤ (Fintype.card w.D : ℝ) * sc.e := by positivity
    nlinarith
  exact (add_le_add hPc hsum).trans hfin

theorem exists_prime_approx_slotSum_finset [DecidableEq (L ≃ₐ[ℚ] L)] {sc : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc i.1.2 (AlgNumbers i.1.1) (a i.1)) (hc : w.supportedSet ≤ sc.T) (γ : ν)
    {X : SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 X) :
    ∃ P ∈ sc.ω.S, ∃ s : Finset (L ≃ₐ[ℚ] L), (∀ τ', τ' ∈ s ↔ (γ, τ') ∈ stepSet2) ∧
      ∃ E : (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun o τ' => E τ' o) ∧
      |norm2 (w.selectorSlotSum stepSet2 J γ X) - norm2 (coneSum s fun τ' => w.toBase5.cone2 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  obtain ⟨P, hP, E, hE, hb⟩ := exists_prime_approx_slotSum w stepSet2 ha0 J hc γ hX
  refine ⟨P, hP, _, ?_, E, by convert hE, hb⟩
  intro τ'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end ZeroEstimates.Field.Quantitative2.SlotExtension.SlotApprox
