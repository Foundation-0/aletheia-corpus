/- Reading edition
Proves pairing and transitivity of determination, equal entropy for mutually determined
variables, range cardinality bounds, and an entropy bound for a residue-reduced digit
variable.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

theorem determinedBy_pair {α β γ : Type} {A : SampleDomain → α} {B : SampleDomain → β} {Z : SampleDomain → γ} (ha : determinedBy A Z)
    (hb : determinedBy B Z) : determinedBy (pair2 A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem determinedBy_trans3 {α β γ : Type} {A : SampleDomain → α} {B : SampleDomain → β} {Z : SampleDomain → γ} (h₁ : determinedBy A B)
    (h₂ : determinedBy B Z) : determinedBy A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem entropy_eq_of_mutually_determined2 {α β : Type} {A : SampleDomain → α} {B : SampleDomain → β} (hA : Loc A) (hB : Loc B) (h₁ : determinedBy A B)
    (h₂ : determinedBy B A) : H A = H B :=
  le_antisymm (entropy_le_of_measurable hB h₁) (entropy_le_of_measurable hA h₂)

theorem ncard_range_le_of_determinedBy {α β : Type} {A : SampleDomain → α} {Z : SampleDomain → β} (h : determinedBy A Z)
    [Finite (Set.range Z)] : (Set.range A).ncard ≤ (Set.range Z).ncard := by
  have e : Set.range A = Set.range (fun c : Set.range Z => A c.2.choose) := by
    ext a
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨Z ω, ω, rfl⟩, h _ _ (⟨Z ω, ω, rfl⟩ : Set.range Z).2.choose_spec⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le _

theorem reduced_digit_entropy_le {K : Type} [Field K] (W : EquivariantModel K) {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (π : O) {q auxModulus Ω : ℕ} [NeZero q] [NeZero auxModulus]
    {X'' : SampleDomain → ResidueVector D q} {Y₀ : SampleDomain → ResidueVector D auxModulus} (hU : Uniform2 (pair2 X'' Y₀)) (C : SampleDomain → ℕ) (Y' : SampleDomain → ResidueVector D auxModulus)
    (hC : determinedBy C (pair2 X'' Y₀))
    (hY' : determinedBy Y' (pair2 (fun ω => X'' ω - coordReduce b q (π * lift2 b (Y₀ ω))) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : ResidueVector D q × ℕ → ((O ⧸ 𝔫) × (D → ℕ)) × ResidueVector D auxModulus) (g : ((O ⧸ 𝔫) × (D → ℕ)) × ResidueVector D auxModulus → ResidueVector D q × ℕ)
    (hf : prob (fun ω => f (X'' ω, C ω) ≠
      ((Ideal.Quotient.mk 𝔫 (lift2 b (X'' ω - coordReduce b q (π * lift2 b (Y₀ ω)))),
        coordinateQuotient2 Ω (X'' ω - coordReduce b q (π * lift2 b (Y₀ ω)))), Y' ω)) ≤ τ₀)
    (hg : prob (fun ω => g ((Ideal.Quotient.mk 𝔫 (lift2 b (X'' ω - coordReduce b q (π * lift2 b (Y₀ ω)))),
        coordinateQuotient2 Ω (X'' ω - coordReduce b q (π * lift2 b (Y₀ ω)))), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (partitionValue W (pair2 X'' C))
      (partitionValue W (pair2 (fun ω => (Ideal.Quotient.mk 𝔫 (lift2 b (X'' ω - coordReduce b q (π * lift2 b (Y₀ ω)))),
        coordinateQuotient2 Ω (X'' ω - coordReduce b q (π * lift2 b (Y₀ ω))))) Y')) ≤
      2 * entropyScale τ₀ (Fintype.card D * Real.log q + Fintype.card D * Real.log auxModulus) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : SampleDomain → ResidueVector D q, X = fun ω => X'' ω - coordReduce b q (π * lift2 b (Y₀ ω)) := ⟨_, rfl⟩
  have hRecoverX : ∀ ω, X'' ω - coordReduce b q (π * lift2 b (Y₀ ω)) = X ω := fun ω => by rw [hX]
  simp only [hRecoverX] at hf hg ⊢
  rw [← hX] at hY'
  set V : SampleDomain → ResidueVector D q × ResidueVector D auxModulus := pair2 X'' Y₀ with hV
  have hL : Loc V := hU.1
  have hXDeterminedByV : determinedBy X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set residueAndCounts : SampleDomain → (O ⧸ 𝔫) × (D → ℕ) := fun ω => (Ideal.Quotient.mk 𝔫 (lift2 b (X ω)), coordinateQuotient2 Ω (X ω)) with hExtra
  set Z₁ : SampleDomain → ResidueVector D q × ℕ := pair2 X'' C with hZOneCondition
  set Z₂ : SampleDomain → ((O ⧸ 𝔫) × (D → ℕ)) × ResidueVector D auxModulus := pair2 residueAndCounts Y' with hZNondeg3
  have hZOneDeterminedByV : determinedBy Z₁ V :=
    determinedBy_pair (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have hResidueQuotDeterminedByV : determinedBy residueAndCounts V := fun ω ω' e => by
    have h := hXDeterminedByV ω ω' e
    simp only [hExtra, h]
  have hYPrimeDeterminedByV : determinedBy Y' V :=
    determinedBy_trans3 hY' (determinedBy_pair hXDeterminedByV fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have hZTwoDeterminedByV : determinedBy Z₂ V := determinedBy_pair hResidueQuotDeterminedByV hYPrimeDeterminedByV
  have hL₁ : Loc Z₁ := hL.of_determined hZOneDeterminedByV
  have hL₂ : Loc Z₂ := hL.of_determined hZTwoDeterminedByV
  have hPairLoc : Loc (pair2 Z₁ Z₂) := hL₁.pair2 hL₂
  set N : ℕ := q ^ Fintype.card D * auxModulus ^ Fintype.card D with hNSpec
  have hcard : ∀ {α : Type} (A : SampleDomain → α), determinedBy A V → (Set.range A).ncard ≤ N := by
    intro α A hA
    refine (ncard_range_le_of_determinedBy hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
      Nat.card_eq_fintype_card]
  have hN : (Set.range (pair2 Z₁ Z₂)).ncard ≤ N := hcard _ (determinedBy_pair hZOneDeterminedByV hZTwoDeterminedByV)
  set gOfZTwo : SampleDomain → ResidueVector D q × ℕ := fun ω => g (Z₂ ω) with hCenterAux4
  set fOfZOne : SampleDomain → ((O ⧸ 𝔫) × (D → ℕ)) × ResidueVector D auxModulus := fun ω => f (Z₁ ω) with hPower
  have hGDeterminedByZTwo : determinedBy gOfZTwo Z₂ := fun ω ω' e => by
    show g (Z₂ ω) = g (Z₂ ω')
    rw [e]
  have hFDeterminedByZOne : determinedBy fOfZOne Z₁ := fun ω ω' e => by
    show f (Z₁ ω) = f (Z₁ ω')
    rw [e]
  have hpg : prob (fun ω => pair2 Z₁ Z₂ ω ≠ pair2 gOfZTwo Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (prob_congr fun ω => ?_) hg
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (gOfZTwo ω, Z₂ ω) by rw [show gOfZTwo ω = Z₁ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').1.symm
  have hpf : prob (fun ω => pair2 Z₁ Z₂ ω ≠ pair2 Z₁ fOfZOne ω) ≤ τ₀ := by
    refine le_of_eq_of_le (prob_congr fun ω => ?_) hf
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (Z₁ ω, fOfZOne ω) by rw [show fOfZOne ω = Z₂ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').2.symm
  have hDecodedZTwoLocal : Loc (pair2 gOfZTwo Z₂) := (hL₂.of_determined hGDeterminedByZTwo).pair2 hL₂
  have hZOneEncodedLocal : Loc (pair2 Z₁ fOfZOne) := hL₁.pair2 (hL₁.of_determined hFDeterminedByZOne)
  have hA := entropy_pair_sub_le_fano hPairLoc hDecodedZTwoLocal hN
  have hB := entropy_pair_sub_le_fano hPairLoc hZOneEncodedLocal hN
  have hDecodedPairDetermined : determinedBy (pair2 gOfZTwo Z₂) (pair2 Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (hGDeterminedByZTwo ω ω' e2) e2
  have hEncodedPairDetermined : determinedBy (pair2 Z₁ fOfZOne) (pair2 Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (hFDeterminedByZOne ω ω' e1)
  have hJointDecodedEntropyEq : H (pair2 (pair2 Z₁ Z₂) (pair2 gOfZTwo Z₂)) = H (pair2 Z₁ Z₂) :=
    entropy_eq_of_mutually_determined2 (hPairLoc.pair2 hDecodedZTwoLocal) hPairLoc (fun ω ω' e => Prod.ext e (hDecodedPairDetermined ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have hPairEntropyEqZTwo : H (pair2 gOfZTwo Z₂) = H Z₂ :=
    entropy_eq_of_mutually_determined2 hDecodedZTwoLocal hL₂ (fun ω ω' e => Prod.ext (hGDeterminedByZTwo ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have hJointEncodedEntropyEq : H (pair2 (pair2 Z₁ Z₂) (pair2 Z₁ fOfZOne)) = H (pair2 Z₁ Z₂) :=
    entropy_eq_of_mutually_determined2 (hPairLoc.pair2 hZOneEncodedLocal) hPairLoc (fun ω ω' e => Prod.ext e (hEncodedPairDetermined ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have hPairEntropyEqZOne : H (pair2 Z₁ fOfZOne) = H Z₁ :=
    entropy_eq_of_mutually_determined2 hZOneEncodedLocal hL₁ (fun ω ω' e => Prod.ext e (hFDeterminedByZOne ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [hJointDecodedEntropyEq, hPairEntropyEqZTwo] at hA
  rw [hJointEncodedEntropyEq, hPairEntropyEqZOne] at hB
  set T : ℝ := Fintype.card D * Real.log q + Fintype.card D * Real.log auxModulus with hT
  have hLogNEqT : Real.log ((N : ℕ) : ℝ) = T := by
    rw [hT, hNSpec, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
        (pow_ne_zero _ (by exact_mod_cast NeZero.ne auxModulus)), Real.log_pow, Real.log_pow]
  have mono : ∀ hProfileE : ℝ, hProfileE = prob (fun ω => pair2 Z₁ Z₂ ω ≠ pair2 gOfZTwo Z₂ ω) ∨
      hProfileE = prob (fun ω => pair2 Z₁ Z₂ ω ≠ pair2 Z₁ fOfZOne ω) → hProfileE ≤ τ₀ →
      Real.binEntropy hProfileE + hProfileE * Real.log ((N : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro hProfileE hpe hle
    have hErrorProbNonneg : 0 ≤ hProfileE := by
      rcases hpe with rfl | rfl <;> exact prob_nonneg _
    have hTauZeroNonneg : 0 ≤ τ₀ := hErrorProbNonneg.trans hle
    have hBinEntropyLe : Real.binEntropy hProfileE ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hErrorProbNonneg, by linarith⟩ ⟨hTauZeroNonneg, by linarith⟩ hle
    have hTNonneg : 0 ≤ T := by rw [← hLogNEqT]; exact Real.log_natCast_nonneg _
    rw [hLogNEqT]
    nlinarith
  have hA' : H (pair2 Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (pair2 Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (partitionValue W Z₁) (partitionValue W Z₂) ≤ √(H (pair2 Z₁ Z₂) - H Z₂) + √(H (pair2 Z₁ Z₂) - H Z₁) := dist_partition_element_le hL₁ hL₂
    _ ≤ entropyScale τ₀ T + entropyScale τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * entropyScale τ₀ T := by ring

end ZeroEstimates.Field
