/- Reading edition
Proves transitivity, range cardinality monotonicity, and entropy invariance for functional
determination, then bounds the distance between partition elements linked by nearly
inverse modular quotient-remainder reencodings.
-/

module

public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

theorem determined_by_pair {α β γ : Type} {A : SampleDomain → α} {B : SampleDomain → β} {Z : SampleDomain → γ} (ha : determinedBy A Z)
    (hb : determinedBy B Z) : determinedBy (pair2 A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem determinedBy_trans {α β γ : Type} {A : SampleDomain → α} {B : SampleDomain → β} {Z : SampleDomain → γ} (h₁ : determinedBy A B)
    (h₂ : determinedBy B Z) : determinedBy A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem entropy_eq_of_mutually_determined {α β : Type} {A : SampleDomain → α} {B : SampleDomain → β} (hA : Loc A) (hB : Loc B) (h₁ : determinedBy A B)
    (h₂ : determinedBy B A) : H A = H B :=
  le_antisymm (entropy_le_of_measurable hB h₁) (entropy_le_of_measurable hA h₂)

theorem range_ncard_le_of_determinedBy {α β : Type} {A : SampleDomain → α} {Z : SampleDomain → β} (h : determinedBy A Z)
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

theorem dist_partitionElement_approx_inv_le {K : Type} [Field K] (W : EquivariantModel K) {q D Ω P : ℕ} [NeZero q] [NeZero D]
    {X'' : SampleDomain → ZMod q} {Y₀ : SampleDomain → ZMod D} (hU : Uniform2 (pair2 X'' Y₀)) (C : SampleDomain → ℕ) (Y' : SampleDomain → ZMod D)
    (hC : determinedBy C (pair2 X'' Y₀))
    (hY' : determinedBy Y' (pair2 (fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ)
    (hf : prob (fun ω => f (X'' ω, C ω) ≠
      ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω)) ≤ τ₀)
    (hg : prob (fun ω => g ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (partitionValue W (pair2 X'' C))
      (partitionValue W (pair2 (fun ω => ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω)) Y')) ≤
      2 * entropyScale τ₀ (Real.log q + Real.log D) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : SampleDomain → ZMod q, X = fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have hRecoverX : ∀ ω, X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) = X ω := fun ω => by rw [hX]
  simp only [hRecoverX] at hf hg ⊢
  rw [← hX] at hY'
  set V : SampleDomain → ZMod q × ZMod D := pair2 X'' Y₀ with hV
  have hL : Loc V := hU.1
  have hXDeterminedByV : determinedBy X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set residueQuotient : SampleDomain → ZMod P × ℕ := fun ω => (((X ω).val : ZMod P), (X ω).val / Ω) with hExtra
  set Z₁ : SampleDomain → ZMod q × ℕ := pair2 X'' C with hZOneCondition
  set Z₂ : SampleDomain → (ZMod P × ℕ) × ZMod D := pair2 residueQuotient Y' with hZNondeg3
  have hZOneDeterminedByV : determinedBy Z₁ V := determined_by_pair (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have hResidueQuotDeterminedByV : determinedBy residueQuotient V := fun ω ω' e => by
    have h := hXDeterminedByV ω ω' e
    simp only [hExtra, h]
  have hYPrimeDeterminedByV : determinedBy Y' V :=
    determinedBy_trans hY' (determined_by_pair hXDeterminedByV fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have hZTwoDeterminedByV : determinedBy Z₂ V := determined_by_pair hResidueQuotDeterminedByV hYPrimeDeterminedByV
  have hL₁ : Loc Z₁ := hL.of_determined hZOneDeterminedByV
  have hL₂ : Loc Z₂ := hL.of_determined hZTwoDeterminedByV
  have hZPairLocal : Loc (pair2 Z₁ Z₂) := hL₁.pair2 hL₂
  have hcard : ∀ {α : Type} (A : SampleDomain → α), determinedBy A V → (Set.range A).ncard ≤ q * D := by
    intro α A hA
    refine (range_ncard_le_of_determinedBy hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hN : (Set.range (pair2 Z₁ Z₂)).ncard ≤ q * D := hcard _ (determined_by_pair hZOneDeterminedByV hZTwoDeterminedByV)
  set decodedPair : SampleDomain → ZMod q × ℕ := fun ω => g ((residueQuotient ω).1, (residueQuotient ω).2, Y' ω) with hCenterAux4
  set encodedPair : SampleDomain → (ZMod P × ℕ) × ZMod D := fun ω => (((f (X'' ω, C ω)).1, (f (X'' ω, C ω)).2.1),
    (f (X'' ω, C ω)).2.2) with hPower
  have hDecodedDeterminedByZTwo : determinedBy decodedPair Z₂ := fun ω ω' e => by
    simp only [hZNondeg3, Prod.ext_iff] at e; simp only [hCenterAux4, hExtra] at e ⊢
    rw [e.1.1, e.1.2, e.2]
  have hEncodedDeterminedByZOne : determinedBy encodedPair Z₁ := fun ω ω' e => by
    simp only [hZOneCondition, Prod.ext_iff] at e; simp only [hPower]; rw [e.1, e.2]
  have hpg : prob (fun ω => pair2 Z₁ Z₂ ω ≠ pair2 decodedPair Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (prob_congr fun ω => ?_) hg
    simp only [hZOneCondition, hZNondeg3, hCenterAux4, hExtra, ne_eq, Prod.ext_iff, and_true]
    exact ⟨fun h h' => h ⟨h'.1.symm, h'.2.symm⟩, fun h h' => h ⟨h'.1.symm, h'.2.symm⟩⟩
  have hpf : prob (fun ω => pair2 Z₁ Z₂ ω ≠ pair2 Z₁ encodedPair ω) ≤ τ₀ := by
    refine le_of_eq_of_le (prob_congr fun ω => ?_) hf
    simp only [hZOneCondition, hZNondeg3, hPower, hExtra, ne_eq, Prod.ext_iff, true_and]
    constructor
    · intro h h'; exact h ⟨⟨h'.1.symm, h'.2.1.symm⟩, h'.2.2.symm⟩
    · intro h h'; exact h ⟨h'.1.1.symm, h'.1.2.symm, h'.2.symm⟩
  have hDecodedZTwoLocal : Loc (pair2 decodedPair Z₂) := (hL₂.of_determined hDecodedDeterminedByZTwo).pair2 hL₂
  have hZOneEncodedLocal : Loc (pair2 Z₁ encodedPair) := hL₁.pair2 (hL₁.of_determined hEncodedDeterminedByZOne)
  have hA := entropy_pair_sub_le_fano hZPairLocal hDecodedZTwoLocal hN
  have hB := entropy_pair_sub_le_fano hZPairLocal hZOneEncodedLocal hN
  have hDecodedPairDetermined : determinedBy (pair2 decodedPair Z₂) (pair2 Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (hDecodedDeterminedByZTwo ω ω' e2) e2
  have hEncodedPairDetermined : determinedBy (pair2 Z₁ encodedPair) (pair2 Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (hEncodedDeterminedByZOne ω ω' e1)
  have hJointDecodedEntropyEq : H (pair2 (pair2 Z₁ Z₂) (pair2 decodedPair Z₂)) = H (pair2 Z₁ Z₂) :=
    entropy_eq_of_mutually_determined (hZPairLocal.pair2 hDecodedZTwoLocal) hZPairLocal (fun ω ω' e => Prod.ext e (hDecodedPairDetermined ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have hDecodedZTwoEntropyEq : H (pair2 decodedPair Z₂) = H Z₂ :=
    entropy_eq_of_mutually_determined hDecodedZTwoLocal hL₂ (fun ω ω' e => Prod.ext (hDecodedDeterminedByZTwo ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have hJointEncodedEntropyEq : H (pair2 (pair2 Z₁ Z₂) (pair2 Z₁ encodedPair)) = H (pair2 Z₁ Z₂) :=
    entropy_eq_of_mutually_determined (hZPairLocal.pair2 hZOneEncodedLocal) hZPairLocal (fun ω ω' e => Prod.ext e (hEncodedPairDetermined ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have hZOneEncodedEntropyEq : H (pair2 Z₁ encodedPair) = H Z₁ :=
    entropy_eq_of_mutually_determined hZOneEncodedLocal hL₁ (fun ω ω' e => Prod.ext e (hEncodedDeterminedByZOne ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [hJointDecodedEntropyEq, hDecodedZTwoEntropyEq] at hA
  rw [hJointEncodedEntropyEq, hZOneEncodedEntropyEq] at hB
  set T : ℝ := Real.log q + Real.log D with hT
  have hLogQDEqT : Real.log ((q * D : ℕ) : ℝ) = T := by
    rw [hT, Nat.cast_mul, Real.log_mul (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne D)]
  have hTNonneg : 0 ≤ T := by rw [← hLogQDEqT]; exact Real.log_natCast_nonneg _
  have mono : ∀ hProfileE : ℝ, hProfileE = prob (fun ω => pair2 Z₁ Z₂ ω ≠ pair2 decodedPair Z₂ ω) ∨
      hProfileE = prob (fun ω => pair2 Z₁ Z₂ ω ≠ pair2 Z₁ encodedPair ω) → hProfileE ≤ τ₀ →
      Real.binEntropy hProfileE + hProfileE * Real.log ((q * D : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro hProfileE hpe hle
    have hErrorProbNonneg : 0 ≤ hProfileE := by
      rcases hpe with rfl | rfl <;> exact prob_nonneg _
    have hTauZeroNonneg : 0 ≤ τ₀ := hErrorProbNonneg.trans hle
    have hBinEntropyLe : Real.binEntropy hProfileE ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hErrorProbNonneg, by linarith⟩ ⟨hTauZeroNonneg, by linarith⟩ hle
    rw [hLogQDEqT]
    nlinarith
  have hA' : H (pair2 Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (pair2 Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (partitionValue W Z₁) (partitionValue W Z₂) ≤ √(H (pair2 Z₁ Z₂) - H Z₂) + √(H (pair2 Z₁ Z₂) - H Z₁) := dist_partition_element_le hL₁ hL₂
    _ ≤ entropyScale τ₀ T + entropyScale τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * entropyScale τ₀ T := by ring

end ZeroEstimates
