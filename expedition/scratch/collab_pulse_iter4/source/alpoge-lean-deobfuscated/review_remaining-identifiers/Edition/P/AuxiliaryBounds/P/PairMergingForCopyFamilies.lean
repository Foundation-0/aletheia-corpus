/- Reading edition
Merges two distinguished coordinates of a family of random copy vectors, proving
nondegeneracy is preserved, cardinality and constant bounds, and existence of a merge
witness under profile comparison hypotheses.
-/

module
public import P.AuxiliaryBounds.T.TwoCoordinateFamilyReindexing
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing.PairMerging
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing
open AuxiliaryTheory.PrimeCoordinates.Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def mergedFamily {w : Setup2 L} {AlgNumbers : ν → ℕ} (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (x y : ν) :
    ∀ i : OtherIndices2 x y ⊕ Unit, SampleDomain → ResidueVector w.D (remainingModuli AlgNumbers x y i)
  | .inl γ => X γ.1
  | .inr _ => X y

def splitTwoCoordsEquiv (w : Setup2 L) (AlgNumbers : ν → ℕ) (x y : ν) (hxy : x ≠ y) :
    (∀ γ, ResidueVector w.D (AlgNumbers γ)) ≃ ResidueVector w.D (AlgNumbers x) × RemainingCoordinates w AlgNumbers x y × ResidueVector w.D (AlgNumbers y) where
  toFun f := (f x, fun γ => f γ.1, f y)
  invFun u γ := if h : γ = x then h ▸ u.1 else if h' : γ = y then h' ▸ u.2.2 else u.2.1 ⟨γ, h, h'⟩
  left_inv f := by
    funext γ
    by_cases h : γ = x
    · subst h; simp
    · by_cases h' : γ = y
      · subst h'; simp [h]
      · simp [h, h']
  right_inv u := by
    obtain ⟨u₁, r, secondComponent⟩ := u
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext γ; simp [γ.2.1, γ.2.2]
    · simp [hxy.symm]

def restPairEquiv (w : Setup2 L) (AlgNumbers : ν → ℕ) (x y : ν) :
    RemainingCoordinates w AlgNumbers x y × ResidueVector w.D (AlgNumbers y) ≃ ∀ i : OtherIndices2 x y ⊕ Unit, ResidueVector w.D (remainingModuli AlgNumbers x y i) where
  toFun u := fun
    | .inl γ => u.1 γ
    | .inr _ => u.2
  invFun f := (fun γ => f (.inl γ), f (.inr ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with γ | ⟨⟩ <;> rfl

variable {w : Setup2 L} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

theorem nondegenerate_split_family {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    Uniform2 fun o => (X x o, (fun γ : OtherIndices2 x y => X γ.1 o), X y o) :=
  nondegenerate_comp_equiv hX (splitTwoCoordsEquiv w AlgNumbers x y hxy)

theorem nondegenerate_mergedFamily {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    Uniform2 fun o i => mergedFamily X x y i o := by
  have h₁ : Uniform2 fun o => ((fun γ : OtherIndices2 x y => X γ.1 o), X y o) :=
    nondegenerate_snd_of_pair (E := X x) (E' := fun o => ((fun γ : OtherIndices2 x y => X γ.1 o), X y o)) (nondegenerate_split_family hX hxy)
  have h₂ := nondegenerate_comp_equiv h₁ (restPairEquiv w AlgNumbers x y)
  have e : (fun o i => mergedFamily X x y i o) = fun o => restPairEquiv w AlgNumbers x y ((fun γ : OtherIndices2 x y => X γ.1 o), X y o) := by
    funext o i
    rcases i with γ | ⟨⟩ <;> rfl
  rw [e]
  exact h₂

theorem nondegenerate_component6 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)]
    {E : ∀ i, SampleDomain → Γ i} (h : Uniform2 fun o i => E i o) (i : ι) : Uniform2 (E i) :=
  nondegenerate_fst_of_pair (E := E i) (E' := fun o (j : {j // j ≠ i}) => E j o) (nondegenerate_comp_equiv h (Equiv.piSplitAt i Γ))

theorem card_copySum_le_exp {q : ℕ} [NeZero q] {B : ℝ} (h : (Fintype.card w.D : ℝ) * Real.log q ≤ B) :
    (Fintype.card (ResidueVector w.D q) : ℝ) ≤ Real.exp B := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.mpr h

theorem mul_pow_four_add_two_le_pow_thirty {t : ℝ} (ht : 100 ≤ t) : t * (t ^ 4 + 2) ≤ t ^ 30 := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h5 : t ≤ t ^ 5 := le_self_pow₀ h1 (by norm_num)
  have hTSixthLeTThirtieth : t ^ 6 ≤ t ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith [show t ^ 6 = t * t ^ 5 by ring]

variable {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c₂ cF : ℕ} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem constants_basic_bounds (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) :
    1 ≤ g.β ∧ 100 ≤ cardBound ∧ cardBound ≤ sc.T ∧ (Fintype.card w.D : ℝ) ≤ cardBound ∧ 0 ≤ sc.Y := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans K.hGood14.1.2.2.2.1
  have hBaseBound12 := K.cardBound_ge_hundred
  have hLeT4 : cardBound ≤ sc.T := by
    rw [K.T_eq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ (underlyingPrime p : ℝ) := by exact_mod_cast (p.1.P).2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ cardBound := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ : (2 : ℝ) ^ Fintype.card w.D ≤ (underlyingPrime p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
    linarith [K.prime_pow_card_le]
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.bounded2 P hP).2
  exact ⟨hβ, hBaseBound12, hLeT4, hd, hY⟩

theorem modulus_lower_and_log_bounds (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) {c : ℕ} (hc : c ≤ cF) {N : ℕ} (hN : K.IsAdmissibleModulus2 N) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T := by
  obtain ⟨hβ, -, hLeT4, -, hY⟩ := constants_basic_bounds K
  obtain ⟨-, hn, hY', hT', -⟩ := K.scaleAgreement
  obtain ⟨-, hs, hl⟩ := hN
  rw [hn, hY', hT', Real.rpow_natCast] at hs
  have hB : 1 ≤ g.β * sc.T := by nlinarith [sc.hundred_le_T]
  refine ⟨le_trans ?_ hs, hl.trans hLeT4⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hc) (pow_nonneg hY _)

theorem exists_merge_witness (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.IsAdmissibleProfileFamily AlgNumbers a) (hν : (Fintype.card ν : ℝ) ≤ cardBound ^ 4 + 2)
    {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (AlgNumbers y : ℝ) * sc.T ^ c ≤ AlgNumbers x) (τ : L ≃ₐ[ℚ] L) {betaScale2 : ℝ} (hScaleLower14 : g.β ≤ betaScale2) (hActUpper : betaScale2 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (hEval13 : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ betaScale2 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ betaScale2 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y),
      MatchesReindexedFamily x y hxy X a τ betaScale2 frame4 := by
  obtain ⟨hβ, hBaseBound12, hLeT4, hd, hY⟩ := constants_basic_bounds K
  have hT := sc.hundred_le_T
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hCardNuBound : (Fintype.card ν : ℝ) ≤ cardBound ^ 4 + 2 := hν
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (OtherIndices2 x y ⊕ Unit)) ≤ sc.T := by
    rw [Fintype.card_congr (optionOtherIndicesEquiv x y hxy), K.T_eq]
    calc (Fintype.card w.D : ℝ) * Fintype.card ν ≤ cardBound * (cardBound ^ 4 + 2) :=
          mul_le_mul hd hCardNuBound (Nat.cast_nonneg _) (by linarith)
      _ ≤ cardBound ^ 30 := mul_pow_four_add_two_le_pow_thirty hBaseBound12
  have hCombinedCardBound : (Fintype.card (OtherIndices2 x y) : ℝ) ≤ cardBound ^ 4 + 2 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hCardNuBound
  have hIndexCardLeExpT : (Fintype.card (RemainingCoordinates w AlgNumbers x y) : ℝ) ≤ Real.exp sc.T := by
    rw [Fintype.card_pi]
    push_cast
    calc (∏ γ : OtherIndices2 x y, (Fintype.card (ResidueVector w.D (AlgNumbers γ.1)) : ℝ)) ≤ ∏ term2 : OtherIndices2 x y, Real.exp cardBound :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => card_copySum_le_exp (hK.2 γ.1).2.2)
      _ = Real.exp (Fintype.card (OtherIndices2 x y) * cardBound) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp sc.T := by
          refine Real.exp_le_exp.mpr ?_
          rw [K.T_eq]
          calc (Fintype.card (OtherIndices2 x y) : ℝ) * cardBound ≤ (cardBound ^ 4 + 2) * cardBound :=
                mul_le_mul_of_nonneg_right hCombinedCardBound (by linarith)
            _ = cardBound * (cardBound ^ 4 + 2) := by ring
            _ ≤ cardBound ^ 30 := mul_pow_four_add_two_le_pow_thirty hBaseBound12
  have hCopySumCardLeExpT : (Fintype.card (ResidueVector w.D (AlgNumbers y)) : ℝ) ≤ Real.exp sc.T :=
    (card_copySum_le_exp (hK.2 y).2.2).trans (Real.exp_le_exp.mpr hLeT4)
  have hIndexedBounds : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ remainingModuli AlgNumbers x y i ∧
      (Fintype.card w.D : ℝ) * Real.log (remainingModuli AlgNumbers x y i) ≤ sc.T := by
    rintro (γ | ⟨⟩)
    · exact modulus_lower_and_log_bounds K hc (hK.2 γ.1)
    · exact modulus_lower_and_log_bounds K hc (hK.2 y)
  have hU := nondegenerate_mergedFamily hX hxy
  have hExistsEForEachP : ∀ P ∈ sc.ω.S, ∃ E : (OtherIndices2 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1 (mergedFamily X x y γ)) := by
    intro P hP
    have hPs : P ∈ w.SubFamily := K.hGood14.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set B : ℝ := g.β * sc.T with hSumEq17
    have hB : 100 ≤ B := by nlinarith
    set M : ℕ := ⌊B ^ 2⌋₊ with hMDef
    have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
    have hMCastPos : (0 : ℝ) < M := by nlinarith
    have hMPos2 : 0 < M := by exact_mod_cast hMCastPos
    have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hPPowPos : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨E, hE⟩ := w.exists_conjugates_near_residues hPs sc.n (q := remainingModuli AlgNumbers x y) ((P : ℕ) ^ sc.n * M)
      (Nat.le_mul_of_pos_right _ hMPos2)
      (fun i => by
        have h₁ := (hIndexedBounds i).1
        have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _)
            (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) hMCastPos.le (pow_nonneg hY _)
        exact_mod_cast h₂.trans h₁)
      (mergedFamily X x y) hU
    refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
    have hτ : g.β⁻¹ ≤ sc.τ := K.hGood14.1.1.2
    push_cast
    rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ hPPowPos.ne',
      div_le_div_iff₀ hMCastPos (by norm_num)]
    have hBetaPos : 0 < g.β := by linarith
    have hFourCardDLeInvBetaMul : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
      have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
        rw [hSumEq17]; field_simp
      rw [this]
      nlinarith
    calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := hFourCardDLeInvBetaMul
      _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr hBetaPos])
  let frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y) :=
    { j := ()
      τ := τ
      card := hcard
      a := fun i => a (optionOtherIndicesEquiv x y hxy i.1, i.2)
      toBoundedStep := fun _ => (hK.1 _).1
      nonneg9 := fun _ => (hK.1 _).2.1
      le_one := fun _ => (hK.1 _).2.2
      betaScale2 := betaScale2
      base_le := hScaleLower14
      betaUpper := hActUpper
      int := hint
      scaledGapBounds := hEval13
      eq := heq
      X := X x
      T₀ := fun o γ => X γ.1 o
      T₁ := X y
      firstBound := hIndexCardLeExpT
      auxBound8 := hCopySumCardLeExpT
      exists_uniform_multiplier_of_lifts := nondegenerate_split_family hX hxy
      U := mergedFamily X x y
      cont2 := fun i => nondegenerate_component6 hU i
      baseCondition2 := fun γ _ _ h => congrFun h γ
      mono36 := fun _ _ _ h => h
      pow_bounds2 := hIndexedBounds
      exists_encoding := hExistsEForEachP
      scale_bounds2 := ⟨hQ, (modulus_lower_and_log_bounds K hc (hK.2 x)).2⟩ }
  refine ⟨frame4, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing.PairMerging
