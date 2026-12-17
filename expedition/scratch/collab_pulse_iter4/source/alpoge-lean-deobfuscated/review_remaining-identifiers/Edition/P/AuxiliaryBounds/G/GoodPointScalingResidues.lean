/- Reading edition
Shows that scaling a good combined point keeps zero first moment, path approximation and
residue proximity for most primes, and that profile perturbation data yields residue-near
conjugate assignments at every chosen prime.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.S.ScalingDecreasingProfilesAndGoodPoints
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.I.IndependentResidueExtension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Setup2

theorem scaled_good_point_properties (w : Setup2 L) (sc : InfiniteDepthScaling) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsDecreasingProfile sc.n (a i)) {V : ν → SampleDomain → 𝓞 L} {x : w.W.M.F}
    (hx : w.IsGoodCombinedPoint sc a V x) {betaScale2 : ℝ} (hMatchLe : 0 ≤ betaScale2) :
    (betaScale2.toNNReal • x).mean2 = 0 ∧ w.PathApproximation (betaScale2.toNNReal • x) (betaScale2 * sc.G) (betaScale2 * sc.G) (betaScale2 * sc.e) ∧
      sc.ω.ForMostGoodPrimes (1 / 10) fun P =>
        ∀ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.conjugatesNearResidues P sc.n sc.τ E V →
          dist (w.reduce2 P (betaScale2.toNNReal • x))
            (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n ((betaScale2.toNNReal • a) i) (E i)) ≤ betaScale2 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hXMem, ⟨y, hy, hdy⟩, hXCondition⟩ := hx
  have hc : ((betaScale2.toNNReal : ℝ)) = betaScale2 := Real.coe_toNNReal _ hMatchLe
  refine ⟨?_, ⟨betaScale2.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [Filtration2.degree_smul, hXMem, mul_zero]
  · have h := hy.smul betaScale2.toNNReal
    rwa [hc] at h
  · rw [MetricCone.dist_smul_smul, hc]
    exact mul_le_mul_of_nonneg_left hdy hMatchLe
  · unfold PrimeWeights2.ForMostGoodPrimes at hXCondition ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) hXCondition
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP.1
    have hU : Uniform2 fun o i => E i o := by convert hE.1
    have hm := ZeroEstimates.Setup2.cone_sum_smul w.toBase5 P h7 ha betaScale2.toNNReal hU
    have key : dist (w.reduce2 P (betaScale2.toNNReal • x)) (ZeroEstimates.Setup2.coneSum2 w.toBase5 P sc.n (betaScale2.toNNReal • a) E) ≤ betaScale2 * sc.e := by
      rw [hm, Setup2.prime_reduction_smul]
      refine (MetricCone.dist_smul_smul _ _ _).le.trans ?_
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hQ E hE) hMatchLe
    exact key

theorem exists_residue_conjugates_of_profile {w : Setup2 L} {c : ℕ} (hc : 2 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hGood16 : w.HasBalancedWitness c sc g)
    (hω : w.Support2 sc.ω) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
    {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E frame4.V := by
  classical
  rcases frame4 with ⟨j, τS, hcard, a, hst, hon, hle, betaScale2, hBetaPos, hBetaBound, hint, hGapLe, hGapAux, X, T₀, T₁, hc₀, hc₁,
    hNondegData, U, hU7, hU₀, hU₁, hQb, exists_encoding, hN⟩
  have hNCondition := hN.1
  intro P hP
  have hPMem : P ∈ w.SubFamily := hω hP
  obtain ⟨E, hENondeg, hEEstimate⟩ := exists_encoding P hP
  have hXTPairNondeg : Uniform2 (pair2 X (pair2 T₀ T₁)) := hNondegData
  have hTPairLoc : Loc (pair2 T₀ T₁) := (Uniform2.snd hXTPairNondeg).1
  have hX : Uniform2 X := Uniform2.of_pair_left hXTPairNondeg
  have hXZ : Indep X (pair2 T₀ T₁) := Uniform2.linear_independent_of_cover hXTPairNondeg
  have hV : ∀ i : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L),
      determinedBy (fun o => w.primePowerReduction P sc.n (i.2 • w.galoisIntegerLift 1 (U i.1) o)) (pair2 T₀ T₁) := by
    rintro ⟨γ, τ'⟩ o o' h
    obtain ⟨h0, h1⟩ : T₀ o = T₀ o' ∧ T₁ o = T₁ o' := Prod.ext_iff.mp h
    rcases γ with a | b
    · show w.primePowerReduction P sc.n (τ' • lift2 (w.galoisConjugateBasis 1) (U (.inl a) o)) = w.primePowerReduction P sc.n (τ' • lift2 (w.galoisConjugateBasis 1) (U (.inl a) o'))
      rw [hU₀ a o o' h0]
    · show w.primePowerReduction P sc.n (τ' • lift2 (w.galoisConjugateBasis 1) (U (.inr b) o)) = w.primePowerReduction P sc.n (τ' • lift2 (w.galoisConjugateBasis 1) (U (.inr b) o'))
      rw [hU₁ b o o' h1]
  have hScaleConditions := hGood16.1
  obtain ⟨⟨-, hInvBetaLeTau⟩, -, -, hTPowLeBeta, -⟩ := hScaleConditions
  have hT := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
  have hOneLeBeta : (1 : ℝ) ≤ g.β := by linarith
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hBetaTLePow : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hOneLeBetaT (by omega)
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPLeY _
  have hOneLePPow : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (P.2.one_lt).le
    exact one_le_pow₀ this
  obtain ⟨hQ, hQBound⟩ := hQb (.inr j)
  have hQNonneg : (0 : ℝ) ≤ (AlgNumbers (.inr j) : ℝ) := by positivity
  have hQLeN : (AlgNumbers (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hQNonneg hOneLeTPow) hNCondition
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ AlgNumbers (.inr j) := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ AlgNumbers (.inr j) := hQ
  have hBetaTPowNonneg : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ hOneLeBetaT
        _ ≤ AlgNumbers (.inr j) := hPQ
        _ ≤ N := hQLeN
    exact_mod_cast this
  obtain ⟨E', hShiftNondeg, hShiftCondition, hShiftConclusion⟩ := exists_nondegenerate_residue_extension hTPairLoc hm (w.galoisConjugateBasis 1)
    (fun τ' : L ≃ₐ[ℚ] L => (w.reduction_exists P hPMem sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
    (w.conjugate_reduction_bijective hPMem sc.n) hX hXZ hV (by convert hENondeg)
  have hQe : Real.exp 1 ≤ (AlgNumbers (.inr j) : ℝ) := by
    have hExpOneLeThree : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp 1 ≤ 3 := hExpOneLeThree
      _ ≤ sc.T := by linarith
      _ ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hOneLeBeta
      _ ≤ (g.β * sc.T) ^ c := hBetaTLePow
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := le_mul_of_one_le_left hBetaTPowNonneg hOneLePPow
      _ ≤ AlgNumbers (.inr j) := hPQ
  have hOneLeLogQ : (1 : ℝ) ≤ Real.log (AlgNumbers (.inr j)) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    exact hQe
  have hCardDNonneg : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ sc.T := by
    calc (Fintype.card w.D : ℝ) = (Fintype.card w.D : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (AlgNumbers (.inr j)) := mul_le_mul_of_nonneg_left hOneLeLogQ hCardDNonneg
      _ ≤ sc.T := hQBound
  have hNPos : (0 : ℝ) < N := by
    have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact this
  have hBetaPos4 : (0 : ℝ) < g.β := g.beta_pos
  have hPPowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have h4 : 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n) ≤ N := by
    have hk : 4 * g.β * sc.T ≤ (g.β * sc.T) ^ c * sc.T ^ c := by
      calc 4 * g.β * sc.T = (g.β * sc.T) * 4 := by ring
        _ ≤ (g.β * sc.T) ^ c * sc.T ^ c := mul_le_mul hBetaTLePow (by linarith) (by norm_num) hBetaTPowNonneg
    calc 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)
        ≤ 4 * g.β * (sc.T * ((P : ℕ) : ℝ) ^ sc.n) := by gcongr
      _ = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β * sc.T) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * ((g.β * sc.T) ^ c * sc.T ^ c) := by gcongr
      _ = (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) * sc.T ^ c := by ring
      _ ≤ (AlgNumbers (.inr j) : ℝ) * sc.T ^ c := by gcongr
      _ ≤ N := hNCondition
  have hCardDPPowDivNLeTauQuarter : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / N ≤ sc.τ / 4 := by
    push_cast
    rw [div_le_iff₀ hNPos]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) =
        (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n
        = g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by positivity) (mul_nonneg hCardDNonneg hPPowNonneg))
          (by linarith [sc.eps_pos])
  let idx : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) :=
    fun i => i.1.elim (Sum.inr i.2) fun γ => Sum.inl (γ, i.2)
  have hidx : Function.Bijective idx := by
    refine ⟨?_, ?_⟩
    · let inv : ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) :=
        fun k => k.elim (fun i => (some i.1, i.2)) fun τ => (none, τ)
      have hinv : Function.LeftInverse inv idx := by
        rintro ⟨_ | γ, τ⟩ <;> rfl
      exact hinv.injective
    · rintro (⟨γ, τ⟩ | τ)
      · exact ⟨(some γ, τ), rfl⟩
      · exact ⟨(none, τ), rfl⟩
  have hrd : ∀ z : 𝓞 L, w.primePowerReduction P sc.n z = w.reduction_exists P hPMem sc.n z := by
    intro z
    unfold Setup2.primePowerReduction
    rw [dif_pos hPMem]
    rfl
  refine ⟨fun i => E' (idx i), ?_, ?_⟩
  · have := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hShiftNondeg
      (Equiv.arrowCongr (Equiv.ofBijective idx hidx).symm (Equiv.refl _))
    convert this using 1
    all_goals first
      | (funext o; funext i; rfl)
      | rfl
      | exact Subsingleton.elim _ _
      | (funext o; rfl)
  · rintro (_ | γ) τ'
    · refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o ho => ⟨τ', ?_⟩) (hShiftConclusion.trans hCardDPPowDivNLeTauQuarter)
      intro hc'
      apply ho
      show E' (Sum.inr τ') o = w.primePowerReduction P sc.n (τ' • lift2 (w.galoisConjugateBasis 1) (X o))
      rw [hc', hrd]
      rfl
    · exact (hShiftCondition (γ, τ')).trans (hEEstimate γ τ')

end Setup2

end ZeroEstimates.Field.Quantitative2
