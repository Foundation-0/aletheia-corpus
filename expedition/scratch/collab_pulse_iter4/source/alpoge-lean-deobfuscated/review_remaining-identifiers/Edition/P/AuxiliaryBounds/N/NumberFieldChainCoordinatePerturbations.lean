/- Reading edition
Reindexes imported chain profiles by level and field automorphism and derives a β/T
distance bound for large and small coordinate replacements.
-/

module
public import P.AuxiliaryBounds.F.FieldCopySumsOverGaloisTwists
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.C.ChainSplittingCoordinateBounds
public import P.AuxiliaryBounds.C.ChainGluingModulusAndHouseBounds
public import P.AuxiliaryBounds.S.SplittingIndexEmbeddingReductions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

def insertIndex (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def reindexedStepFamily {g : ExtendedGridPoint} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : ImportedChain g n G.n τ₀ τ₁ ϑ) (k : ℕ) :
    Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => (C.S (G.n - G.insertIndex k i.1) i.2).toBoundedStep

def digitFamilyWithTop (k : ℕ) (v : SampleDomain → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → SampleDomain → 𝓞 L :=
  fun α => α.elim v fun β => G.digitPrefix k (G.insertIndex k (some β))

def smallFamilyWithTop (c₀ : ℤ) (k : ℕ) (v : SampleDomain → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → SampleDomain → 𝓞 L :=
  fun α => α.elim v fun β => G.smallWithTop c₀ k (G.insertIndex k (some β))

theorem exists_const_forall_dist_nu_le (hR : ZeroEstimates.Field.Quantitative2.PerturbationDistanceBound L) : ∃ c : ℕ, ∀ (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (p₀ : Place2 L)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet)
    (C : ImportedChain g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ → ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.IsGoodCombinedPoint sc (G.reindexedStepFamily C k) (G.digitFamilyWithTop k (w.galoisIntegerLift 1 (G.X k))) x →
      w.IsGoodCombinedPoint sc (G.reindexedStepFamily C k) (G.digitFamilyWithTop k (G.largeRecursionAtLevel k)) x' →
      dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • x')) ((w.stageFactor p₀).nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.IsGoodCombinedPoint sc (G.reindexedStepFamily C k) (G.smallFamilyWithTop c' k (w.galoisIntegerLift 1 (G.X k))) x →
      w.IsGoodCombinedPoint sc (G.reindexedStepFamily C k) (G.smallFamilyWithTop c' k (G.small (G.scaledTop c') k)) x' →
      dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • x')) ((w.stageFactor p₀).nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk => ?_⟩
  obtain ⟨zeroIdx, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have hSubNone : G.n - G.insertIndex k none = G.n - 1 - k + 1 := by simp only [insertIndex]; omega
  have hSubSome : G.n - G.insertIndex k (some (.inr zeroIdx)) = G.n - 1 - k := by simp only [insertIndex, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.hPEqQ]
  have hPLeT : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.hLogQBound5
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.insertIndex k none) (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.insertIndex k (some (.inr zeroIdx))) (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [hSubNone, hSubSome, C.hStepUpdate _ hr i, if_pos ⟨h1, h2⟩]
  have hOutside : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.insertIndex k none) (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.insertIndex k (some (.inr zeroIdx))) (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k))).f i := by
    intro i h
    rw [hSubNone, hSubSome, C.hStepUpdate _ hr i, if_neg (by omega), add_zero]
  have hExpLe : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.parameter_bounds _ hr
  have hOtherZero : ∀ τ', τ' ≠ activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.insertIndex k none) τ').f i = (C.S (G.n - G.insertIndex k (some (.inr zeroIdx))) τ').f i := by
    intro τ' hτ' i
    rw [hSubNone, hSubSome, C.hOtherFixed _ hr τ' hτ']
  have hSmulZero : p₀.1.ι (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hDistBound2 : ∀ Y : SampleDomain → 𝓞 L, prob (fun o => w.galoisIntegerLift 1 (G.X k) o ≠ w.galoisIntegerLift 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [Locality.prob_eq_zero fun o h => h (by simp)]
    linarith [sc.eps_pos]
  have hLoc : Loc (w.galoisIntegerLift 1 (G.X k)) :=
    (EmbeddingCoords.nondegenerate_triple_low_high G hk).1.comp (fun t => lift2 (w.galoisConjugateBasis 1) t.1)
  have hLocSpec := EmbeddingCoords.nondegenerate_triple_low_high G hk
  have hSmulSZero : p₀.1.ι (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (algClosureZMod p₀.1.P) (p₀.1.P : ℕ), hF.hPEqQ]
    exact dvd_pow_self _ (by have := G.hECondition3; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have hEval : ∀ v : SampleDomain → 𝓞 L, G.digitFamilyWithTop k v = fun α => α.elim v fun γ => w.galoisIntegerLift 1 (EmbeddingCoords.encodedDigit G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (EmbeddingCoords.integerLift_encodedDigit_eq G hk (.inl a)).symm
      · exact (EmbeddingCoords.integerLift_encodedDigit_eq G hk (.inr j)).symm
    have hLoc2 : Loc (G.largeRecursionAtLevel k) := by
      rw [← G.integerLift_reduce_level hk.le]
      exact (G.reduce_level_nondegenerate hk.le).1.comp (lift2 (w.galoisConjugateBasis 1))
    have hDistBound : prob (fun o => G.largeRecursionAtLevel k o ≠ w.galoisIntegerLift 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.galoisIntegerLift 1 (EmbeddingCoords.encodedDigit G k (.inr zeroIdx)) o) ≤ sc.τ / 4 := by
      have e : w.galoisIntegerLift 1 (EmbeddingCoords.encodedDigit G k (.inr zeroIdx)) = G.largeRecursionAtLevel (k + 1) := by
        show (fun ω => lift2 (w.galoisConjugateBasis 1) (EmbeddingCoords.encodedDigit G k (.inr zeroIdx) ω)) = _
        rw [EmbeddingCoords.integerLift_encodedDigit_eq G hk]
        simp only [EmbeddingCoords.stepIndex, Sum.elim_inr, hj0, add_zero, ChainGluingData.digitPrefix]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.digit_recurrence_prob_le hk).trans (EmbeddingCoords.card_div_u_le_tau_quarter hF)
    rw [hEval] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.compat13 p₀ hPLeT (Fin k) (Fin (G.n - k)) zeroIdx hcard (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.insertIndex k i.1) i.2) (fun _ _ => C.hPointwiseEq3 _ _ _) (fun _ _ => C.bounded9 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 hOutside hExpLe hOtherZero
      (G.stepModulus k) (EmbeddingCoords.PrefixSpace G k) (EmbeddingCoords.TailSpace G k) (G.X k) (EmbeddingCoords.low G k) (EmbeddingCoords.high G k)
      (EmbeddingCoords.large_family_card_le_exp_T hF k) (EmbeddingCoords.small_family_card_le_exp_T hF k) hLocSpec
      (EmbeddingCoords.familyModulus G k) (EmbeddingCoords.encodedDigit G k) (EmbeddingCoords.nondegenerate_splitValues G hk) (EmbeddingCoords.splitValues_inl_determinedBy_low G hk)
      (EmbeddingCoords.splitValues_inr_determinedBy_high G hk) (fun γ => ⟨EmbeddingCoords.large_coordinate_modulus_lower hF hk γ, EmbeddingCoords.card_mul_log_large_modulus_le_T hF hk γ⟩)
      (fun P hP => EmbeddingCoords.exists_split_reductions hF hk hP) (EmbeddingCoords.first_large_modulus_mul_pow_le_bound hF hk zeroIdx hj0) (EmbeddingCoords.card_mul_log_iteratedBound_le_T hF k)
      0 ((G.s : ℕ) : 𝓞 L) hSmulZero hSmulSZero (EmbeddingCoords.log_one_add_house_zero_le_T hF) (EmbeddingCoords.log_one_add_house_s_le_T hF hk)
      (w.galoisIntegerLift 1 (G.X k)) (G.largeRecursionAtLevel k) hLoc hLoc2 (hDistBound2 _) hDistBound x x' hx hx'
  · have vS : ∀ v : SampleDomain → 𝓞 L, G.smallFamilyWithTop c' k v =
        fun α => α.elim v fun γ => w.galoisIntegerLift 1 (EmbeddingCoords.encodedSmall G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (EmbeddingCoords.integerLift_encodedSmall_eq G hc' hk (.inl a)).symm
      · exact (EmbeddingCoords.integerLift_encodedSmall_eq G hc' hk (.inr j)).symm
    have hSmallLoc : Loc (G.small (G.scaledTop c') k) := by
      rw [← G.integerLift_coordReduce_small hc' hk]
      exact (G.nondegenerate_coordReduce_small hc' hk).1.comp (lift2 (w.galoisConjugateBasis 1))
    have hSmulZero2 : p₀.1.ι (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.hIotaVanish k hk
      · rw [smul_mul', map_mul, hF.hIotaVanish k hk, zero_mul]
    have hSmallDist : prob (fun o => G.small (G.scaledTop c') k o ≠ w.galoisIntegerLift 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.galoisIntegerLift 1 (EmbeddingCoords.encodedSmall G c' k (.inr zeroIdx)) o) ≤
        sc.τ / 4 := by
      have e : w.galoisIntegerLift 1 (EmbeddingCoords.encodedSmall G c' k (.inr zeroIdx)) = G.smallWithTop c' k (k + 1) := by
        show (fun ω => lift2 (w.galoisConjugateBasis 1) (EmbeddingCoords.encodedSmall G c' k (.inr zeroIdx) ω)) = _
        rw [EmbeddingCoords.integerLift_encodedSmall_eq G hc' hk]
        simp only [EmbeddingCoords.stepIndex, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (FiniteProbability.prob_mono fun o h => ?_) ((G.small_recurrence_prob_le hc' hk).trans (EmbeddingCoords.one_div_u_le_tau_quarter hF))
      by_cases h1 : k + 1 < G.n
      · simp only [ChainGluingData.smallWithTop, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [ChainGluingData.smallWithTop,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.scaledTop c') (k + 1) o = (c' : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (G.R o) := by
          simp only [ChainGluingData.small, show G.n - (k + 1) = 0 by omega, ChainGluingData.descendFromTop, ChainGluingData.scaledTop]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [vS] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.compat13 p₀ hPLeT (Fin k) (Fin (G.n - k)) zeroIdx hcard (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.insertIndex k i.1) i.2) (fun _ _ => C.hPointwiseEq3 _ _ _) (fun _ _ => C.bounded9 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 hOutside hExpLe hOtherZero
      (G.stepModulus k) (EmbeddingCoords.PrefixSpace G k) (EmbeddingCoords.TailSpace G k) (G.X k) (EmbeddingCoords.low G k) (EmbeddingCoords.high G k)
      (EmbeddingCoords.large_family_card_le_exp_T hF k) (EmbeddingCoords.small_family_card_le_exp_T hF k) hLocSpec
      (EmbeddingCoords.familyModulusWithTop G k) (EmbeddingCoords.encodedSmall G c' k) (EmbeddingCoords.nondegenerate_cutValues G hc' hk) (EmbeddingCoords.cutValues_inl_determinedBy_low G c' hk)
      (EmbeddingCoords.cutValues_inr_determinedBy_high G c' hk)
      (fun γ => ⟨EmbeddingCoords.small_coordinate_modulus_lower hF hk γ, EmbeddingCoords.card_mul_log_small_modulus_le_T hF hk γ⟩)
      (fun P hP => EmbeddingCoords.exists_cut_reductions hF hc' hk hP) (EmbeddingCoords.first_small_modulus_mul_pow_le_bound hF hk zeroIdx hj0) (EmbeddingCoords.card_mul_log_iteratedBound_le_T hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) hSmulZero hSmulZero2 (EmbeddingCoords.log_one_add_house_zero_le_T hF)
      (EmbeddingCoords.log_one_add_house_adjusted_pi_le_T hF hk hc')
      (w.galoisIntegerLift 1 (G.X k)) (G.small (G.scaledTop c') k) hLoc hSmallLoc (hDistBound2 _) hSmallDist x x' hx hx'

end ZeroEstimates.Field.ChainGluingData
