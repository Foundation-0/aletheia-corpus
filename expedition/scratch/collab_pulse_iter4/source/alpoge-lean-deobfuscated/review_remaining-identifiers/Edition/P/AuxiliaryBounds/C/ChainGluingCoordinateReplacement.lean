/- Reading edition
Defines intermediate families by replacing an initial segment with lifted coordinates and
bounds the accumulated distance in the chain gluing construction by nβ divided by T.
-/

module
public import P.AuxiliaryBounds.C.ChainGluingIntoGoodPoints

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : ExtendedGridPoint} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section GridSection
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

def replacePrefix (v : ℕ → SampleDomain → 𝓞 L) (h j : ℕ) : SampleDomain → 𝓞 L := if j < h then fun o => lift2 b (G.X j o) else v j

def replaceFamily (v : ℕ → SampleDomain → 𝓞 L) (r : ℕ) (x : SampleDomain → 𝓞 L) : Option (Fin r ⊕ Fin (G.n - r)) → SampleDomain → 𝓞 L :=
  fun α => α.elim x fun β => G.replacePrefix v r (G.insertIndex r (some β))

theorem replacePrefix_insertIndex (v : ℕ → SampleDomain → 𝓞 L) {r : ℕ} (hr : r < G.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ G.n) : G.replaceFamily v r (G.replacePrefix v h r) (G.digitIndex r hr j) = G.replacePrefix v h j := by
  unfold digitIndex
  split_ifs with a1 a2 a3
  · simp only [replaceFamily, Option.elim, insertIndex, replacePrefix, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show G.replacePrefix v r (r + 1 + (j - r - 1)) = G.replacePrefix v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold replacePrefix
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

end GridSection

theorem dist_nu_sum_le (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {sc : InfiniteDepthScaling} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet)
    (C : ImportedChain g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : Place2 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (v : ℕ → SampleDomain → 𝓞 L) (moduli6 : ℕ → ℕ) [∀ j, NeZero (moduli6 j)]
    (shiftedFamily4 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.stepModulus k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (hStep50 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (moduli6 k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < G.n, Uniform2 fun o => coordReduce (w.galoisConjugateBasis 1) (moduli6 j) (v j o))
    (hiv : ∀ j < G.n, w.galoisIntegerLift 1 (fun o => coordReduce (w.galoisConjugateBasis 1) (moduli6 j) (v j o)) = v j)
    (hStepDist2 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.IsGoodCombinedPoint sc (G.reindexedStepFamily C k) (G.replaceFamily v k (w.galoisIntegerLift 1 (G.X k))) x →
      w.IsGoodCombinedPoint sc (G.reindexedStepFamily C k) (G.replaceFamily v k (v k)) x' →
      dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • x')) ((w.stageFactor p₀).nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 =>
        (hStep50 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (moduli6 indexAut2.1) (v indexAut2.1 o)))
      ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by
    haveI := (w.galoisConjugateBasis 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hcard := hF.card_le
  have hNRealNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T := by
    have := Real.add_one_le_exp sc.T
    nlinarith
  have hOneLeT : 1 ≤ sc.T := by nlinarith
  have hc : w.supportedSet ≤ sc.T := by
    by_cases h1 : w.supportedSet ≤ 1
    · linarith
    · exact (le_self_pow₀ (le_of_lt (not_le.1 h1)) (by norm_num : (10 : ℕ) ≠ 0)).trans hF.compat13.2.2.2
  have hω : w.Support2 sc.ω := hF.compat13.2.2.1.2.1
  rcases Nat.eq_zero_or_pos G.n with hNZero | hnpos
  · simp [exists_renaming_shift_digit, hNZero, coneSum]
  let q : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim (fun p => G.stepModulus p.1) (fun p => moduli6 p.1)
  haveI : ∀ i, NeZero (q i) := fun i => by
    cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let cd : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim Prod.fst Prod.fst
  let lb : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → L ≃ₐ[ℚ] L := Sum.elim Prod.snd Prod.snd
  let stepFamily : ∀ i, w.RationalApproximantFamily sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).toBoundedStep G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl p => shiftedFamily4 (G.n - p.1) p.1 p.2
    | .inr p => hStep50 (G.n - p.1) p.1 p.2
  let copyMaps : ∀ i, SampleDomain → ResidueVector w.D (q i) := fun i =>
    match i with
    | .inl p => G.X p.1
    | .inr p => fun o => coordReduce (w.galoisConjugateBasis 1) (moduli6 p.1) (v p.1 o)
  let sh : ℕ → Finset ((ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L))) := fun h =>
    (Finset.range h ×ˢ Finset.univ).disjSum (Finset.Ico h G.n ×ˢ Finset.univ)
  let Q : ℕ → w.W.M.F := fun h => coneSum (sh h) fun i => (stepFamily i).Y (copyMaps i)
  have hStepInterval : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.IsGoodCombinedPoint sc (G.reindexedStepFamily C r) (G.replaceFamily v r (G.replacePrefix v h r)) (Q h) := by
    intro r hr h h1 h2
    refine combined_point_is_good w G C hr hF.levelLe (sh h) cd lb ?_ ?_ ?_ q stepFamily hc hω copyMaps ?_ _ ?_ hF.hEZeroPos hF.share
      hF.hScaledErrorLe2 hF.hOneLeGZero hF.hLogRatioLeT2 hN hF.hGrowthLeG
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, cd, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (⟨i, σ⟩ | ⟨i, σ⟩) hi (⟨j, τ⟩ | ⟨j, τ⟩) hj hij hl <;>
        simp [sh, cd, lb, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij hl ⊢ <;>
        first | exact ⟨hij, hl⟩ | omega
    · intro j hj τ'
      by_cases hJLt5 : j < h
      · exact ⟨.inl (j, τ'), by simp [sh, Finset.inl_mem_disjSum, hJLt5], rfl, rfl⟩
      · exact ⟨.inr (j, τ'), by simp [sh, Finset.inr_mem_disjSum]; omega, rfl, rfl⟩
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact G.coordinate_nondegenerate (by omega)
      · exact hu j (by omega)
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show cd (Sum.inl (j, τ)) = j from rfl, G.replacePrefix_insertIndex v hr h1 h2 (by omega)]
        simp only [replacePrefix, if_pos (show j < h by omega)]
        rfl
      · rw [show cd (Sum.inr (j, τ)) = j from rfl, G.replacePrefix_insertIndex v hr h1 h2 (by omega)]
        simp only [replacePrefix, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have hLastStep : w.IsGoodCombinedPoint sc (G.reindexedStepFamily C (G.n - 1)) (G.replaceFamily v (G.n - 1) (G.replacePrefix v G.n (G.n - 1)))
      (G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4) := by
    have hr : G.n - 1 < G.n := by omega
    exact combined_point_is_good w G C hr hF.levelLe (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => G.stepModulus p.1) (fun p => shiftedFamily4 (G.n - p.1) p.1 p.2) hc hω (fun p => G.X p.1)
      (fun p hp => G.coordinate_nondegenerate (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.replaceFamily v (G.n - 1) (G.replacePrefix v G.n (G.n - 1)))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.replacePrefix_insertIndex v hr (by omega) (by omega) hj.le]
        simp only [replacePrefix, if_pos hj])
      hF.hEZeroPos hF.share hF.hScaledErrorLe2 hF.hOneLeGZero hF.hLogRatioLeT2 hN hF.hGrowthLeG
  let B : w.W.M.F := coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 =>
    (hStep50 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (moduli6 indexAut2.1) (v indexAut2.1 o)
  have hInitialStep : w.IsGoodCombinedPoint sc (G.reindexedStepFamily C 0) (G.replaceFamily v 0 (G.replacePrefix v 0 0)) B := by
    have hr : 0 < G.n := hnpos
    exact combined_point_is_good w G C hr hF.levelLe (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => moduli6 p.1) (fun p => hStep50 (G.n - p.1) p.1 p.2) hc hω
      (fun p o => coordReduce (w.galoisConjugateBasis 1) (moduli6 p.1) (v p.1 o))
      (fun p hp => hu p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.replaceFamily v 0 (G.replacePrefix v 0 0))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.replacePrefix_insertIndex v hr le_rfl (by omega) hj.le]
        simp only [replacePrefix, if_neg (Nat.not_lt_zero _)]
        exact (hiv p.1 hj).symm)
      hF.hEZeroPos hF.share hF.hScaledErrorLe2 hF.hOneLeGZero hF.hLogRatioLeT2 hN hF.hGrowthLeG
  let P : ℕ → w.W.M.F := fun h =>
    if h = 0 then B else if h = G.n then G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4 else Q h
  let f := fun h => (w.stageFactor p₀).nu2 (g.β.toNNReal • P h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.IsGoodCombinedPoint sc (G.reindexedStepFamily C k) (G.replaceFamily v k (w.galoisIntegerLift 1 (G.X k))) (P (k + 1)) := by
      have e1 : w.galoisIntegerLift 1 (G.X k) = G.replacePrefix v (k + 1) k := by
        unfold replacePrefix
        rw [if_pos (Nat.lt_succ_self k)]
      rw [e1]
      by_cases hUpper13 : k + 1 = G.n
      · have hP : P (k + 1) = G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4 := by
          simp only [P]
          rw [if_neg (Nat.succ_ne_zero k), if_pos hUpper13]
        rw [hP]
        have hk' : k = G.n - 1 := by omega
        subst hk'
        rw [hUpper13]
        exact hLastStep
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, hUpper13]
        rw [hP]
        exact hStepInterval k hk (k + 1) (by omega) le_rfl
    have hx' : w.IsGoodCombinedPoint sc (G.reindexedStepFamily C k) (G.replaceFamily v k (v k)) (P k) := by
      have e1 : v k = G.replacePrefix v k k := by simp [replacePrefix]
      rw [e1]
      by_cases hKZero3 : k = 0
      · subst hKZero3
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact hInitialStep
      · have hP : P k = Q k := by simp [P, hKZero3, show k ≠ G.n by omega]
        rw [hP]
        exact hStepInterval k hk k le_rfl (by omega)
    exact hStepDist2 k hk (P (k + 1)) (P k) hx hx'
  have hDistLeRangeSum := dist_le_range_sum_dist f G.n
  have hsum : ∑ i ∈ Finset.range G.n, dist (f i) (f (i + 1)) ≤ G.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range G.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = G.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.stageFactor p₀).nu2 (g.β.toNNReal • B) := by simp [f, P]
  have hn : f G.n = (w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4) := by
    simp [f, P, show G.n ≠ 0 by omega]
  show dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact hDistLeRangeSum.trans hsum

end ZeroEstimates.Field.ChainGluingData
