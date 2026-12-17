/- Reading edition
Shows box sums depend only on values on the index set, defines hybrid integer coordinate
sequences, and combines layer estimates to bound the distance between two assembled
projective vectors.
-/

module
public import P.ZeroEstimates.T.TowerDigitApproximationAssembly

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem finsetBoxSum_congr {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (s : Finset σ) {u u' : σ → X}
    (h : ∀ i ∈ s, u i = u' i) : coneSum s u = coneSum s u' := by
  unfold coneSum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

namespace LevelData
variable (L : LevelData)

def replacePrefixByLifts (v : ℕ → SampleDomain → ℤ) (h j : ℕ) : SampleDomain → ℤ := if j < h then lift2 (L.X j) else v j

def splitLiftFamily (v : ℕ → SampleDomain → ℤ) (r : ℕ) (x : SampleDomain → ℤ) : Option (Fin r ⊕ Fin (L.n - r)) → SampleDomain → ℤ :=
  fun α => α.elim x fun β => L.replacePrefixByLifts v r (L.levelIndex4 r (some β))

theorem split_lift_family_digit_index (v : ℕ → SampleDomain → ℤ) {r : ℕ} (hr : r < L.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ L.n) : L.splitLiftFamily v r (L.replacePrefixByLifts v h r) (L.digitIndex r hr j) = L.replacePrefixByLifts v h j := by
  unfold digitIndex
  split_ifs with a1 a2 a3
  · simp only [splitLiftFamily, Option.elim, levelIndex4, replacePrefixByLifts, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show L.replacePrefixByLifts v r (r + 1 + (j - r - 1)) = L.replacePrefixByLifts v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold replacePrefixByLifts
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

theorem approximant_sum_replacement_bound (w : Setup2) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} (t : TowerConstants2 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AdmissibleScale c sc g t G₀ e₀ ε₀) (v : ℕ → SampleDomain → ℤ) (modulus12 : ℕ → ℕ) [∀ j, NeZero (modulus12 j)]
    (shiftedFamily4 : ∀ r k, w.RationalApproximantFamily sc.ω (L.stepModulus k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (stepFamily4 : ∀ r k, w.RationalApproximantFamily sc.ω (modulus12 k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < L.n, Uniform2 (project2 (modulus12 j) (v j))) (hiv : ∀ j < L.n, lift2 (project2 (modulus12 j) (v j)) = v j)
    (hStepDist : ∀ k < L.n, ∀ x x' : w.A.M.F, w.IsGoodCombinedPoint sc (L.levelProfiles t k) (L.splitLiftFamily v k (lift2 (L.X k))) x →
      w.IsGoodCombinedPoint sc (L.levelProfiles t k) (L.splitLiftFamily v k (v k)) x' →
      dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • x')) ((w.A.pl L.q₀).nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • coneSum (Finset.range L.n) fun k => (stepFamily4 (L.n - k) k).Y (project2 (modulus12 k) (v k))))
        ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) ≤ L.n * g.β / sc.T := by
  classical
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  rcases Nat.eq_zero_or_pos L.n with hnZero | hnpos
  · simp [exists_renaming_shift_digit, hnZero, coneSum]
  let q : ℕ ⊕ ℕ → ℕ := Sum.elim L.stepModulus modulus12
  haveI : ∀ i, NeZero (q i) := fun i => by cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let truncData : ∀ i, w.RationalApproximantFamily sc.ω (q i) sc.n (t.trunc (L.n - Sum.elim id id i)).toBoundedStep G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl j => shiftedFamily4 (L.n - j) j
    | .inr j => stepFamily4 (L.n - j) j
  let residueMap : ∀ i, SampleDomain → ZMod (q i) := fun i =>
    match i with
    | .inl j => L.X j
    | .inr j => project2 (modulus12 j) (v j)
  let Q : ℕ → w.A.M.F := fun h =>
    coneSum ((Finset.range h).disjSum (Finset.Ico h L.n)) fun i => (truncData i).Y (residueMap i)
  have hStepBound : ∀ r (hr : r < L.n) h, r ≤ h → h ≤ r + 1 →
      w.IsGoodCombinedPoint sc (L.levelProfiles t r) (L.splitLiftFamily v r (L.replacePrefixByLifts v h r)) (Q h) := by
    intro r hr h h1 h2
    refine L.covered_finsetBoxSum_of_cover w t hr hF.scaled_linear_term_le_fourth_pow _ (Sum.elim id id) ?_ ?_ ?_ q truncData residueMap ?_ _ ?_ hF.hEPos3 hF.share
      hF.hErrLe8 hF.hOneLeG6 hF.hLogRatioLe5 hN hF.hGLarge
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (i | i) hi (j | j) hj hij <;>
        simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij ⊢ <;> omega
    · intro j hj
      by_cases hJLt4 : j < h
      · exact ⟨.inl j, by simp [Finset.inl_mem_disjSum, hJLt4], rfl⟩
      · exact ⟨.inr j, by simp [Finset.inr_mem_disjSum]; omega, rfl⟩
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact L.nondegenerate_X3 (by omega)
      · exact hu j (by omega)
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show Sum.elim id id (Sum.inl j : ℕ ⊕ ℕ) = j from rfl, L.split_lift_family_digit_index v hr h1 h2 (by omega)]
        simp only [replacePrefixByLifts, if_pos (show j < h by omega)]
        rfl
      · rw [show Sum.elim id id (Sum.inr j : ℕ ⊕ ℕ) = j from rfl, L.split_lift_family_digit_index v hr h1 h2 (by omega)]
        simp only [replacePrefixByLifts, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have hLastStep : w.IsGoodCombinedPoint sc (L.levelProfiles t (L.n - 1)) (L.splitLiftFamily v (L.n - 1) (L.replacePrefixByLifts v L.n (L.n - 1)))
      (L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4) := by
    have hr : L.n - 1 < L.n := by omega
    exact L.covered_finsetBoxSum_of_cover w t hr hF.scaled_linear_term_le_fourth_pow (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) L.stepModulus (fun j => shiftedFamily4 (L.n - j) j) L.X
      (fun j hj => L.nondegenerate_X3 (Finset.mem_range.1 hj)) (L.splitLiftFamily v (L.n - 1) (L.replacePrefixByLifts v L.n (L.n - 1)))
      (fun j hj => by
        rw [show id j = j from rfl, L.split_lift_family_digit_index v hr (by omega) (by omega) (Finset.mem_range.1 hj).le]
        simp only [replacePrefixByLifts, if_pos (Finset.mem_range.1 hj)])
      hF.hEPos3 hF.share hF.hErrLe8 hF.hOneLeG6 hF.hLogRatioLe5 hN hF.hGLarge
  let B : w.A.M.F := coneSum (Finset.range L.n) fun k => (stepFamily4 (L.n - k) k).Y (project2 (modulus12 k) (v k))
  have hFirstStep : w.IsGoodCombinedPoint sc (L.levelProfiles t 0) (L.splitLiftFamily v 0 (L.replacePrefixByLifts v 0 0)) B := by
    have hr : 0 < L.n := hnpos
    exact L.covered_finsetBoxSum_of_cover w t hr hF.scaled_linear_term_le_fourth_pow (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) modulus12 (fun j => stepFamily4 (L.n - j) j)
      (fun j => project2 (modulus12 j) (v j)) (fun j hj => hu j (Finset.mem_range.1 hj)) (L.splitLiftFamily v 0 (L.replacePrefixByLifts v 0 0))
      (fun j hj => by
        rw [show id j = j from rfl, L.split_lift_family_digit_index v hr le_rfl (by omega) (Finset.mem_range.1 hj).le]
        simp only [replacePrefixByLifts, if_neg (Nat.not_lt_zero j)]
        exact (hiv j (Finset.mem_range.1 hj)).symm)
      hF.hEPos3 hF.share hF.hErrLe8 hF.hOneLeG6 hF.hLogRatioLe5 hN hF.hGLarge
  let P : ℕ → w.A.M.F := fun h =>
    if h = 0 then B else if h = L.n then L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4 else Q h
  let f : ℕ → (w.A.X L.q₀) := fun h => (w.A.pl L.q₀).nu2 (g.β.toNNReal • P h)
  have step : ∀ k < L.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.IsGoodCombinedPoint sc (L.levelProfiles t k) (L.splitLiftFamily v k (lift2 (L.X k))) (P (k + 1)) := by
      have e1 : lift2 (L.X k) = L.replacePrefixByLifts v (k + 1) k := by simp [replacePrefixByLifts]
      rw [e1]
      by_cases hUpper13 : k + 1 = L.n
      · have hP : P (k + 1) = L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4 := by
          simp [P, hUpper13, show L.n ≠ 0 by omega]
        rw [hP]
        have hk' : k = L.n - 1 := by omega
        subst hk'
        rw [hUpper13]
        exact hLastStep
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, hUpper13]
        rw [hP]
        exact hStepBound k hk (k + 1) (by omega) le_rfl
    have hx' : w.IsGoodCombinedPoint sc (L.levelProfiles t k) (L.splitLiftFamily v k (v k)) (P k) := by
      have e1 : v k = L.replacePrefixByLifts v k k := by simp [replacePrefixByLifts]
      rw [e1]
      by_cases hCardNe2 : k = 0
      · subst hCardNe2
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact hFirstStep
      · have hP : P k = Q k := by simp [P, hCardNe2, show k ≠ L.n by omega]
        rw [hP]
        exact hStepBound k hk k le_rfl (by omega)
    exact hStepDist k hk (P (k + 1)) (P k) hx hx'
  have hDistSum := dist_le_range_sum_dist f L.n
  have hsum : ∑ i ∈ Finset.range L.n, dist (f i) (f (i + 1)) ≤ L.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range L.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = L.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.A.pl L.q₀).nu2 (g.β.toNNReal • B) := by simp [f, P]
  have hn : f L.n = (w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4) := by
    simp [f, P, show L.n ≠ 0 by omega]
  show dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact hDistSum.trans hsum

end LevelData
end ZeroEstimates
