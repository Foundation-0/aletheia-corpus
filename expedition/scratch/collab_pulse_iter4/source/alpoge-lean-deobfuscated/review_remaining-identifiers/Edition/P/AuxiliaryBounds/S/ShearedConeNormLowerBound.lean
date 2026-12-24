/- Reading edition
Under gap, support and entropy hypotheses on weight profiles, proves an explicit lower
bound for the squared norm of a projective cone filtration built from sheared field
elements.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveLinePencilsAndCosts
public import P.AuxiliaryBounds.C.CoordinateMaskingIndependence
public import P.AuxiliaryBounds.F.FrameInsertionNormLowerBound
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.AuxiliaryBounds.R.RowShearFrameStability

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

set_option maxHeartbeats 800000 in
open Classical in
theorem cone_filtration_norm_lower_bound (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ scale12 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardTauSmall : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) (s : Option ℤ) (hs : optionToProjLine p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (hDataZ : Uniform2 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (hINotMem : i ∉ A) (hjNotMem3 : j ∉ A) (integerShift : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : prob (fun ω => pencilCombination E i j s ω ≠ integerShift (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, prob (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ scale12) :
    ∃ (E'' : I → SampleDomain → ZMod (p ^ n)) (L L' : SampleDomain → ZMod (p ^ n)) (Δ : Type) (Z' : SampleDomain → Δ),
      (Uniform2 fun ω α => E'' α ω) ∧ IsAdaptedProjectiveBasis (E'' i) (E'' j) (optionToProjLine p s) L L' ∧ Indep L Z' ∧
      (∀ α ∈ A, ∃ (Δ' : Type) (aux4 : SampleDomain → Δ'), Indep (E'' α) aux4 ∧ determinedBy (pair2 L Z') (pair2 (E'' α) aux4) ∧
        determinedBy (pair2 (E'' α) aux4) (pair2 L Z')) ∧
      norm2 (Cone.hEval6 N (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j))) ^ 2 ≤
        norm2 (Cone.hEval6 N (extendByZeroAtInfinity2 (shearedFieldElement S n b E'' i j))) ^ 2 +
          10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * entropyScale (8 * Fintype.card I * τ) (3 * T ^ 2)) ∧
      norm2 (Cone.hEval6 (insert (optionToProjLine p s) N) (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E'' i j))
              (optionToProjLine p s) (t • partitionValue W (pair2 L Z')))) ^ 2 -
              10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * entropyScale (8 * Fintype.card I * τ) (3 * T ^ 2)) ≤
        norm2 (Cone.hEval6 (insert (optionToProjLine p s) N) (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j))
          (optionToProjLine p s) (t • partitionValue W Z))) ^ 2 := by
  classical
  have hTNonneg : 0 ≤ T := by linarith
  have hMulSpecNonneg : 0 ≤ scale12 := le_trans t.2 ht
  obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ n), c = s.elim 0 fun s => (s : ZMod (p ^ n)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I, ℓ = s.elim j fun _ => i := ⟨_, rfl⟩
  obtain ⟨selIndex, hIndexEq⟩ : ∃ selIndex : I, selIndex = s.elim i fun _ => j := ⟨_, rfl⟩
  have hRelabel := ShearFrame.row_shear_option_elim hij E s
  have hfr := fun G : I → SampleDomain → ZMod (p ^ n) => ShearFrame.frame_at_prime_row_shear (p := p) hij G s
  have hcs := ShearFrame.option_elim_index_cases (i := i) (j := j) s
  have hElimEq := ShearFrame.option_elim_indices_ne hij s
  rw [← hc, ← hℓ] at hRelabel
  rw [← hc] at hfr
  rw [← hℓ, ← hIndexEq] at hcs hElimEq
  simp only [← hℓ, ← hIndexEq] at hfr
  set F : I → SampleDomain → ZMod (p ^ n) := rowShear2 E i j c with hF
  have hFNondeg : Uniform2 fun ω α => F α ω := nondegenerate_shear5 hij hE c
  have hEllNotMemA : ℓ ∉ A := by rcases hcs.1 with h | h <;> rw [h] <;> assumption
  have hIdxNotMemA : selIndex ∉ A := by rcases hcs.2 with h | h <;> rw [h] <;> assumption
  have hFEqE : ∀ α ∈ A, F α = E α := fun α hα => by
    rw [hF]; funext ω; simp [rowShear2, Function.update_of_ne (fun h : α = i => hINotMem (h ▸ hα))]
  set B : Finset I := insert ℓ A with hB
  have hEllMemB : ℓ ∈ B := Finset.mem_insert_self _ _
  have hIdxNotMemB : selIndex ∉ B := by
    rw [hB, Finset.mem_insert, not_or]; exact ⟨hElimEq, hIdxNotMemA⟩
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem hEllNotMemA
  have hCardLt : A.card < Fintype.card I := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => hINotMem (h ▸ Finset.mem_univ i)⟩)
  have hCardSuccLe : ((A.card : ℝ) + 1) ≤ Fintype.card I := by exact_mod_cast hCardLt
  set x : ℝ := ((A.card : ℝ) + 1) * τ with hx
  have hx0 : 0 ≤ x := by positivity
  set E' : SampleDomain → ({β // β ∈ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hRenamed
  set restVars : SampleDomain → ({β // β ∉ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hRs
  have hP : Uniform2 (pair2 E' restVars) :=
    Locality.nondegenerate_comp_equiv hFNondeg (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n))
  obtain ⟨hPairLoc2, hENondeg, hIndShift⟩ := nondegenerate_pair_iff.1 hP
  set κ' : Θ → ({β // β ∈ B} → ZMod (p ^ n)) := fun z β => if β.1 = ℓ then integerShift z else κ β.1 z with hκ'
  have hτ' : prob (fun ω => E' ω ≠ κ' (Z ω)) ≤ x := by
    have himp : ∀ ω, ¬(F ℓ ω ≠ integerShift (Z ω)) → ¬(∃ α ∈ A, E α ω ≠ κ α (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2
      funext β
      by_cases hβ : β.1 = ℓ
      · simp only [hRenamed, hκ', if_pos hβ, hβ, h1]
      · have hBetaMemA : β.1 ∈ A := (Finset.mem_insert.1 β.2).resolve_left hβ
        simp only [hRenamed, hκ', if_neg hβ, hFEqE _ hBetaMemA, h2 _ hBetaMemA]
    refine (FiniteProbability.event_measure_le_add_of_imp_or himp).trans ?_
    · have h2 := ShearFrame.prob_exists_finset_le_sum A fun α ω => E α ω ≠ κ α (Z ω)
      have h3 : ∑ α ∈ A, prob (fun ω => E α ω ≠ κ α (Z ω)) ≤ A.card * τ := by
        simpa using Finset.sum_le_sum hA
      rw [hRelabel]
      rw [hx]; linarith
  have hPairLoc : Loc (pair2 (fun ω α => E α ω) Z) := Loc.pair2 hE.1 hDataZ.1
  obtain ⟨R, hEachNondegenerate, hRIndep⟩ := exists_nondegenerate_indep ({β // β ∈ B} → ZMod (p ^ n)) hPairLoc
  have hIndepZR : Indep Z R := Indep.mono hRIndep.symm (Locality.snd_factors_through_pair _ _) (Locality.factors_through_self R)
  obtain ⟨U, Z'', hUSpec, hf1, hf2, hpU⟩ := exists_nondegenerate_pair_recoding hDataZ hEachNondegenerate hIndepZR κ' hPairLoc2 hτ'
  obtain ⟨hU, hNondegV, hIndU⟩ := nondegenerate_pair_iff.1 hUSpec
  have hUMismatchLe : prob (fun ω => U ω ≠ E' ω) ≤ 2 * x := by
    have himp : ∀ ω, ¬(U ω ≠ κ' (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) → ¬(U ω ≠ E' ω) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2; rw [h1, h2]
    exact (FiniteProbability.event_measure_le_add_of_imp_or himp).trans (by linarith)
  obtain ⟨condVar, hCondLoc, hCondIndep, hCondEq⟩ :=
    FiniteProbability.exists_indep_of_conditioning_change (L := U) (L' := E') (V := restVars) (E := restVars) hU.1 hENondeg.1 hENondeg hIndShift.symm
  rw [Locality.prob_eq_zero (A := fun ω => restVars ω ≠ restVars ω) fun ω h => h rfl, zero_add] at hCondEq
  set G : I → SampleDomain → ZMod (p ^ n) := fun α ω => if h : α ∈ B then U ω ⟨α, h⟩ else condVar ω ⟨α, h⟩ with hG
  have hGNondeg : Uniform2 fun ω α => G α ω :=
    Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.2 ⟨hU, hCondLoc, hCondIndep.symm⟩)
      (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n)).symm
  have hGMismatchLe : prob (fun ω => ∃ α, G α ω ≠ F α ω) ≤ 6 * x := by
    have himp : ∀ ω, ¬(U ω ≠ E' ω) → ¬(condVar ω ≠ restVars ω) → ¬(∃ α, G α ω ≠ F α ω) := by
      intro ω h1 h2 h3
      push_neg at h1 h2
      obtain ⟨α, hα⟩ := h3
      apply hα
      by_cases h : α ∈ B
      · simp only [hG, dif_pos h, h1, hRenamed]
      · simp only [hG, dif_neg h, h2, hRs]
    exact (FiniteProbability.event_measure_le_add_of_imp_or himp).trans (by linarith)
  set E'' : I → SampleDomain → ZMod (p ^ n) := rowShear2 G i j (-c) with hNondegEDoublePrime
  have hEDoublePrimeNondeg : Uniform2 fun ω α => E'' α ω := nondegenerate_shear5 hij hGNondeg (-c)
  have hEqOfAgree : ∀ ω, (∀ α, G α ω = F α ω) → ∀ α, E'' α ω = E α ω := by
    intro ω h α
    rw [hNondegEDoublePrime, ShearFrame.row_shear_congr h i j (-c) α, hF, ShearFrame.row_shear_neg_cancel E hij c α ω]
  have hUpdateMismatch : ∀ (s' : ZMod (p ^ n)) α, prob (fun ω => rowShear2 E i j s' α ω ≠ rowShear2 E'' i j s' α ω) ≤
      8 * Fintype.card I * τ := by
    intro s' α
    refine (FiniteProbability.prob_mono fun ω h => ?_).trans (hGMismatchLe.trans ?_)
    · by_contra hc'
      push_neg at hc'
      exact h (ShearFrame.row_shear_congr (fun β => (hEqOfAgree ω hc' β).symm) i j s' α)
    · rw [hx]; nlinarith
  have hUpdateMismatchSymm : ∀ (s' : ZMod (p ^ n)) α, prob (fun ω => rowShear2 E'' i j s' α ω ≠ rowShear2 E i j s' α ω) ≤
      8 * Fintype.card I * τ := fun s' α => by simpa [ne_comm] using hUpdateMismatch s' α
  have hGEqU : ∀ β (h : β ∈ B), G β = fun ω => U ω ⟨β, h⟩ := fun β h => by
    funext ω; simp only [hG, dif_pos h]
  have hEEqU : ∀ α (hα : α ∈ A), E'' α = fun ω => U ω ⟨α, Finset.mem_insert_of_mem hα⟩ := fun α hα => by
    rw [← hGEqU α, hNondegEDoublePrime]; funext ω
    simp [rowShear2, Function.update_of_ne (fun h : α = i => hINotMem (h ▸ hα))]
  set Z' := CoordinateMasking.maskedCoordinate U Z'' ⟨ℓ, hEllMemB⟩ with hZ'
  have hCoordEll := CoordinateMasking.determinedBy_masked_pair_iff U Z'' (⟨ℓ, hEllMemB⟩ : {β // β ∈ B})
  refine ⟨E'', G ℓ, G selIndex, _, Z', hEDoublePrimeNondeg, hfr G, ?_, fun α hα => ?_, ?_, ?_⟩
  · rw [hGEqU ℓ hEllMemB]; exact CoordinateMasking.indep_coord_maskedCoordinate hUSpec _
  · have hCoordAlpha := CoordinateMasking.determinedBy_masked_pair_iff U Z'' (⟨α, Finset.mem_insert_of_mem hα⟩ : {β // β ∈ B})
    refine ⟨_, CoordinateMasking.maskedCoordinate U Z'' ⟨α, Finset.mem_insert_of_mem hα⟩, ?_, ?_, ?_⟩
    · rw [hEEqU α hα]; exact CoordinateMasking.indep_coord_maskedCoordinate hUSpec _
    · rw [hGEqU ℓ hEllMemB, hEEqU α hα]; exact CoordinateMasking.determined_by_trans hCoordEll.1 hCoordAlpha.2
    · rw [hGEqU ℓ hEllMemB, hEEqU α hα]; exact CoordinateMasking.determined_by_trans hCoordAlpha.1 hCoordEll.2
  ·
    have h1 := ShearFrame.fibre_norm_sq_perturbation_bound S b hij hT hn hcard hb hLowerBound17 hMulSpecNonneg hτ hCardTauSmall E E'' hE hEDoublePrimeNondeg hUpdateMismatch N OnePoint.infty 0
      (by rw [show norm2 (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : I → SampleDomain → ZMod (p ^ n),
        Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E₀ i j)) OnePoint.infty 0 = extendByZeroAtInfinity2 (shearedFieldElement S n b E₀ i j) :=
      fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1] at h1
    set φ := entropyScale (8 * Fintype.card I * τ) (3 * T ^ 2) with hPhiEq4
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have hB : 0 ≤ scale12 ^ 2 := sq_nonneg _
    have hTSqLe6 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have s1 : scale12 ^ 2 * T ^ 2 * φ ≤ scale12 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTSqLe6 hB) hφ
    have hScaledLe15 : (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg hTNonneg 4)) hφ)
    have hY : 0 ≤ scale12 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * scale12 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ)) := by
      ring
    have hExpEqPow2 : 10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (scale12 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [hExpEqPow2]
    linarith
  ·
    have hCardLeT : (Fintype.card {β // β ∈ B} : ℝ) ≤ T := by
      rw [Fintype.card_coe, hBc]; push_cast; linarith
    have hLogNonneg : 0 ≤ (n : ℝ) * Real.log p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
    have hLogCardLe : Real.log (Fintype.card ({β // β ∈ B} → ZMod (p ^ n))) ≤ T ^ 2 := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have : (Fintype.card {β // β ∈ B} : ℝ) * (n * Real.log p) ≤ T * T :=
        mul_le_mul hCardLeT hn hLogNonneg hTNonneg
      nlinarith
    have hEntropyRLe : H R ≤ T ^ 2 := (entropy_le_log_card hEachNondegenerate.1).trans hLogCardLe
    have hEntropyPairLe : H (pair2 Z R) ≤ 3 * T ^ 2 := by
      have h1 := entropy_le_log_card (Loc.pair2 hDataZ.1 hEachNondegenerate.1)
      have : Nonempty Θ := ⟨Z (Classical.arbitrary SampleDomain)⟩
      have hpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
      have hCardPos : (0 : ℝ) < Fintype.card ({β // β ∈ B} → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' hCardPos.ne'] at h1
      have h2 : Real.log (Fintype.card Θ) ≤ 2 * T := by
        calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log hpos hΘ
          _ = 2 * T := Real.log_exp _
      nlinarith
    have hu : norm2 (t • partitionValue W (pair2 Z R)) ≤ 2 * scale12 * T := by
      rw [normOf_smul]
      have hF : norm2 (partitionValue W (pair2 Z R)) ≤ 2 * T := by
        have h1 := normFromZero_partitionElement_sq (W := W) (Loc.pair2 hDataZ.1 hEachNondegenerate.1)
        have h0 : 0 ≤ norm2 (partitionValue W (pair2 Z R)) := dist_nonneg
        nlinarith
      have h0 : 0 ≤ norm2 (partitionValue W (pair2 Z R)) := dist_nonneg
      have hScalarCondition : (0 : ℝ) ≤ t := t.2
      nlinarith
    have hfix : ∀ v ∈ N, Invariant2 (pair2 (fun ω α => E α ω) Z) (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j) v) := by
      intro v hV
      induction v using OnePoint.rec with
      | infty => exact absurd hV hInftyNotMem
      | coe v0 =>
        show Invariant2 _ (shearedFieldElement S n b E i j (v0.val : ℤ))
        have hu := nondegenerate_shear5 hij hE (((v0.val : ℤ) : ZMod (p ^ n)))
        refine CoordinateMasking.fixedByStabilizer_of_determinedBy ?_ (Cone.cone_sum_fixed_by_stabilizer S hb hu)
        intro ω ω' h
        have h1 := congrArg Prod.fst h
        funext α
        exact ShearFrame.row_shear_congr (fun β => congrFun h1 β) i j _ α
    have h3 := CoordinateMasking.normSq_filtration_insert_pair hs (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j)) hDataZ.1 hEachNondegenerate hRIndep.symm hIndepZR hfix
      (Locality.snd_factors_through_pair _ _) t
    have hPartEq : partitionValue W (pair2 (G ℓ) Z') = partitionValue W (pair2 Z R) := by
      rw [hGEqU ℓ hEllMemB]
      exact partitionElement_eq_of_refines (CoordinateMasking.determined_by_trans hCoordEll.1 hf1) (CoordinateMasking.determined_by_trans hf2 hCoordEll.2)
    rw [hPartEq]
    have h2 := ShearFrame.fibre_norm_sq_perturbation_bound S b hij hT hn hcard hb hLowerBound17 hMulSpecNonneg hτ hCardTauSmall E'' E hEDoublePrimeNondeg hE hUpdateMismatchSymm (insert (optionToProjLine p s) N)
      (optionToProjLine p s) _ hu
    rw [Finset.card_insert_of_notMem hs] at h2
    set φ := entropyScale (8 * Fintype.card I * τ) (3 * T ^ 2) with hPhiEq4
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have h4 : (t : ℝ) ^ 2 * H R ≤ scale12 ^ 2 * T ^ 2 := by
      have hScalarCondition : (0 : ℝ) ≤ t := t.2
      have : (t : ℝ) ^ 2 ≤ scale12 ^ 2 := pow_le_pow_left₀ hScalarCondition ht 2
      calc (t : ℝ) ^ 2 * H R ≤ t ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left hEntropyRLe (sq_nonneg _)
        _ ≤ scale12 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hThreeLeCard : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    have hTSqLe6 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * scale12 ^ 2 * T ^ 2 * φ + scale12 ^ 2 * T ^ 2 ≤
        10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ scale12 ^ 2 := sq_nonneg _
      have hSuccSqLe : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 hThreeLeCard) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have hDiffEq : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA' : 0 ≤ scale12 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : scale12 ^ 2 * T ^ 2 ≤ scale12 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hTSqLe6 hB
      have s1 : scale12 ^ 2 * T ^ 2 * φ ≤ scale12 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right hSuccSqLe hA'
      have hScaledLe15 : (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg hTNonneg 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * scale12 ^ 2 * T ^ 2 * φ + scale12 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ)) + scale12 ^ 2 * T ^ 2 := by ring
      have hExpEqPow2 : 10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (scale12 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ)) := by ring
      have hMulAssoc : 2 * (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ scale12 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg hTNonneg 4)
      rw [e2, hExpEqPow2]
      rw [hMulAssoc] at s2
      linarith
    push_cast at h2
    linarith

end ZeroEstimates.Field
