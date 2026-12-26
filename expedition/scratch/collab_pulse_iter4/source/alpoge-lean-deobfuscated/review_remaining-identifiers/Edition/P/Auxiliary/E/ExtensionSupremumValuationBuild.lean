/- Reading edition
Defines an exponential supremum over admissible witnesses, proves it is a normalised
monotone subadditive and multiplicative-compatible function, and uses it to extend a flat
valuation to a graded one.
-/

module

public import P.Auxiliary.L.LabeledFamilyPreorderedMonoid
public import P.Auxiliary.C.ContractingAuxiliaryCoordinates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def copyIndex (B J : Type) (R : LabeledTensor P₀) : LabeledGradedFamily (P₀ ⊕ J) B :=
  ⟨Unit, Unit, R.V, R.X, StructuralData.trivialGrading B R.T, Sum.inl ∘ R.y⟩

structure AdmissibleBounds (F : TensorValuation P₀) (𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : LabeledTensor P₀, R.T ≠ 0 → (copyIndex B J R).Le w.1 → F.val R ≤ w.2

def extensionCandidates (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ)) (U : LabeledGradedFamily (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : LabeledTensor P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (copyIndex B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def extensionSup (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ)) (U : LabeledGradedFamily (P₀ ⊕ J) B) : ℝ :=
  sSup (extensionCandidates F G 𝒲 U)

theorem unit_grading_eq_trivialGrading {V : Type} {X : V → Type} (T : StructuralData B Unit Unit V X) :
    T = StructuralData.trivialGrading B (T default default) := by
  funext z w
  rw [Subsingleton.elim z default, Subsingleton.elim w default]
  rfl

theorem gradedOuterProduct_sum_left {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → StructuralData B Z W V X) (U : StructuralData B Z' W' V' X') :
    gradedOuterProduct (∑ i ∈ s, T i) U = ∑ i ∈ s, gradedOuterProduct (T i) U := by
  funext z w x; simp only [gradedOuterProduct, tensorProduct, Finset.sum_apply, sum_mul]

theorem gradedOuterProduct_add_left {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : StructuralData B Z W V X)
    (U : StructuralData B Z' W' V' X') : gradedOuterProduct (S + T) U = gradedOuterProduct S U + gradedOuterProduct T U := by
  funext z w x; simp only [gradedOuterProduct, tensorProduct, Pi.add_apply, add_mul]

variable {F : TensorValuation P₀} {𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (hGPos3 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (hWeights6 : AdmissibleBounds F 𝒲)

theorem extensionSup_nonneg (U : LabeledGradedFamily (P₀ ⊕ J) B) : 0 ≤ extensionSup F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem extensionSup_le {U : LabeledGradedFamily (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : LabeledTensor P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (copyIndex B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) :
    extensionSup F G 𝒲 U ≤ a :=
  Real.sSup_le (by rintro _ ⟨R, w, hw, h0, H, rfl⟩; exact h R w hw h0 H) ha

include p₀ hGPos3 hG hWeights6

theorem extensionCandidates_bddAbove (U : LabeledGradedFamily (P₀ ⊕ J) B) : BddAbove (extensionCandidates F G 𝒲 U) := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : LocallyRestricts (StructuralData.trivialGrading B R.T) (Sum.inl ∘ R.y) (gradedOuterProduct U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [eq_sum_single_entries U.T, gradedOuterProduct_sum_left] at H'
  obtain ⟨R', hR, hR'⟩ := LocallyRestricts.decompose_sum2 _ H'
  have hs : R.T = ∑ i, R' i default default := by
    simpa only [StructuralData.trivialGrading, Finset.sum_apply] using congrFun (congrFun hR default) default
  have key := F.val_sum_le_log_card (fun i => R' i default default) R.y (s := w.2) (fun i hi => by
      have h := hR' i
      rw [unit_grading_eq_trivialGrading (R' i)] at h
      exact hWeights6.bound w hw _ hi
        ((show (copyIndex B J (mkLabeled _ R.y)).Le (U.withTensor (singleEntry i _) * w.1) from h).trans
        (((U.single_entry_le_one i _).mul_right2 _).trans (LabeledGradedFamily.one_mul_le _)))) (hs ▸ h0)
  rw [← hs] at key
  have hl := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hGPos3]
  change F.val R ≤ w.2 + F.g R.y * Real.log U.size at key
  linarith

theorem candidate_le_extensionSup {U : LabeledGradedFamily (P₀ ⊕ J) B} (R : LabeledTensor P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0)
    (H : (copyIndex B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ extensionSup F G 𝒲 U :=
  le_csSup (extensionCandidates_bddAbove p₀ hGPos3 hG hWeights6 U) ⟨R, w, hw, h0, H, rfl⟩

theorem extensionSup_isMonotoneSubadditive : IsMonotoneSubadditive (extensionSup F G 𝒲) where
  nonneg := extensionSup_nonneg
  mono S T h := extensionSup_le (extensionSup_nonneg _) fun R w hw h0 H =>
    candidate_le_extensionSup p₀ hGPos3 hG hWeights6 R hw h0 (H.trans (h.mul_right2 w.1))
  add S T T' := extensionSup_le (add_nonneg (extensionSup_nonneg _) (extensionSup_nonneg _)) fun R w hw h0 H => by
    have H' : LocallyRestricts (StructuralData.trivialGrading B R.T) (Sum.inl ∘ R.y) (gradedOuterProduct T w.1.T + gradedOuterProduct T' w.1.T)
        (Sum.elim S.y w.1.y) := by rw [← gradedOuterProduct_add_left]; exact H
    obtain ⟨R₁, R₂, hR, h₁, h₂⟩ := LocallyRestricts.decompose_add2 H'
    rw [unit_grading_eq_trivialGrading R₁] at h₁; rw [unit_grading_eq_trivialGrading R₂] at h₂
    have hs : R.T = R₁ default default + R₂ default default :=
      congrFun (congrFun hR default) default
    rcases eq_or_ne (R₁ default default) 0 with e₁ | e₁
    · rw [e₁, zero_add] at hs; rw [← hs] at h₂
      exact (candidate_le_extensionSup p₀ hGPos3 hG hWeights6 (U := S.withTensor T') R hw h0 h₂).trans
        (le_add_of_nonneg_left (extensionSup_nonneg _))
    rcases eq_or_ne (R₂ default default) 0 with e₂ | e₂
    · rw [e₂, add_zero] at hs; rw [← hs] at h₁
      exact (candidate_le_extensionSup p₀ hGPos3 hG hWeights6 (U := S.withTensor T) R hw h0 h₁).trans
        (le_add_of_nonneg_right (extensionSup_nonneg _))
    have h := F.exp_val_add_le _ _ R.y (hG _ R.y) hGPos3 e₁ e₂
    rw [← hs] at h
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-w.2 / G))).trans
      ((add_mul ..).le.trans (add_le_add (candidate_le_extensionSup p₀ hGPos3 hG hWeights6 (U := S.withTensor T) (mkLabeled _ R.y) hw e₁ h₁)
      (candidate_le_extensionSup p₀ hGPos3 hG hWeights6 (U := S.withTensor T') (mkLabeled _ R.y) hw e₂ h₂)))

theorem extensionSup_one : extensionSup F G 𝒲 1 = 1 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (extensionSup_le zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div, div_le_iff₀ hGPos3, zero_mul]
    linarith [hWeights6.bound w hw R h0 (H.trans (LabeledGradedFamily.one_mul_le _))]
  obtain ⟨w, hw, h0, h2⟩ := hWeights6.one
  let R := mkLabeled (fun _ : (∀ _ : Empty, Unit) => (1 : ℚ)) (Empty.elim : Empty → P₀)
  have H : (copyIndex B J R).Le (1 * w.1) :=
    (show (copyIndex B J R).Le 1 from scalar_entry_restricts (scalarFamily B 1) Empty.elim _ default default
      fun e => e.elim).trans ((LabeledGradedFamily.one_le_height h0).trans (LabeledGradedFamily.le_one_mul w.1))
  refine le_trans ?_
    (candidate_le_extensionSup p₀ hGPos3 hG hWeights6 R hw (fun h => one_ne_zero (congrFun h fun e => e.elim)) H)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.nonneg2 _) hGPos3.le))
    (Real.one_le_exp (div_nonneg (by linarith) hGPos3.le))

theorem extensionSup_embedded_mul_le (A : LabeledTensor P₀) (U : LabeledGradedFamily (P₀ ⊕ J) B) :
    extensionSup F G 𝒲 (copyIndex B J A * U) ≤ Real.exp (F.val A / G) * extensionSup F G 𝒲 U :=
  extensionSup_le (mul_nonneg (Real.exp_nonneg _) (extensionSup_nonneg _)) fun R w hw h0 H => by
    obtain ⟨R', hRPrimeSpec, hR', hle⟩ := exists_restriction_val_le_add F p₀ (H.trans (LabeledGradedFamily.mul_assoc_le _ _ _)) h0
    have e := Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hGPos3.le)
    rw [add_div, Real.exp_add] at e
    exact (mul_le_mul_of_nonneg_right e (Real.exp_nonneg _)).trans ((mul_assoc ..).le.trans
      (mul_le_mul_of_nonneg_left (candidate_le_extensionSup p₀ hGPos3 hG hWeights6 (U := U) _ hw hRPrimeSpec hR') (Real.exp_nonneg _)))

theorem le_extensionSup_embedded_mul (A : LabeledTensor P₀) (hA : A.T ≠ 0) (U : LabeledGradedFamily (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * extensionSup F G 𝒲 U ≤ extensionSup F G 𝒲 (copyIndex B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine extensionSup_le (div_nonneg (extensionSup_nonneg _) (Real.exp_nonneg _)) fun R w hw h0 H => ?_
  rw [le_div_iff₀' (Real.exp_pos _)]
  have hCopyIndexLeMul : (copyIndex B J (mkLabeled (tensorProduct A.T R.T) (Sum.elim A.y R.y))).Le (copyIndex B J A * copyIndex B J R) :=
    LocallyRestricts.reindex_pullback (Equiv.punitProd _).symm (fun _ => ((), ())) (g := id)
      (fun v _ _ h => h v (by cases v <;> rfl)) fun _ _ _ => rfl
  have h := candidate_le_extensionSup p₀ hGPos3 hG hWeights6 (U := copyIndex B J A * U) _ hw (outerProduct_ne_zero hA h0)
    (hCopyIndexLeMul.trans ((H.mul_left2 _).trans (LabeledGradedFamily.le_mul_assoc _ _ _)))
  rwa [val_vectorTimesRow F hA h0, add_div, Real.exp_add, mul_assoc] at h

theorem extensionSup_constraint_mul_le {w} (hw : w ∈ 𝒲) (U : LabeledGradedFamily (P₀ ⊕ J) B) :
    extensionSup F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * extensionSup F G 𝒲 U :=
  extensionSup_le (mul_nonneg (Real.exp_nonneg _) (extensionSup_nonneg _)) fun R w' hw' h0 H => by
    obtain ⟨w'', hw'', hle, h2⟩ := hWeights6.mul w hw w' hw'
    have h := candidate_le_extensionSup p₀ hGPos3 hG hWeights6 R hw'' h0
      (((H.trans (LabeledGradedFamily.mul_assoc_le _ _ _)).trans (LabeledGradedFamily.mul_left_comm_le _ _ _)).trans (hle.mul_left2 U))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := div_le_div_of_nonneg_right (show -w'.2 ≤ w.2 + -w''.2 by linarith) hGPos3.le
    rw [add_div] at this
    linarith

theorem exists_graded_extension_with_bounds : ∃ ψ : GradedValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := extensionSup_isMonotoneSubadditive p₀ hGPos3 hG hWeights6
  obtain ⟨g, ⟨hg, hR⟩, g1, hGWeight⟩ := (monotoneSubadditiveCone.cut2 {r |
      (∃ A : LabeledTensor P₀, r = (1, copyIndex B J A, Real.exp (F.val A / G), 1)) ∨
      (∃ A : LabeledTensor P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, copyIndex B J A)) ∨
      ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}).convolveMatrix (f := extensionSup F G 𝒲) ⟨hm, by
    rintro r (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;>
      simp only [one_mul, hm.congr (LabeledGradedFamily.one_mul_le _) (LabeledGradedFamily.le_one_mul _)]
    exacts [extensionSup_embedded_mul_le p₀ hGPos3 hG hWeights6 A U, le_extensionSup_embedded_mul p₀ hGPos3 hG hWeights6 A hA U,
      extensionSup_constraint_mul_le p₀ hGPos3 hG hWeights6 hw U]⟩ (extensionSup_one p₀ hGPos3 hG hWeights6)
  obtain ⟨ψ, hψ⟩ := exists_gradedValuation_of_mul hGPos3 hg g1 hGWeight
  refine ⟨ψ, fun T y => ?_, fun w hw hT => ?_⟩
  · rcases eq_or_ne T 0 with rfl | hT
    · rw [trivialGrading_zero, ψ.zero, F.zero]
    have hLabeledBound := hR _ (Or.inl ⟨mkLabeled T y, rfl⟩) 1
    have hlo := hR _ (Or.inr (Or.inl ⟨mkLabeled T y, hT, rfl⟩)) 1
    simp only [hGWeight, g1, one_mul, mul_one] at hLabeledBound hlo
    refine (hψ (copyIndex B J (mkLabeled T y)) (trivialGrading_ne_zero_iff.2 hT)).trans ?_
    rw [le_antisymm hLabeledBound hlo, Real.log_exp, mul_div_cancel₀ _ hGPos3.ne']
    rfl
  · have h := hR _ (Or.inr (Or.inr ⟨w, hw, rfl⟩)) 1
    simp only [hGWeight, g1, one_mul, mul_one] at h
    rw [hψ w.1 hT, ← le_div_iff₀' hGPos3, Real.log_le_iff_le_exp
      (zero_lt_one.trans_le (g1 ▸ hg.mono _ _ (LabeledGradedFamily.one_le_height hT)))]
    exact h

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
