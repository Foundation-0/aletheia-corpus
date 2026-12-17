/- Reading edition
Bounds the weighted norm of four-vertex evaluations via finite sum and product estimates,
builds four-vertex representations from locally realizable schemes, and verifies auxiliary
arithmetic inequalities relating widths, stages and parameters.
-/

module
public import P.Auxiliary.F.FourVertexIndicatorsAndScheme

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace IndexBounds

@[reducible] def one2 {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, Index7 := Unit, var := fun _ => i, φ := fun _ => φ }

private lemma norm_sum_le_two_pow_add {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → LaurentPoly} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, norm2 D (f i) ≤ 2 ^ b) : norm2 D (∑ i, f i) ≤ 2 ^ (a + b) :=
  calc norm2 D (∑ i, f i) ≤ ∑ i, norm2 D (f i) := norm_sum_le2 _ _
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ b := Finset.sum_le_sum fun i _ => hb i
    _ = card ι * (2 : ℝ) ^ b := by simp
    _ ≤ 2 ^ a * 2 ^ b := by gcongr; exact_mod_cast ha
    _ = 2 ^ (a + b) := (pow_add _ _ _).symm

private lemma norm_prod_le_two_pow_mul {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → LaurentPoly} (hb : ∀ i, norm2 D (f i) ≤ 2 ^ b) :
    norm2 D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc norm2 D (∏ i, f i) ≤ ∏ i, norm2 D (f i) := norm_prod_le _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i; exacts [fun i _ => normOf_nonneg _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

lemma norm_combine_le {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) → LaurentPoly}
    (G : Bool → (Fin 4 × BlockCoordinate x w → F) → LaurentPoly) (h : ∀ c v y, norm2 D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    norm2 D (fourVertexEvaluation A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have key : norm2 D (fourVertexEvaluation A G X none) ≤ 2 ^ (x + (w + (4 * ((x + 1) * w) + 4 * (2 * s)))) := by
    show norm2 D (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, A c v _) ≤ _
    refine norm_sum_le_two_pow_add (by simpa using Nat.lt_two_pow_self (n := x)) fun c => ?_
    refine norm_sum_le_two_pow_add ?_ fun θ => ?_
    · simp
    refine norm_sum_le_two_pow_add ?_ fun u => ?_
    · simp [← pow_mul, mul_comm]
    exact norm_prod_le_two_pow_mul (ι := Fin 4) fun v => h c v _
  refine key.trans_eq ?_
  congr 1; ring

theorem box_of_scheme [V : Val] {E squareCoords Y StepIndex complementDigitSum : Type} [Fintype E] [Fintype StepIndex] [Fintype squareCoords] [Fintype complementDigitSum]
    {S : Scheme2 (complementDigitSum → F) E squareCoords Y} {x w N i D a σ Z s s' : ℕ} {p : GadgetParams} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.Has2 i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.Has2 i φ → S.LocallyRealizable V i)
    (Q : TriState → squareCoords → ℕ → Prop) (e : StepIndex × Y → BlockCoordinate x w) (hw : 0 < w) (hq : card StepIndex * card complementDigitSum + N ≤ w)
    (hm : ∀ cd : StepIndex → complementDigitSum → F, wt (S.combinedMask cd (some false)) + wt (S.combinedMask cd (some true)) ≤ x * w)
    (hN : ∀ cd : StepIndex → complementDigitSum → F, S.flagWeightsSatisfy (Q none) cd → wt (S.combinedMask cd none) ≤ N)
    (h1 : card StepIndex + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (StepIndex × E) + (x + 1) * w ≤ Z) (h4 : card (StepIndex × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card squareCoords + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (degree_blockSum_ge : ∀ X : Fin 4 × BlockCoordinate x w → F, (∀ t, norm2 D (S.evaluate i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      IsSplitGadget D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.evaluate i (Q t) fun b v r => X (v, e (b, r))) : HasFourVertexRepresentation D i p x w s' := by
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := StepIndex × complementDigitSum ⊕ Fin N) (β := Fin w)
    (by simpa [Fintype.card_sum, Fintype.card_prod] using hq)
  have hle : (one2 i φ).Le V := fun _ => hφ
  have hOneStep : (one2 i φ).withinBounds D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self i, hD⟩
  have hR : S.LocallyRealizable (one2 i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have hRingSizeBound : ∀ c v, hasSizeBound (V := one2 i φ) s (S.ring i (Q none) q e c v) := fun c v =>
    of_size_le (V₀ := one2 i φ) (Scheme2.ring_size_bound (V := one2 i φ) hR hw h1 h2 h3 h4 hσ c v) hs
  have hSizeBound : ∀ b, hasSizeBound (V := one2 i φ) s fun X : Fin 4 × BlockCoordinate x w → F =>
      S.evaluate i (Q (some b)) fun block4 v r => X (v, e (block4, r)) := by
    intro b
    have h := Scheme2.generated_size_bound (V := one2 i φ) (ι := Unit ⊕ (Fin 4 × BlockCoordinate x w)) hR (Q (some b))
      (y := fun X block4 v r => X (.inr (v, e (block4, r)))) fun block4 v r => Comp.DependsOnOneCoord.coord3 _
    refine of_size_le (V₀ := one2 i φ) (@circuit_partial_apply (one2 i φ) _ _ _ _ h fun _ => 0) ?_
    simp only [Fintype.card_prod] at h3 ⊢
    have hP : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have a1 : 10 ^ 6 * (card squareCoords + 1) * Z * 1 ≤ 10 ^ 6 * (card squareCoords + 1) * Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ hP
    have a2 : (card squareCoords + 2) * (card StepIndex + 1) ≤ (card squareCoords + 2) * Z := Nat.mul_le_mul_left _ h1
    have a3 : card StepIndex * card complementDigitSum ≤ Z := le_trans (le_trans (Nat.le_add_right _ _) hq) h2
    nlinarith
  refine ⟨fun c v => S.ring i (Q none) q e c v, fun b X => S.evaluate i (Q (some b)) fun block4 v r => X (v, e (block4, r)),
    fun c v => of_size_le (hasSizeBound.lift' hle (hRingSizeBound c v)) hs', fun b => of_size_le (hasSizeBound.lift' hle (hSizeBound b)) hs',
    fun c v y => ⟨hasSizeBound.varsInRange (V := one2 i φ) (hRingSizeBound c v) hOneStep y,
      (hasSizeBound.norm_from_zero_le (V := one2 i φ) (hRingSizeBound c v) hOneStep y).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩,
    fun b y => (hasSizeBound.norm_from_zero_le (V := one2 i φ) (hSizeBound b) hOneStep y).trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun c c' v v' y y' h h' hy => Scheme2.ring_cutoff_unique h h' hy, fun c v y h b j hj => Scheme2.ring_unused_coordinate_zero hm h b j hj, fun X => ?_⟩
  have hX : fourVertexEvaluation (fun c v => S.ring i (Q none) q e c v)
      (fun b X => S.evaluate i (Q (some b)) fun block4 v r => X (v, e (block4, r))) X =
      fun t => S.evaluate i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    cases t with
    | none => exact Scheme2.sum_ring_products_eq_generated hw hm hN X
    | some b => rfl
  rw [hX]
  refine degree_blockSum_ge X fun t => ?_
  cases t with
  | none =>
    have h := norm_combine_le (D := D) (fun b X => S.evaluate i (Q (some b)) fun block4 v r => X (v, e (block4, r)))
      (fun c v y => hasSizeBound.norm_from_zero_le (V := one2 i φ) (hRingSizeBound c v) hOneStep y) X
    rw [congrFun hX none] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) hp)
  | some b => exact (hasSizeBound.norm_from_zero_le (V := one2 i φ) (hSizeBound b) hOneStep X).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma power_of_two_bounds (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * size2 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
    have h2 : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by norm_num) w).le
    rw [pow_add, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  · have : 3 + x + (Nat.log 2 w + 1) + 2 ≤ (x + 6) * (Nat.log 2 w + 1) := by nlinarith
    calc (3 + x + (Nat.log 2 w + 1) + 2) ^ 3 ≤ ((x + 6) * (Nat.log 2 w + 1)) ^ 3 := by gcongr
      _ = (x + 6) ^ 3 * size2 w := by rw [mul_pow]; rfl

lemma width_params_exist {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hnp : 0 < n := by omega
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have p1 : 3 * (x' * m * (b + 2)) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m hxb]
  have p2 : 64 * (x' * m) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)]
  have hDivMulLe := Nat.div_mul_le_self w (12 * n)
  have hLtDivMulAdd := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, p2, w / (12 * n), by nlinarith, by nlinarith⟩

lemma budget_bounds {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  have e1 : w ≤ C * w := Nat.le_mul_of_pos_left w hC
  have e2 : (C + β) * x * 32 ≤ C' := by nlinarith
  constructor <;> nlinarith

lemma size_le_linear {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 : w ≤ w * l := Nat.le_mul_of_pos_right w hl
  have h2 : x' * w ≤ x * (w * l) := Nat.mul_le_mul hx h1
  nlinarith

theorem main_box_bound {x C C' β n b J K : ℕ} {B : SignedDigitExpansion (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, IsSignNetwork (CellSide := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (hIndexJ : card (ExpansionTermIndex J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, UniformFourVertexRepresentation x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have hSixBLeN : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right b (by omega)) hn
  obtain ⟨S, hfl, hSCond, hSSpec3, hnone, hτ⟩ := scheme_bound (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by rw [← add_mul]; exact Nat.mul_le_mul_right n (by omega))
  have : Nonempty (ExpansionTermIndex J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := ExpansionTermIndex J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using hIndexJ)
  have hde : ∀ st, Function.invFun enc (enc st) = st := Function.leftInverse_invFun enc.injective
  obtain ⟨φ, hMemR, hUniversalRule⟩ := (S.centeredMatrixOfCode enc (Function.invFun enc)).exists_universal_scheme_rule (a := 8 * n) (R := (C + C' + β) * n)
    (by simp; omega) (by simp; omega) fun v c y d => by
      simp only [Scheme2.centeredMatrixOfCode]; split_ifs
      · exact hτ _ _ _ _
      · simp; positivity
  refine ⟨φ, hMemR, fun V D i w x' hφ hD hICond hLarge hx' => ?_⟩
  obtain ⟨m, rfl⟩ := hICond
  obtain ⟨hw0, hMulLe, κ, hKappaLe, hCeilBound⟩ := width_params_exist hb hn rfl hLarge hx'
  obtain ⟨σ, hσ1, hσ2⟩ := power_of_two_bounds x (n * m)
  have e : Fin (x' * m) × Fin n ≃ BlockCoordinate x' (n * m) := Fintype.equivOfCardEq (by simp; ring)
  have hNPos : 0 < n := by omega
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by
    rw [show (C + β) * n * (x' * m) = (C + β) * x' * (n * m) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx')
  have hXPrimeMulLe : x' * m * n ≤ x * (n * m) := by
    rw [show x' * m * n = x' * (n * m) by ring]; exact Nat.mul_le_mul_right _ hx'
  have hxz := Nat.zero_le (x * (n * m))
  have hEightNKappaLe : 8 * (n * κ) ≤ n * m := le_trans (Nat.le_add_left _ _) hKappaLe
  refine box_of_scheme (StepIndex := Fin (x' * m)) (complementDigitSum := Fin (b + 2)) (N := 8 * (n * κ)) (σ := σ)
    (Z := 8 * (x + 1) * (n * m)) (s := K * (n * m) * size2 (n * m)) hφ ?hD hUniversalRule (flagCondition κ) e hw0 ?hq ?hm ?hN ?h1 ?h2 ?h3 ?h4
    ?hσ ?hs ?hs' ?hp ?degree_blockSum_ge
  case hD => exact fun y => (hMemR y).trans (by exact_mod_cast hD)
  case hq => simpa using hKappaLe
  case h1 => simp; linarith [Nat.le_mul_of_pos_right (x' * m) hNPos]
  case h2 => exact Nat.le_mul_of_pos_left (n * m) (by positivity)
  case h3 => simp; linarith
  case h4 => simp; linarith
  case hσ => exact hσ1
  case hs =>
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * size2 (n * m)) := Nat.mul_le_mul_left _ hσ2
      _ = _ := by ring
  case hs' => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  case hp => exact size_le_linear hx' hw0 (by unfold size2; positivity)
  case hm =>
    intro cd
    rw [Scheme2.wt_combined_mask, Scheme2.wt_combined_mask, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _b : Fin (x' * m), n := Finset.sum_le_sum fun b _ => hSSpec3 _
      _ = x' * (n * m) := by simp; ring
  case hN =>
    intro cd hFlagIff
    have hA : admissibleTermAssignment κ none fun b => Function.invFun enc (cd b) :=
      (flagCondition_iff κ none _).1 fun k => by simpa [Scheme2.flagWeightsSatisfy, Scheme2.centeredMatrixOfCode, hfl] using hFlagIff k
    rw [Scheme2.wt_combined_mask]
    calc _ ≤ ∑ b, if (Function.invFun enc (cd b)).isRight then 4 * n else 0 := Finset.sum_le_sum fun b _ => hnone _
      _ = 4 * n * #{b | (Function.invFun enc (cd b)).isRight} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * n * (2 * κ) := Nat.mul_le_mul_left _ (card_right_le hA)
      _ = 8 * (n * κ) := by ring
  case degree_blockSum_ge =>
    intro X hX
    have hW : ∀ t, (S.centeredMatrixOfCode enc (Function.invFun enc)).evaluate i (flagCondition κ t) (fun b v r => X (v, e (b, r))) =
        B.evaluate ((C + β) * n) (C' * n) i κ (fun y => y 0 = y 2 ∧ y 1 = y 3)
          (fun b v => binaryEquiv n fun r => X (v, e (b, r))) t := by
      intro t
      rw [S.generated_eq_of_state_encoding hde]
      unfold Scheme2.evaluate SignedDigitExpansion.evaluate
      refine Finset.sum_congr rfl fun st _ => ?_
      have hFlagIff : S.flagWeightsSatisfy (flagCondition κ t) st ↔ admissibleTermAssignment κ t st := by
        rw [← flagCondition_iff]; simp only [Scheme2.flagWeightsSatisfy, hfl]
      simp only [hFlagIff]
      congr 1
      exact Finset.prod_congr rfl fun b _ => hSCond _ _ _
    simp only [hW] at hX ⊢
    have hParamBound := budget_bounds (N := x' * m) (L := n * κ) hC hC' hMulLe hCeilBound hxm
    have h := is_split_gadget_generated (D := D) (i := i) (κ := κ) (p := fourVertexBudget (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp only [fourVertexBudget, Fintype.card_fin]; rw [show C * n * κ = C * (n * κ) by ring]; exact hParamBound.1)
      (by simpa [fourVertexBudget] using hxm)
      (by simp only [fourVertexBudget, Fintype.card_fin]; rw [show C' * n * κ = C' * (n * κ) by ring]; exact hParamBound.2)
      (fun b v => binaryEquiv n fun r => X (v, e (b, r))) hX
    convert h using 1
    simp only [(binaryEquiv n).apply_eq_iff_eq, funext_iff]
    constructor
    · rintro ⟨hLeft, h13⟩ b
      exact ⟨fun r => hLeft _, fun r => h13 _⟩
    · intro h
      exact ⟨e.surjective.forall.2 fun monoElt => (h monoElt.1).1 monoElt.2, e.surjective.forall.2 fun monoElt => (h monoElt.1).2 monoElt.2⟩

end IndexBounds
end
end AuxiliaryTheory.SignedSumProduct
