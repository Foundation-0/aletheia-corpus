/- Reading edition
Builds side and core indicator vectors over a four-vertex index set with weight bounds,
decomposes sign tensors through them, sums routed monomials, and characterizes state flags
to bound a signed expansion scheme.
-/

module
public import P.Auxiliary.F.FourVertexRingPackingGadget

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
variable {n J z : ℕ}

def binaryEquiv (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev ComplexSubfield (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def sideLength (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma exists_padded_encoding {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => tensorPow_regroup n ((binaryEquiv l).symm y), fun a => binaryEquiv l fun i => a (Fin.castLE h i), fun y => ?_, fun y r hr => ?_,
    fun a ha => ?_⟩
  · rw [← Equiv.eq_symm_apply]; funext i; simp [tensorPow_regroup]
  · simp [tensorPow_regroup, hr]
  · funext r; by_cases hr : (r : ℕ) < l
    · simp [tensorPow_regroup, hr]
    · simp [tensorPow_regroup, hr, ha r hr]

def sideIndicator (n p : ℕ) (ch : Option Bool) (e : ComplexSubfield n) : F := indicator2 (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < sideLength n p b)
def coreIndicator (n : ℕ) (ch : Option Bool) (e : ComplexSubfield n) : F := indicator2 (ch = none ∧ ∃ k, e.1 = .inr k)

lemma wt_sideIndicator_le (p : ℕ) (b : Bool) : wt (sideIndicator n p (some b)) ≤ sideLength n p b := by
  have key : ∀ e, e ∈ ({e | sideIndicator n p (some b) e = 1} : Finset (ComplexSubfield n)) → e.1 = .inl b ∧ (e.2 : ℕ) < sideLength n p b := by
    intro e he; rw [mem_filter, sideIndicator, @indicator_eq_one_iff Val.empty2] at he
    obtain ⟨b', hb', h1, h2⟩ := he.2; cases Option.some_inj.1 hb'; exact ⟨h1, h2⟩
  unfold wt
  calc #{e : ComplexSubfield n | sideIndicator n p (some b) e = 1} ≤ #(range (sideLength n p b)) :=
        card_le_card_of_injOn (fun e => (e.2 : ℕ)) (fun e he => mem_range.2 (key e he).2)
          (fun e he e' heRight hee => Prod.ext ((key e he).1.trans (key e' heRight).1.symm) (Fin.ext hee))
    _ = sideLength n p b := card_range _
lemma wt_sideIndicator_none (p : ℕ) : wt (sideIndicator n p none) = 0 := by
  simp [wt, sideIndicator, indicator2]
lemma wt_coreIndicator_some (b : Bool) : wt (coreIndicator n (some b)) = 0 := by
  simp [wt, coreIndicator, indicator2]
lemma wt_coreIndicator_le : wt (coreIndicator n none) ≤ 4 * n := by
  unfold wt
  calc #{e : ComplexSubfield n | coreIndicator n none e = 1} ≤ #(univ.image fun q : Fin 4 × Fin n => ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card; intro e he
        rw [mem_filter, coreIndicator, @indicator_eq_one_iff Val.empty2] at he
        obtain ⟨-, k, hk⟩ := he.2; exact mem_image.2 ⟨(k, e.2), mem_univ _, Prod.ext hk.symm rfl⟩
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma exists_sign_tensor_decomp {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : IsSignNetwork (CellSide := fun _ => X) fourCycleEndpoints ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (ComplexSubfield n → F) → SignType, ∀ x, (t x : LaurentPoly) =
      ∑ d : Fin 4 → ComplexSubfield n → F, indicator2 (maskedAgreement (sideIndicator n p) d) * ∏ v, (T v (x v) (d v) : LaurentPoly) := by
  classical
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = sideLength n p (channelSide s) := by subst hL; intro s; fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s => by rw [hl]; cases channelSide s <;> simp [sideLength, hp]
  choose enc dec hde hEvalOne hed using fun s => exists_padded_encoding (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, fourCycleEndpoints s b = v → sharedEdgeIndex v (channelSide s) = s := by decide
  have hSharedEdgeCancel : ∀ v b, sharedEdgeIndex (vertexMap (sharedEdgeIndex v b)) b = sharedEdgeIndex v b := fun v b => by
    have := channel_of_representative_side (sharedEdgeIndex v b); rwa [channel_side_eq] at this
  refine ⟨fun v x vec => if ∀ e : ComplexSubfield n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < sideLength n p b) → vec e = 0 then
    A v x fun s => dec s fun r => vec (.inl (channelSide s), r) else 0, fun x => ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → ComplexSubfield n → F := fun y v e =>
    Sum.elim (fun b => enc (sharedEdgeIndex v b) (y (sharedEdgeIndex v b)) e.2) (fun _ => 0) e.1
  rw [ht x]; push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' hEq; funext s
    have h1 : ∀ r, enc s (y s) r = enc s (y' s) r := fun r => by
      have := congrFun (congrFun hEq (vertexMap s)) (.inl (channelSide s), r)
      simp only [φ, Sum.elim_inl] at this; rwa [channel_of_representative_side] at this
    rw [← hde s (y s), ← hde s (y' s)]; congr 1; funext r; exact h1 r
  · intro d hd; by_contra hNonzero; apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 hNonzero
    have hT : ∀ v, ∀ e : ComplexSubfield n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < sideLength n p b) → d v e = 0 := by
      intro v; by_contra hWitness; apply prod_ne_zero_iff.1 hp' v (mem_univ _); simp only [hWitness, ↓reduceIte, SignType.coe_zero]
    have hC' : maskedAgreement (sideIndicator n p) d := SignedSumProduct.of_indicator_ne_zero hC
    refine ⟨fun s => dec s fun r => d (vertexMap s) (.inl (channelSide s), r), ?_⟩
    funext v e; rcases e with ⟨b | k, r⟩
    · simp only [φ, Sum.elim_inl]
      rw [hed]
      · simp only [channel_side_eq]
        by_cases hr : (r : ℕ) < sideLength n p b
        · exact hC' (some b) (.inl b, r) (by rw [sideIndicator, @indicator_eq_one_iff Val.empty2]; exact ⟨b, rfl, rfl, hr⟩) _ v (hSharedEdgeCancel v b)
        · rw [hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr'), hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr')]
      · intro r' hr'; apply hT; rintro ⟨b', hb', hLtSide⟩; rw [hl] at hr'
        simp only [Sum.inl.injEq] at hb'; subst hb'; exact hr' hLtSide
    · exact (hT v _ (by rintro ⟨b', hb', -⟩; cases hb')).symm
  · intro y
    have hPhiSideProp : maskedAgreement (sideIndicator n p) (φ y) := by
      intro ch e he v v' hAgree; rcases ch with _ | b
      · simp [sideIndicator, indicator2] at he
      · rw [sideIndicator, @indicator_eq_one_iff Val.empty2] at he; obtain ⟨b', hb', he1, -⟩ := he; obtain rfl : b = b' := Option.some_inj.1 hb'
        rcases e with ⟨c, r⟩; simp only at he1; subst he1; simp only [φ, Sum.elim_inl]
        rw [show sharedEdgeIndex v b = sharedEdgeIndex v' b from hAgree]
    have hPhiZeroOutside : ∀ v, ∀ e : ComplexSubfield n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < sideLength n p b) → φ y v e = 0 := by
      rintro v ⟨b | k, r⟩ he
      · simp only [φ, Sum.elim_inl]; apply hEvalOne; rw [hl, channel_side_eq]; intro hr; exact he ⟨b, rfl, hr⟩
      · rfl
    rw [show (indicator2 (maskedAgreement (sideIndicator n p) (φ y)) : LaurentPoly) = 1 by simp only [indicator2, hPhiSideProp, ↓reduceIte], one_mul]
    refine prod_congr rfl fun v _ => ?_
    rw [ite_eq_left_iff.2 fun h => absurd (hPhiZeroOutside v) h]; congr 1; refine hA _ _ _ _ ?_
    rintro s ⟨b, hRel⟩; simp only [φ, Sum.elim_inl]; rw [hadj s b v hRel]; exact (hde s (y s)).symm

def routedMono (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : ComplexSubfield n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma sum_routed_mono_eq (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → ComplexSubfield n → F, indicator2 (maskedAgreement (coreIndicator n) d) * ∏ v, mono i (routedMono f v (x v) (d v)) = mono i (f x) := by
  have hx : ∀ v, mono i (routedMono f v (x v) (fun e : ComplexSubfield n => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)) =
      if v = 0 then mono i (f x) else 1 := by
    intro v; by_cases hWitness : v = 0 <;> simp [routedMono, hWitness, mono_zero_exponent]
  rw [Finset.sum_eq_single (fun _ (e : ComplexSubfield n) => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)]
  · have hc : maskedAgreement (coreIndicator n) fun _ (e : ComplexSubfield n) => Sum.elim (fun _ => (0 : F)) (fun k => x k e.2) e.1 :=
      fun _ _ _ _ _ _ => rfl
    simp only [hx, indicator2, hc, ite_true, one_mul, Fin.prod_univ_four]; simp
  · intro d _ hd; by_contra hNonzero
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 hNonzero
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v; by_contra hWitness; apply prod_ne_zero_iff.1 hp v (mem_univ _); rw [routedMono, ite_eq_right_of_eq_false _ _ (eq_false hWitness), mono_zero_sign]
    apply hd; funext v e; rcases e with ⟨b | k, r⟩
    · exact (H v).1 b r
    · exact (SignedSumProduct.of_indicator_ne_zero hC none (.inr k, r) (by simp [coreIndicator, indicator2]) v k trivial).trans ((H k).2 r)
  · intro h; exact absurd (mem_univ _) h

def stateFlags (st : ExpansionTermIndex J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => indicator2 (∃ a, st = .inr (some (c, a)))) fun b => cond b (indicator2 (∃ j, st = .inl j)) (indicator2 (st = .inr none))
def flagCondition (κ : ℕ) (s : TriState) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma flagCondition_iff {StepIndex : Type} [Fintype StepIndex] (κ : ℕ) (s : TriState) (st : StepIndex → ExpansionTermIndex J z) :
    (∀ k, flagCondition κ s k (wt fun b => stateFlags (st b) k)) ↔ admissibleTermAssignment κ s st := by
  have e1 : ∀ c, wt (fun b => stateFlags (st b) (.inl c)) = auxNode st c := fun c => by
    unfold wt auxNode; congr 1; ext b; simp [stateFlags, @indicator_eq_one_iff Val.empty2]
  have e2 : ∀ c, wt (fun b => stateFlags (st b) (.inr c)) = 0 ↔ ∀ b, stateFlags (st b) (.inr c) ≠ 1 := fun c => by
    simp [wt, card_eq_zero, filter_eq_empty_iff]
  rcases s with _ | _ | _ <;> simp only [flagCondition, admissibleTermAssignment, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [stateFlags, @indicator_eq_one_iff Val.empty2] <;> tauto

lemma card_right_le {StepIndex : Type} [Fintype StepIndex] {κ : ℕ} {st : StepIndex → ExpansionTermIndex J z} (h : admissibleTermAssignment κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [auxNode, card_eq_zero, filter_eq_empty_iff] at h2
  calc #{b | (st b).isRight} ≤ #(univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b => ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card; intro b hb
        simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        · simp [hst] at hb
        · exact absurd hst (h0 b)
        · fin_cases c
          · exact .inl ⟨k, rfl⟩
          · exact .inr ⟨k, rfl⟩
          · exact absurd ⟨k, hst⟩ (h2 (mem_univ b))
    _ ≤ auxNode st 0 + auxNode st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem scheme_bound {B : SignedDigitExpansion (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, IsSignNetwork (CellSide := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : Scheme2 (ExpansionTermIndex J z) (ComplexSubfield n) (Fin 3 ⊕ Bool) (Fin n), S.flag = stateFlags ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => binaryEquiv n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hW using hG
  choose T hT using fun j => exists_sign_tensor_decomp (hp j) (hW j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o w =>
    o.elim ((if I fun v => binaryEquiv n (w v) then 1 else 0), 0) fun dg => B.decodeEntry lo hi dg.1 dg.2 fun v => binaryEquiv n (w v)
  refine ⟨⟨fun st ch => st.elim (fun j => sideIndicator n (p j) ch) fun _ => coreIndicator n ch, stateFlags,
    fun v st x d => st.elim (fun j => (T j v (binaryEquiv n x) d, if v = 0 then -B.h j else 0)) fun o => routedMono (f o) v x d⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro i st x; rcases st with j | o
    · have hm : ∀ v d, mono i (T j v (binaryEquiv n (x v)) d, if v = 0 then -B.h j else 0) =
          (T j v (binaryEquiv n (x v)) d : LaurentPoly) * if v = 0 then mono i (1, -B.h j) else 1 := by
        intro v d; split_ifs
        · exact mono_eq_sign_mul_mono_one _ _ _
        · rw [mono_zero_exponent, mul_one]
      simp only [Scheme2.term, Sum.elim_inl, SignedDigitExpansion.term, hm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rw [hT j (fun v => binaryEquiv n (x v)), sum_mul]; exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    · simp only [Scheme2.term, Sum.elim_inr]; rw [sum_routed_mono_eq]
      rcases o with _ | dg
      · simp only [f, Option.elim, SignedDigitExpansion.term, Sum.elim_inr, mono_zero_exponent]; split_ifs <;> simp [indicator2, *]
      · rfl
  · rintro (j | o)
    · have h0 := wt_sideIndicator_le (n := n) (p j) false; have h1 := wt_sideIndicator_le (n := n) (p j) true
      simp only [Sum.elim_inl]; simp only [sideLength, Bool.cond_true, Bool.cond_false] at h0 h1; have := hp j; omega
    · simp [wt_coreIndicator_some]
  · rintro (j | o)
    · simp [wt_sideIndicator_none]
    · simpa using wt_coreIndicator_le
  · have hh := hB.1
    rintro v (j | o) x d
    · have := hh j; simp only [Sum.elim_inl]; split_ifs <;> simp only [abs_neg, abs_zero] <;> try omega
      rw [abs_le]; omega
    · simp only [Sum.elim_inr, routedMono]; split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · simp [f]
      · have := k.2; fin_cases c <;> simp [f, SignedDigitExpansion.decodeEntry] <;> rw [abs_le] <;> constructor <;> omega

end IndexBounds
end
end AuxiliaryTheory.SignedSumProduct
