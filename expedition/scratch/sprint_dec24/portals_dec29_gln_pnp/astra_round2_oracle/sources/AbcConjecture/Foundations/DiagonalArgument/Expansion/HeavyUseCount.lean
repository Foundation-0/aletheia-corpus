module

public import AbcConjecture.Foundations.DiagonalArgument.ExpansionStep

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def SumsAgreeByCount (c : S → C) (v : S → WeightRing) (n : A → C) (v' : A → WeightRing) : Prop :=
  ∀ k, ∑ s, ind (c s = k) * v s = ∑ a, ind (n a = k) * v' a

namespace SumsAgreeByCount
variable {c : S → C} {v : S → WeightRing} {n : A → C} {v' : A → WeightRing}

private lemma sum_weight (G : C → WeightRing) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, ind (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [ind_neg hk.symm, zero_mul, mul_zero], ind_pos rfl,
    one_mul]

lemma weight (h : SumsAgreeByCount c v n v') (G : C → WeightRing) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_weight G (T := univ.image c ∪ univ.image n) (by simp),
    sum_weight G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma pi {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → WeightRing} {n : J → A → C}
    {v' : J → A → WeightRing} (h : ∀ j, SumsAgreeByCount (c j) (v j) (n j) (v' j)) :
    SumsAgreeByCount (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prod_ind, ← prod_mul_distrib]
  rw [sum_pi_prod fun j s => ind (c j s = k j) * v j s, sum_pi_prod fun j a => ind (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end SumsAgreeByCount
end

def heavyUseCount {U : Type} [Fintype U] (st : U → UseState) (c : Bool) : ℕ := #{v | st v = some c}

def ExpOn (D i : ℕ) (p : UseSizes) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : WeightRing) (w' : A → WeightRing)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → WeightRing) (I : Y → U → Prop) (g : Y → U → UseState → WeightRing),
    (∀ y, VariablesInRange 0 i (L y)) ∧ ∑ y, nrm D (L y) ≤ 2 ^ m ∧ (∀ y v, Tri D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, ind (I y v) ∧
    ∀ G : (Bool → ℕ) → WeightRing, ∑ y, L y * ∑ st : U → UseState, G (heavyUseCount st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma heavyUseCount_comp (e : U' ≃ U) (st : U → UseState) : heavyUseCount (fun v => st (e v)) = heavyUseCount st := by
  funext c
  simp only [heavyUseCount, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma heavyStateCount_sumElim_none (st : U → UseState) : heavyUseCount (Sum.elim st fun _ : U' => none) = heavyUseCount st := by
  funext c
  simp only [heavyUseCount, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma heavyUseCount_prod (st : J × U → UseState) : heavyUseCount st = ∑ j, heavyUseCount fun v => st (j, v) := by
  funext c
  simp only [heavyUseCount, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma sum_terms (L : Y → WeightRing) (g : Y → U → UseState → WeightRing) (G : (Bool → ℕ) → WeightRing) :
    ∑ y, L y * ∑ st : U → UseState, G (heavyUseCount st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → UseState), G (heavyUseCount t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace ExpOn
variable {D i u m m' : ℕ} {p : UseSizes} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : WeightRing} {w' : A → WeightRing} {n : A → Bool → ℕ}

lemma rename (h : ExpOn D i p U m w w' n) (e : U' ≃ U) : ExpOn D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => ind (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← heavyUseCount_comp e, ← e.prod_comp]
    simp

lemma pad (h : ExpOn D i p U m w w' n) (U' : Type) [Fintype U'] : ExpOn D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => ind (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, Tri.idle p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [sum_sum_pi]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_ind, ← funext_iff, ← mul_assoc,
      mul_comm _ (ind _)]
    simp only [mul_assoc]
    rw [sum_ind' (fun _ => none) fun st' : U' → UseState => G (heavyUseCount (Sum.elim st st')) * ∏ v, g y v (st v),
      heavyStateCount_sumElim_none]

lemma fin (h : ExpOn D i p U m w w' n) (hu : card U ≤ u) : ExpOn D i p (Fin u) m w w' n :=
  (h.pad (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma prod {w : J → WeightRing} {w' : J → A → WeightRing} {n : J → A → Bool → ℕ} (h : ∀ j, ExpOn D i p U m (w j) (w' j) (n j)) :
    ExpOn D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => VariablesInRange.prod fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, nrm D (L j (y j)) := sum_le_sum fun y _ => nrm_prod_le _ _
      _ = ∏ j, ∑ y, nrm D (L j y) := sum_pi_prod fun j y => nrm D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => nrm_nonneg _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum_pi_prod, prod_mul_distrib, Fintype.prod_prod_type]
  · have tally j : SumsAgreeByCount (fun t : Y j × (U → UseState) => heavyUseCount t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (sum_terms (L j) (g j) fun c => ind (c = k)).symm.trans (hG j fun c => ind (c = k))
    rw [← (SumsAgreeByCount.pi tally).weight fun k => G (∑ j, k j), sum_terms]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, heavyUseCount_prod t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma under {w : B → WeightRing} {w' : B → A → WeightRing} {n : B → A → Bool → ℕ} (h : ∀ b, ExpOn D i p U m (w b) (w' b) (n b))
    (M : B → WeightRing) (he : ∀ b, VariablesInRange 0 i (M b)) (hM : ∑ b, nrm D (M b) ≤ 2 ^ m') :
    ExpOn D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, nrm D (M y.1) * nrm D (L y.1 y.2) := sum_le_sum fun y _ => nrm_mul_le
      _ = ∑ b, nrm D (M b) * ∑ y, nrm D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, nrm D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (nrm_nonneg _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end ExpOn

end
end AbcFoundations.Diagonal
