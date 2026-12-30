module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.Lemmas

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : UseSizes} {J Kt : Type} [Fintype J] [Fintype Kt] (A : RemovalHostPair x w)

def ThreePartCondition (D i : ℕ) (p : UseSizes) : Prop := ∀ (y : Bool → Ln x w → F) t,
  Tri D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, ind (StOf a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev flag (b : Bool) : MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w := .inl (.inl (.inl (.inl b)))
def F1 (c : J → Bool ⊕ Kt → F) (y : J → Ln x w → F) (t : J → Bool × Ln x w → F) (v : J → MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F) : WeightRing :=
  ind (IsValidPairControl c) * (ind (∀ j, v j = v (mate c j)) *
    ∏ j, phi A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_state {R : Type} {a : Bool ⊕ R → F} (h : hv a ≤ 1) (k : Bool → ℕ) :
    ∑ st : UseState, ind ((fun c => if st = some c then 1 else 0) = k) * ind (StOf a st) =
      (ind ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : WeightRing) := by
  obtain ⟨s, hs⟩ : ∃ s : UseState, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [hv, wt_eq_sum, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, StOf a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← ind_congr (hs c), ind_one]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, ind_eq_one]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (ind (_ = s)), sum_ind']

lemma exp_pair (h0 : IsBlindIndependentOfFaces A) (h1 : Supp A) (h2 : ThreePartCondition A D i p) (y y' : Ln x w → F) (t t' : Bool × Ln x w → F) :
    Exp D i p 1 0 (fun _ : Unit => ind (y = y') * FacesEqualIndicator t * FacesEqualIndicator t')
      (fun _ (v : MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * FacesEqualIndicator t'))
      fun _ v c => if v (flag c) = 1 then 1 else 0 := by
  refine (exp_mul (m' := 0) (Exp.one fun _ : Unit => h2 (cond · y' y) t) (fun _ => FacesEqualIndicator t') (fun _ => (IsSignOrZero.ind _).ep)
    fun _ => by simpa [FacesEqualIndicator] using nrm_ind_le _).congr (fun _ => by simp only [FacesEqualIndicator, ← ind_mul, cond]; ring) fun _ k => ?_
  simp only [sum_sumElim₂, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset UseState))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (sum_state (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma expansion_inactive_item (t : Bool × Ln x w → F) : Exp D i p 1 0 (fun _ : Unit => FacesEqualIndicator t)
    (fun _ (v : MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F) => ind ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * FacesEqualIndicator t)
    fun _ v c => if v (flag c) = 1 then 1 else 0 := by
  refine ((Exp.const (f := fun _ : Unit => FacesEqualIndicator t) (m := 0) (fun _ => (IsSignOrZero.ind _).ep)
    fun _ => by simpa [FacesEqualIndicator] using nrm_ind_le _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (ind (_ = (0 : MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F))), sum_ind']
  simp

lemma exp_one (h0 : IsBlindIndependentOfFaces A) (h1 : Supp A) (h2 : ThreePartCondition A D i p) (c : J → Bool ⊕ Kt → F) (y : J → Ln x w → F)
    (t : J → Bool × Ln x w → F) :
    Exp D i p (card J) 0 (fun _ : Unit => ind (IsValidPairControl c ∧ ∀ i j, Mate c i j → ∀ k, y i k = y j k) * ∏ j, FacesEqualIndicator (t j))
      (fun _ => F1 A c y t) fun _ v b => wt fun j => v j (flag b) * c j (.inl false) := by
  by_cases hv : IsValidPairControl c
  swap
  · exact exp_zero (fun _ => by simp [hv]) fun _ _ => by simp [F1, hv]
  have h := mate_inv c hv
  let f := fun j (v : MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F) => phi A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => ind (c j (.inl true) = 1 → ∀ k, y j k = y (mate c j) k) * FacesEqualIndicator (t j)
  have one : ∀ j : {j // Rep c j}, Exp D i p 1 0 (fun _ : Unit => g j * if mate c j = j then 1 else g (mate c j))
      (fun _ v => f j v * if mate c j = j then 1 else f (mate c j) v)
      fun _ v b => if v (flag b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : mate c j = j
    · simpa only [f, g, phi, n, flag_ne_one_of_inv_of_fixed h n, ite_true, ite_false, mul_one, false_imp_iff, ind_true, one_mul]
        using expansion_inactive_item (t j)
    · have k := flags_of_inv_of_ne h n a
      refine (exp_pair h0 h1 h2 (y j) (y (mate c j)) (t j) (t (mate c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (mate c j) <;> simp [e]
      · simp only [f, phi, n, k, ite_true, ite_false]
  refine exp_count (n := fun _ v b => ∑ j : {j // Rep c j}, if v j (flag b) = 1 then 1 else 0)
    (((Exp.prod one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [ind_congr (and_iff_right hv), inv_test h, ← prod_ind, ← prod_mul_distrib, prod_pair (inv_rep h)]
  · simp only [F1, hv, ind_true, one_mul]
    exact fac_wt (inv_rep h) (fun v : {j // Rep c j} → MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F =>
      ind ((fun b => ∑ j, if v j (flag b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (supp h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (Rep c)) (by simp) fun j => if v j (flag b) = 1 then 1 else 0, sum_filter,
      wt_eq_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (flag b) = 1
    · have := not_not.1 fun o => ne_one.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, Rep, this]
    · simp [ne_one.1 a]

end
end AbcFoundations.Diagonal.InstanceStep
