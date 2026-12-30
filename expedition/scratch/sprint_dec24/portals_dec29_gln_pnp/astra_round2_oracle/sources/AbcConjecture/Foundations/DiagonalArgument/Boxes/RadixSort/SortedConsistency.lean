module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.RadixSort.Reduction
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.StableSort
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace AbcFoundations.Diagonal.RadixSort
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {I I' Kt Kv : Type} {n : ℕ}

def RealRecordsConsistent (X : I → Kt ⊕ Option Kv → F) : Prop := ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 →
  (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k)

def Adj [LT I] (T : Kt → Prop) (X : I → Kt ⊕ Option Kv → F) : Prop := ∀ p q u, p < q → q < u →
  X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def last (X : Fin (n + 1) → Kt ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → Kt ⊕ Option Kv → F)

lemma last_zero : last X 0 = 0 := rfl
lemma last_succ (p : Fin n) :
    last X p.succ = if X p.succ (.inr none) = 1 then p.succ else last X p.castSucc := rfl

lemma last_spec (q : Fin (n + 1)) :
    last X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ last X q ∧ X (last X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [last_zero]
  | succ q ih =>
    rw [last_succ]
    split_ifs with r
    · exact ⟨le_rfl, fun p l _ => ⟨l, r⟩⟩
    · exact ⟨ih.1.trans q.castSucc_lt_succ.le, fun p l a =>
        ih.2 p (Fin.le_castSucc_iff.2 (l.lt_of_ne fun j => r (j ▸ a))) a⟩

def Near : Prop := ∀ p : Fin n, RealRecordsConsistent fun c : Bool => X (cond c p.succ (last X p.castSucc))

lemma near_iff (c : Adj (fun _ => True) X) : Near X ↔ RealRecordsConsistent X := by
  refine ⟨fun H p q => ?_, fun H p _ _ => H _ _⟩
  wlog l : p ≤ q generalizing p q
  · exact fun a b t i => (this q p (le_of_not_ge l) b a (fun j => (t j).symm) i).symm
  induction q using WellFoundedLT.induction with | ind q ih => ?_
  obtain rfl | l := l.eq_or_lt
  · simp
  cases q using Fin.cases with | zero => simp at l | succ q => ?_
  intro a b t i
  obtain ⟨f1, f2⟩ := (last_spec X _).2 p (Fin.le_castSucc_iff.2 l) a
  have f3 := (last_spec X _).1.trans_lt q.castSucc_lt_succ
  have g : ∀ j, X p (.inl j) = X (last X q.castSucc) (.inl j) := fun j =>
    f1.eq_or_lt.elim (fun e => e ▸ rfl) fun e => c _ _ _ e f3 a f2 b (fun j _ => t j) j trivial
  exact (ih _ f3 f1 a f2 g i).trans (H q false true f2 b (fun j => (g j).symm.trans (t j)) i)

lemma eq_last_iff (U : Fin (n + 1) → Kt ⊕ Option Kv → F) : (∀ p, U p = X (last X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun H => by simp +contextual [H, last_zero, last_succ], fun ⟨a, b⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact a
  | succ p ih =>
    rw [last_succ]
    split_ifs with r
    exacts [funext fun i => (b p i).1 r, (funext fun i => (b p i).2 r).trans ih]
end

variable [Fintype Kt] [Fintype Kv]

lemma isTableFreeNet_consistent_two_records {ι : Type} (u : Bool → Kt ⊕ Option Kv → ι) :
    IsTableFreeNet (10 ^ 6 * (card Kt + card Kv + 2)) fun x => ind (RealRecordsConsistent fun c i => x (u c i)) :=
  plainNet_congr (isPlainNet_mono (ite_plainNet _ _ _ _ (.var (u true (.inr none))) (ite_plainNet _ _ _ _ (.var (u false (.inr none)))
    (plainNet_rename (isPlainNet_consistency (σ := 1) (by simp)) fun y : Bool × _ => u y.1 y.2))) (by simp; omega))
    fun x => by split_ifs <;> simp [RealRecordsConsistent, Cons, *]

lemma pc_ind_near : IsTableFreeNet (10 ^ 7 * ((n + 1) * (card Kt + card Kv + 1)))
    fun x : Fin (n + 1) × (Kt ⊕ Option Kv) → F => ind (Near x.curry) := by
  let V := Fin (n + 1) × (Kt ⊕ Option Kv)
  have x : ∀ p i, Lit fun z : V ⊕ V → F => z (.inl (p, i)) := fun _ _ => .var _
  have u : ∀ p i, Lit fun z : V ⊕ V → F => z (.inr (p, i)) := fun _ _ => .var _
  have start := isPlainNet_eq (u 0) (x 0)
  have step := isPlainNet_forall fun p : Fin n => isPlainNet_forall fun i => plainNet_and
    (isPlainNet_one_ind (x p.succ (.inr none)) (u p.succ i) (x p.succ i) fun r u v => r = 1 → u = v)
    (isPlainNet_one_ind (x p.succ (.inr none)) (u p.succ i) (u p.castSucc i) fun r u v => r ≠ 1 → u = v)
  have test := isPlainNet_forall fun p : Fin n =>
    isTableFreeNet_consistent_two_records (ι := V ⊕ V) fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and start step) test) (fun x y => x (last x.curry y.1, y.2)) fun x u => ?_)
    (by simp [V]; nlinarith)
  have e : (u = fun y => x (last x.curry y.1, y.2)) ↔ ∀ p, u.curry p = x.curry (last x.curry p) := by
    simp [funext_iff, V]
  refine (and_congr_left' (e.trans (eq_last_iff ..)).symm).trans (and_congr_right fun a => ?_)
  refine forall_congr' fun p => iff_of_eq (congrArg _ ?_)
  subst a
  ext (_ | _) <;> rfl

lemma pc_consistency_of_adjacent [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (Kt ⊕ Option Kv) → F) → WeightRing,
    IsTableFreeNet (10 ^ 7 * (card I * (card Kt + card Kv + 1))) Φ ∧ (∀ x, IsSignOrZero (Φ x)) ∧
    ∀ x, Adj (fun _ => True) x.curry → Φ x = ind (RealRecordsConsistent x.curry) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨_, isPlainNet_mono (plainNet_rename (pc_ind_near (n := n)) (Prod.map o id)) (by rw [e]), fun _ => IsSignOrZero.ind _,
    fun x c => ind_congr ?_⟩
  refine (near_iff _ fun p q u l1 l2 => c _ _ _ (o.strictMono l1) (o.strictMono l2)).trans ?_
  exact (o.surjective.forall₂ (p := fun p q => x.curry p (.inr none) = 1 → x.curry q (.inr none) = 1 →
    (∀ t, x.curry p (.inl t) = x.curry q (.inl t)) → ∀ k, x.curry p (.inr k) = x.curry q (.inr k))).symm

end
end AbcFoundations.Diagonal.RadixSort
