import Erdos1183.WorldGuard
import Erdos1183.WorldKeep
import Erdos1183.WorldFrozen

/-! Record the auxiliary guard as a statement purely on the sites
of a single witness, so it can be passed to larger regions. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
variable {r s : Record} {q : Ray} {c : Cut} {z : P.Signs S i → Bool}

def addSign (P : World) (S : Finset ℕ) (i : ℕ) (r : Record) (z : P.Signs S i → Bool) :
    Record :=
  { r with signBit := Function.update r.signBit i (fun x => z (entry S (P.refined i) x)) }

def put (P : World) (S : Finset ℕ) (i : ℕ) (R : α → Record) (a : α × (P.Signs S i → Bool)) :=
  P.addSign S i (R a.1) a.2

theorem addSign_new :
    (P.addSign S i r z).signBit i x = z (entry S (P.refined i) x) :=
  by simp [addSign]

theorem addSign_old (hj : j ≠ i) :
    (P.addSign S i r z).signBit j x = r.signBit j x :=
  congrFun (Function.update_of_ne hj _ _) _

theorem addSign_before (hi : A ≤ i) :
    (P.addSign S i r z).before A B = r.before A B := by
  have ht : ((P.addSign S i r z).before A B).signBit = (r.before A B).signBit := by
    funext j x
    by_cases hj : j < A
    · simp only [Record.before,ite_eq_left hj,addSign_old (hj.trans_le hi).ne]
    simp only [Record.before,ite_eq_right hj]
  exact congrArg (fun b => Record.mk r.base b (r.before A B).super (r.before A B).trial) ht

theorem addSign_legal (h : r.Legal P S) : (P.addSign S i r z).Legal P S := by
  refine ⟨h.initial,?_,h.super,h.trials⟩
  intro j x hx y hy he
  by_cases hj : j = i
  · subst j
    rw [addSign_new,addSign_new,(entry_eq hx hy).mpr he]
  rw [addSign_old hj,addSign_old hj,h.signs _ _ hx _ hy he]

def Record.Seal (r : Record) (P : World) (q : Ray) : Prop :=
  ∀ c ∈ cuts q.n, ∀ f : P.book.Alphabet P.top (back q.i) → Bool,
    ∀ E : Finset ℕ, E.card ≤ Kit.damage q.i →
    (∀ j ∈ q.witness P, j ∉ E →
      ((r.pre P q.i (q.point j) ^^ r.signBit q.i (q.point j)) ^^ f (P.coarse q.i (q.point j))) =
        cutBit c j) → False

theorem seal_sign {z' : P.Signs S q.i → Bool} (hz : P.protects S q.i (r.pre P q.i) z')
    (hr : q.Fits P S) (hd : q.Deficient P) : (P.addSign S q.i r z').Seal P q := by
  intro c hc f E he ha
  refine hz.excludes (z := fun x => f (P.coarse q.i x)) (fun _ _ _ _ h => congrArg f h)
    hr hd hc he ?_
  intro j hj hj'
  have he' := ha j hj hj'
  have hm : (P.addSign S q.i r z').pre P q.i (q.point j) = r.pre P q.i (q.point j) := by
    exact congrArg₂ Bool.xor (congrArg₂ Bool.xor rfl
      (blend_congr fun t ht => addSign_old (mem_Ico.mp ht).2.ne))
      (blend_congr fun _ _ => Record.keep_mask rfl (fun _ => rfl))
  rw [addSign_new,hm] at he'
  exact he'

theorem Record.Seal.transfer (h : r.Seal P q)
    (hp : ∀ j ∈ q.witness P, s.pre P q.i (q.point j) = r.pre P q.i (q.point j))
    (hg : ∀ j ∈ q.witness P, s.signBit q.i (q.point j) = r.signBit q.i (q.point j)) :
    s.Seal P q := by
  intro c hc f E he ha
  apply h _ hc f _ he
  intro j hj hn
  rw [← hp j hj,← hg j hj]
  exact ha j hj hn

end World
end
end Erdos1183
