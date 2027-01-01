import UniversalDet.ComparisonClubs
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.WellFounded

/-!
# Galvin–Hajnal comparisons on arbitrary supports

Ordinal-valued functions use the dependent domain of at most countable
subsets. Two such functions are compared on the union of their supports.
Transitivity needs projection to discard letters from a middle support.
-/

namespace UniversalDet.Comparison

open Set

universe u v w

variable {X : Type u}

/-- Countable-subset space of a support, including finite subsets. -/
def Small (s : Set X) := {a : Set X // a ⊆ s ∧ a.Countable}

/-- An ordinal-valued function tagged with its actual support. -/
structure GHFun (X : Type u) where
  support : Set X
  value : Small support → Ordinal.{v}

namespace GHFun

variable {f g h : GHFun.{u,v} X}

/-- Only the restriction to the support is used. The default is irrelevant on
every countable argument used in the comparison. -/
noncomputable def eval (f : GHFun.{u,v} X) (a : Set X) : Ordinal.{v} := by
  classical
  exact if hc : (a ∩ f.support).Countable then
    f.value ⟨a ∩ f.support, Set.inter_subset_right, hc⟩ else 0

theorem eval_countable (f : GHFun.{u,v} X) (a : Set X) (hc : a.Countable) :
    f.eval a = f.value ⟨a ∩ f.support, Set.inter_subset_right,
      hc.mono Set.inter_subset_left⟩ := by
  unfold eval
  rw [dite_eq_left (hc.mono Set.inter_subset_left)]

theorem eval_congr {a b : Set X} (hab : a ∩ f.support = b ∩ f.support) :
    f.eval a = f.eval b := by
  unfold eval
  split
  next ha =>
    rw [dite_eq_left (hab ▸ ha : (b ∩ f.support).Countable)]
    exact congrArg f.value (Subtype.ext hab)
  next ha =>
    rw [dite_eq_right (hab ▸ ha : ¬ (b ∩ f.support).Countable)]

theorem eval_inter (a : Set X) {s : Set X} (hs : f.support ⊆ s) :
    f.eval (a ∩ s) = f.eval a := by
  apply eval_congr
  rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hs]

def Rel (R : Ordinal.{v} → Ordinal.{v} → Prop) (f g : GHFun.{u,v} X) : Prop :=
  OnClub (f.support ∪ g.support) (fun a => R (f.eval a) (g.eval a))

abbrev Weak (f g : GHFun.{u,v} X) : Prop := Rel (· ≤ ·) f g
abbrev Strict (f g : GHFun.{u,v} X) : Prop := Rel (· < ·) f g
abbrev Agree (f g : GHFun.{u,v} X) : Prop := Rel (· = ·) f g

theorem rel_iff {R : Ordinal.{v} → Ordinal.{v} → Prop} {s : Set X}
    (hs : f.support ∪ g.support ⊆ s) :
    Rel R f g ↔ OnClub s (fun a => R (f.eval a) (g.eval a)) := by
  have he (a : Set X) :
      R (f.eval (a ∩ (f.support ∪ g.support))) (g.eval (a ∩ (f.support ∪ g.support))) ↔
        R (f.eval a) (g.eval a) := by
    rw [eval_inter _ Set.subset_union_left, eval_inter _ Set.subset_union_right]
  constructor
  · intro hf
    exact (OnClub.lift hs hf).mono fun a _ _ => (he a).mp
  · intro hf
    apply OnClub.project hs
    exact hf.mono fun a _ _ => (he a).mpr

theorem rel_trans {R S T : Ordinal.{v} → Ordinal.{v} → Prop}
    (ht : ∀ a b c, R a b → S b c → T a c) (hfg : Rel R f g) (hgh : Rel S g h) :
    Rel T f h := by
  let u := (f.support ∪ g.support) ∪ h.support
  have h₁ : f.support ∪ g.support ⊆ u := Set.subset_union_left
  have h₂ : g.support ∪ h.support ⊆ u :=
    Set.union_subset (Set.subset_union_right.trans h₁) Set.subset_union_right
  have h₃ : f.support ∪ h.support ⊆ u :=
    Set.union_subset (Set.subset_union_left.trans h₁) Set.subset_union_right
  apply (rel_iff h₃).mpr
  apply (((rel_iff h₁).mp hfg).inter ((rel_iff h₂).mp hgh)).mono
  intro a _ _ ha
  exact ht _ _ _ ha.1 ha.2

theorem weak_trans (hfg : Weak f g) (hgh : Weak g h) : Weak f h :=
  rel_trans (R := (· ≤ ·)) (S := (· ≤ ·)) (fun _ _ _ => le_trans) hfg hgh

theorem strict_trans (hfg : Strict f g) (hgh : Strict g h) : Strict f h :=
  rel_trans (R := (· < ·)) (S := (· < ·)) (fun _ _ _ => lt_trans) hfg hgh

theorem agree_iff : Agree f g ↔ Weak f g ∧ Weak g f := by
  unfold Agree Weak Rel
  rw [Set.union_comm g.support f.support]
  constructor
  · intro he
    exact ⟨he.mono fun _ _ _ h => h.le, he.mono fun _ _ _ h => h.ge⟩
  · rintro ⟨hw, hv⟩
    exact (hw.inter hv).mono fun _ _ _ h => le_antisymm h.1 h.2

theorem strict_not_reverse (hfg : Strict f g) : ¬ Weak g f := by
  intro hgf
  unfold Strict Weak Rel at *
  rw [Set.union_comm g.support f.support] at hgf
  obtain ⟨_, _, _, hs, hw⟩ := (hfg.inter hgf).exists_subset
  exact hs.not_ge hw

theorem ordinal_no_descent (v : ℕ → Ordinal.{v}) (h : ∀ n, v (n + 1) < v n) :
    False :=
  (wellFounded_iff_isEmpty_descending_chain.mp wellFounded_lt).false ⟨v, h⟩

/-- A sequence of actual club comparisons in one universe admits a common
countable argument. No generic absoluteness is claimed by this lemma. -/
theorem no_descent (z : ℕ → GHFun.{u,v} X) (h : ∀ n, Strict (z (n+1)) (z n)) :
    False := by
  let s := ⋃ n, (z n).support
  have hh : ∀ n : ℕ, OnClub s (fun a => (z (n+1)).eval a < (z n).eval a) := by
    intro n
    have hsub : (z (n+1)).support ∪ (z n).support ⊆ s :=
      Set.union_subset (Set.subset_iUnion (fun i => (z i).support) (n+1)) (Set.subset_iUnion (fun i => (z i).support) n)
    exact (rel_iff hsub).mp (h n)
  obtain ⟨a, _, _, ha⟩ := (OnClub.all_nat hh).exists_subset
  exact ordinal_no_descent (fun i => (z i).eval a) ha

end GHFun

/-- When every element of a bounded name's value comes from one of its ground
subnames, a list can be lifted pointwise to a list of these subnames.
This uses choice only in the ambient universe. -/
theorem lift_list {N : Type w} {y : Set X} (names : Set N) (value : N → X)
    (h : y ⊆ value '' names) (a : ℕ → X) (ha : ∀ n, a n ∈ y) :
    ∃ b : ℕ → N, (∀ n, b n ∈ names) ∧ value ∘ b = a := by
  choose b hb hval using (fun n => show ∃ k ∈ names, value k = a n from h (ha n))
  exact ⟨b, hb, funext hval⟩

end UniversalDet.Comparison
