import Erdos1183.TreeBudget

/-! Certificate projection. The long name certifies disjointness.
Only the short name is paid for, provided one can bound the joint
event over all disjoint realizations of a fixed list of short names. -/

namespace Erdos1183.Tree.Words
open Finset
open scoped Classical BigOperators
noncomputable section

variable {V β γ κ Ω : Type*} {M : Menu V β} {A : Finset (List β)}
    {l : List β} {n : ℕ} {v : V}

def Menu.encode (M : Menu V β) (q : β → γ) : Menu V γ where
  primitive v := (M.primitive v).image q
  direct v := (M.direct v).image q
  children := M.children
  arity := M.arity

theorem encode_pack (q : β → γ) {D : Finset (List γ)}
    (h : ∀ t ∈ A, t.map q ∈ D) (ha : l ∈ pack A n) :
    l.map q ∈ pack D n := by
  induction n generalizing l with
  | zero => simp [pack] at ha ⊢; simp [ha]
  | succ n ih =>
    rw [pack] at ha ⊢
    obtain ⟨⟨s,t⟩,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,ht⟩ := mem_product.mp hs
    exact mem_image.mpr ⟨(s.map q,t.map q),mem_product.mpr ⟨h _ hs,ih ht⟩,
      (List.map_append ..).symm⟩

theorem encode_single {S : Finset β} (q : β → γ) (h : l ∈ singles S) :
    l.map q ∈ singles (S.image q) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact single_mem (mem_image_of_mem _ hx)

theorem Menu.encode_internal (q : β → γ) (h : l ∈ M.internal n v) :
    l.map q ∈ (M.encode q).internal n v := by
  induction n generalizing l v with
  | zero => simp [Menu.internal] at h
  | succ n ih =>
    rw [Menu.internal] at h ⊢
    refine encode_pack q ?_ h
    intro t ht
    rcases mem_union.mp ht with ht|ht
    · exact mem_union_left _ (encode_single q ht)
    obtain ⟨u,hu,ht⟩ := mem_biUnion.mp ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,ih ht⟩)

theorem Menu.encode_any (q : β → γ) (h : l ∈ M.any n v) :
    l.map q ∈ (M.encode q).any n v := by
  rcases mem_union.mp h with h|h
  · exact mem_union_left _ (encode_single q h)
  exact mem_union_right _ (Menu.encode_internal q h)

namespace System
variable [Fintype Ω] {μ : Law Ω} {f : γ → ℝ} {B : V → ℝ}
    {S : System V β κ Ω} {q : β → γ}

def hidden (S : System V β κ Ω) (q : β → γ) (s : List γ) : Set Ω :=
  {ω | ∃ l : List β, l.map q = s ∧ S.Valid l ∧ ω ∈ S.triggers l}

def Encoded (S : System V β κ Ω) (μ : Law Ω) (q : β → γ) (f : γ → ℝ) : Prop :=
  ∀ s, μ.P (S.hidden q s) ≤ weight f s

theorem Encoded.failure (h : S.Encoded μ q f)
    (hc : (S.toMenu.encode q).Costs f B) (d : ℕ) (v : V) :
    μ.P {ω | S.fails d v ω} ≤ (∑ x ∈ (S.primitive v).image q, f x) + B v := by
  let A := (S.toMenu.encode q).any d v
  have hs : ∀ ω ∈ {ω | S.fails d v ω}, ∃ s ∈ A, ω ∈ S.hidden q s := by
    intro ω hω
    obtain ⟨k,l,hl,he⟩ := certificate (show S.fails d v ω from hω)
    exact ⟨_,Menu.encode_any q hl,l,rfl,⟨he.nonempty,he.pair,k,he.single⟩,he.fail⟩
  exact (μ.union_bound A (S.hidden q) hs).trans
    ((sum_le_sum fun s _ => h s).trans (hc.any d v))

end System
end
end Erdos1183.Tree.Words
