import Erdos1183.Sieve

/-! Deterministic disjointness of retained arrays. Old keys are
collected by actual physical site, independently of the sample. -/
namespace Erdos1183.Law.Sieve
open Finset
open scoped Classical
noncomputable section

variable {τ β : Type*} {s : Finset τ} {V : ℕ → β} {pos : τ → ℕ → ℕ}
    {M S : Finset ℕ} {l : List τ} {z : τ}

def area (pos : τ → ℕ → ℕ) (M : Finset ℕ) : List τ → Finset ℕ
  | [] => ∅
  | z :: l => M.image (pos z) ∪ area pos M l

def clean (V : ℕ → β) (p : ℕ → ℕ) (M H : Finset ℕ) :=
  Set.InjOn (V ∘ p) ↑M ∧ ∀ j ∈ M, ∀ x ∈ H, V (p j) ≠ V x

def next (s : Finset τ) (V : ℕ → β) (pos : τ → ℕ → ℕ) (M : Finset ℕ) (l : List τ) :=
  s.filter fun z => clean V (pos z) M (area pos M l)

theorem area_bound (pos : τ → ℕ → ℕ) (M : Finset ℕ) (l : List τ) :
    (area pos M l).card ≤ M.card * l.length := by
  induction l with
  | nil => simp [area]
  | cons z l ih =>
    rw [area,List.length_cons,Nat.mul_succ,add_comm (_ * _)]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le ih)

theorem outside {H : Finset ℕ} {p : ℕ → ℕ}
    (hc : clean V p M H) : Disjoint (M.image p) H := by
  apply disjoint_left.mpr
  intro x hx he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact hc.2 _ hj _ he rfl

theorem old {H : Finset ℕ} {p : ℕ → ℕ} (hc : clean V p M H)
    (hu : Set.InjOn V ↑H) : Set.InjOn V ↑(M.image p ∪ H) := by
  intro x hx y hy he
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact congrArg p (hc.1 hj hk he)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact False.elim (hc.2 j hj _ hy he)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact False.elim (hc.2 j hj _ hx he.symm)
  exact hu hx hy he

variable (hl : Valid (next s V pos M) l)
include hl

theorem exact_area :
    Set.InjOn V ↑(area pos M l) ∧ (area pos M l).card = M.card*l.length := by
  induction l with
  | nil => simp [area]
  | cons z l ih =>
    obtain ⟨hz,ht⟩ := hl
    obtain ⟨hi,he⟩ := ih ht
    have hc := (mem_filter.mp hz).2
    refine ⟨old hc hi,?_⟩
    rw [area,card_union_of_disjoint (outside hc),he,List.length_cons,Nat.mul_succ,
      card_image_of_injOn (fun _ ha _ hb eq => hc.1 ha hb (congrArg V eq)),add_comm]

theorem inside (h : ∀ z ∈ s, ∀ j ∈ M, pos z j ∈ S) : area pos M l ⊆ S := by
  induction l with
  | nil => simp [area]
  | cons z l ih =>
    obtain ⟨hz,ht⟩ := hl
    apply union_subset _ (ih ht)
    exact image_subset_iff.mpr (h _ (mem_filter.mp hz).1)

theorem label (w : τ → ℕ → Bool) :
    ∃ q : ℕ → Bool, ∀ x ∈ area pos M l, ∃ z ∈ l, ∃ j ∈ M, x = pos z j ∧ q x = w z j := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp [area]⟩
  | cons z l ih =>
    obtain ⟨hz,ht⟩ := hl
    have hc := (mem_filter.mp hz).2
    obtain ⟨q,hq⟩ := ih ht
    refine ⟨fun x => if x ∈ area pos M l then q x else
      decide (∃ j ∈ M, x = pos z j ∧ w z j = true),?_⟩
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have ha := disjoint_left.mp (outside hc) hx
      simp only [if_neg ha]
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      refine ⟨z,List.mem_cons_self,j,hj,rfl,?_⟩
      cases hw : w z j
      · apply decide_eq_false
        rintro ⟨k,hk,he,hh⟩
        have he' : j = k := hc.1 hj hk (congrArg V he)
        rw [← he',hw] at hh
        contradiction
      exact decide_eq_true ⟨j,hj,rfl,hw⟩
    obtain ⟨r,hr,j,hj,he,hv⟩ := hq x hx
    exact ⟨r,List.mem_cons_of_mem _ hr,j,hj,he,(ite_eq_left hx).trans hv⟩

end
end Erdos1183.Law.Sieve
