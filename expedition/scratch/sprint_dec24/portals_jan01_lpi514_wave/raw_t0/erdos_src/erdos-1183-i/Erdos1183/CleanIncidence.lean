import Erdos1183.CleanThresholds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum

/-!
Choose repeated or disclosed positions only after fixing the earlier
row inventory. The cost is expressed solely by the length of the
current row and the size of that inventory.
-/
namespace Erdos1183.Near.Schedule
open Finset Erdos1183.Row Erdos1183.Word Erdos1183.Word.Layout.Rows
open scoped Classical
noncomputable section

variable {α β M : Type*} {T : Finset α} {B n k : ℕ}

theorem cover_count {W : Type*} (A : Finset W) (P : W → α → Prop)
    (hc : ∀ x ∈ T, ∃ a ∈ A, P a x)
    (hf : ∀ a ∈ A, ∀ S ⊆ T, S.Nonempty → (∀ x ∈ S, P a x) → S.card ≤ B) :
    T.card ≤ A.card * B := by
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul A (fun a => T.filter (P a)) B ?_)
  · intro x hx
    obtain ⟨a,ha,he⟩ := hc _ hx
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,he⟩⟩
  intro a ha
  rcases (T.filter (P a)).eq_empty_or_nonempty with he|he
  · simp [he]
  exact hf a ha _ (filter_subset _ _) he (fun _ hx => (mem_filter.mp hx).2)

theorem choose_sites {S : Sites n} (h : k ≤ S.card) :
    ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ j, f j ∈ S := by
  obtain ⟨s,hs,hk⟩ := exists_subset_card_eq h
  exact ⟨_,(s.orderEmbOfFin hk).strictMono,fun j => hs (s.orderEmbOfFin_mem hk j)⟩

theorem choose_one {S : Sites n} (h : 3 ≤ S.card)
    {t : Fin n → ℤ} (ht : Function.Injective t) : ∃ i ∈ S, t i ≠ 0 := by
  obtain ⟨f,hf,hs⟩ := choose_sites h
  by_cases he : t (f 0) = 0
  · exact ⟨_,hs 1,fun h' => (by decide : (0 : Fin 3) ≠ 1)
      (hf.injective (ht (he.trans h'.symm)))⟩
  exact ⟨_,hs 0,he⟩

theorem choose_two {t : Fin n → ℤ} (ht : Function.Injective t)
    {f : Fin 5 → Fin n} (hf : StrictMono f) :
    ∃ a b, t (f a) ≠ 0 ∧ t (f b) ≠ 0 ∧ t (f a) ≠ t (f b) := by
  have hn {a b} (he : a ≠ b) : t (f a) ≠ t (f b) := (ht.comp hf.injective).ne he
  by_cases he : t (f 0) = 0
  · exact ⟨1,2,fun h => hn (by decide : (1 : Fin 5) ≠ 0) (h.trans he.symm),
      fun h => hn (by decide : (2 : Fin 5) ≠ 0) (h.trans he.symm),hn (by decide)⟩
  by_cases he' : t (f 1) = 0
  · exact ⟨0,2,he,fun h => hn (by decide : (2 : Fin 5) ≠ 1) (h.trans he'.symm),hn (by decide)⟩
  exact ⟨0,1,he,he',hn (by decide)⟩

variable [DecidableEq M]

def mainDefect (m : Fin n → M) (Z : Finset M) :=
  ¬ Function.Injective m ∨ 3 ≤ (univ.filter fun i => m i ∈ Z).card

def fiveOld (m : Fin n → M) (Z : Finset M) :=
  5 ≤ (univ.filter fun i => m i ∈ Z).card

theorem main_cover {m : α → Fin n → M} {Z : Finset M} {t : Fin n → ℤ}
    (ht : Function.Injective t) (hd : ∀ x ∈ T, mainDefect (m x) Z)
    (pair : ∀ u v, t u ≠ t v → ∀ S ⊆ T,
      (∀ x ∈ S, m x u = m x v) → S.card ≤ B)
    (old : ∀ u, t u ≠ 0 → ∀ S ⊆ T, Fixed S (fun x => m x u) → S.card ≤ B) :
    T.card ≤ (n*n+n*Z.card)*B := by
  let A := ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).disjSum
    ((univ : Finset (Fin n)) ×ˢ Z)
  let P : (Fin n × Fin n) ⊕ (Fin n × M) → α → Prop :=
    Sum.elim (fun a x => a.1 ≠ a.2 ∧ m x a.1 = m x a.2)
      (fun a x => t a.1 ≠ 0 ∧ m x a.1 = a.2)
  have he : A.card = n*n+n*Z.card := by simp [A]
  rw [← he]
  refine cover_count A P ?_ ?_
  · intro x hx
    rcases hd _ hx with h|h
    · unfold Function.Injective at h
      push Not at h
      obtain ⟨u,v,hm,hu⟩ := h
      exact ⟨.inl (u,v),by simp [A],hu,hm⟩
    obtain ⟨u,hu,he⟩ := choose_one h ht
    exact ⟨.inr (u,m x u),by simp [A,(mem_filter.mp hu).2],he,rfl⟩
  rintro (⟨u,v⟩|⟨u,d⟩) _ S hs ⟨x,hx⟩ hp
  · exact pair u v (ht.ne (hp x hx).1) S hs (fun _ hy => (hp _ hy).2)
  · apply old u (hp x hx).1 S hs
    exact fun y hy z hz => Eq.trans (hp _ hy).2 (hp _ hz).2.symm

theorem five_cover {m : α → Fin n → M} {Z : Finset M}
    (hd : ∀ x ∈ T, fiveOld (m x) Z)
    (fix : ∀ f : Fin 5 → Fin n, StrictMono f → ∀ S ⊆ T,
      (∀ i, Fixed S (fun x => m x (f i))) → S.card ≤ B) :
    T.card ≤ (n*Z.card)^5 * B := by
  let A := Fintype.piFinset (fun _ : Fin 5 => (univ : Finset (Fin n)) ×ˢ Z)
  let P (a : Fin 5 → Fin n × M) (x : α) :=
    StrictMono (fun i => (a i).1) ∧ ∀ i, m x (a i).1 = (a i).2
  have he : A.card = (n*Z.card)^5 := by simp [A,Fintype.card_piFinset]
  rw [← he]
  refine cover_count A P ?_ ?_
  · intro x hx
    obtain ⟨f,hf,hm⟩ := choose_sites (hd x hx)
    refine ⟨fun i => (f i,m x (f i)),Fintype.mem_piFinset.mpr ?_,hf,fun _ => rfl⟩
    exact fun i => mem_product.mpr ⟨mem_univ _,(mem_filter.mp (hm i)).2⟩
  rintro a _ S hs ⟨x,hx⟩ hp
  apply fix _ (hp _ hx).1 _ hs
  exact fun i y hy z hz => Eq.trans ((hp _ hy).2 i) ((hp _ hz).2 i).symm

end
end Erdos1183.Near.Schedule
