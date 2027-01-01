import Erdos1183.TerminalGiantMask

/-! Turn first missing giants into an antichain. Every selected
giant is active on the surviving times, which suffices for a
bounded endpoint pool without recording ancestor times. -/

namespace Erdos1183.Terminal.Giant.Window
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {x y : α} {t u q h p g n B : ℕ}
variable {I H : ℕ → Finset α} {A D G O : Finset α} {F : Finset ℕ}

def Omits (I : ℕ → Finset α) (D : Finset α) (F : Finset ℕ) :=
  ∀ t ∈ F, ∀ u ∈ F, t < u → ∃ x ∈ D, x ∈ I t ∧ x ∉ I u

def First (I : ℕ → Finset α) (D : Finset α) (t u : ℕ) (x : α) :=
  Minimal (· ∈ D ∩ (I t \ I u)) x

noncomputable def unrelated (D : Finset α) (x : α) := D.filter fun y => ¬(y ≤ x ∨ x ≤ y)

omit [Fintype α] in
theorem Omits.fresh (ho : Omits I D F) (hi : ∀ u ∈ F, IsIdeal (I u))
    (ht : IsIdeal (I t)) (hx : ∀ u ∈ F, First I D t u x) :
    Omits I (unrelated D x) F := by
  intro s hs u hu hsu
  obtain ⟨y,hy,hy₁,hy₂⟩ := ho s hs u hu hsu
  have ha : ¬x ≤ y := fun h =>
    (mem_sdiff.mp (mem_inter.mp (hx s hs).1).2).2 (hi s hs h hy₁)
  have hb : ¬y ≤ x := by
    intro h
    have hxt := (mem_sdiff.mp (mem_inter.mp (hx s hs).1).2).1
    exact ha ((hx u hu).2 (mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨ht h hxt,hy₂⟩⟩) h)
  exact ⟨y,mem_filter.mpr ⟨hy,not_or_intro hb ha⟩,hy₁,hy₂⟩

omit [Fintype α] in
theorem unrelated_insert (hd : O ⊆ unrelated D x) (ho : Anti O) :
    x ∉ O ∧ Anti (insert x O) := by
  refine ⟨fun h => (mem_filter.mp (hd h)).2 (Or.inl le_rfl),?_⟩
  intro y z hy' hz' hyz
  rcases mem_insert.mp hy' with rfl | hy
  · rcases mem_insert.mp hz' with rfl | hz
    · rfl
    · exact ((mem_filter.mp (hd hz)).2 (Or.inr hyz)).elim
  · rcases mem_insert.mp hz' with rfl | hz
    · exact ((mem_filter.mp (hd hy)).2 (Or.inl hyz)).elim
    · exact ho hy hz hyz

omit [Fintype α] in
theorem branch_price {a b q k : ℕ} (hk : 0 < k)
    (h : a ≤ q*b) (ha : (q+1)*k < a+1) : k < b := by
  by_contra! hn
  have := h.trans (Nat.mul_le_mul_left q hn)
  rw [Nat.add_mul,Nat.one_mul] at ha
  omega

theorem omission (V : Window α) (hb : V.Bound q) (hB : 0 < B)
    (hs : ∀ t ∈ F, V.Sample G h p t (I t) (H t)) (hd : D ⊆ G)
    (ho : Omits I D F) (hc : (q+1)^n * B < F.card) :
    ∃ F' ⊆ F, B < F'.card ∧ ∃ O ⊆ D, O.card = n ∧ Anti O ∧
      ∀ t ∈ F', O ⊆ V.active t := by
  induction n generalizing F D with
  | zero =>
    rw [pow_zero,one_mul] at hc
    exact ⟨F,Subset.rfl,hc,∅,empty_subset _,rfl,
      fun _ _ hx => (notMem_empty _ hx).elim,fun _ _ => empty_subset _⟩
  | succ n ih =>
    let k := (q+1)^n * B
    have hk : 0 < k := Nat.mul_pos (by positivity) hB
    rw [pow_succ',Nat.mul_assoc] at hc
    change (q+1)*k < F.card at hc
    obtain ⟨t,ht,hmin⟩ := exists_min_image F id (card_pos.mp (Nat.lt_of_le_of_lt (by omega) hc))
    have hm : ∀ u ∈ F.erase t, t < u :=
      fun u hu => lt_of_le_of_ne (hmin u (mem_erase.mp hu).2) (Ne.symm (mem_erase.mp hu).1)
    have he := card_erase_add_one ht
    have hn : (F.erase t).Nonempty := card_pos.mp (by
      have : k ≤ (q+1)*k := Nat.le_mul_of_pos_left k (Nat.succ_pos q)
      omega)
    let R (x : α) := (F.erase t).filter fun u => First I D t u x
    have hf : ∀ u ∈ F.erase t, ∃ x ∈ V.active t, u ∈ R x := by
      intro u hu
      have hu' := (mem_erase.mp hu).2
      obtain ⟨y,hy,h₁,h₂⟩ := ho t ht u hu' (hm u hu)
      obtain ⟨x,hx⟩ := exists_minimal
        (show (D ∩ (I t \ I u)).Nonempty from
          ⟨y,mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨h₁,h₂⟩⟩⟩)
      obtain ⟨hd',h₁,h₂⟩ := (mem_inter.trans (and_congr_right fun _ => mem_sdiff)).mp hx.1
      have h1 := (hs t ht).may x (hd hd') h₁
      have h2 := (hs u hu').must x (hd hd') h₂
      exact ⟨x,mem_active.mpr ⟨h1,(hm u hu).le.trans h2⟩,mem_filter.mpr ⟨hu,hx⟩⟩
    obtain ⟨x,hx,⟨w,hw⟩,hc'⟩ := large_branch _ _ R hn hf
    have hh := branch_price hk (hc'.trans (Nat.mul_le_mul_right _ (hb t))) (by omega)
    have hsub : R x ⊆ F := (filter_subset _ _).trans (erase_subset _ _)
    have hfirst : ∀ u ∈ R x, First I D t u x := fun _ hu => (mem_filter.mp hu).2
    have hxD := (mem_inter.mp (hfirst w hw).1).1
    have hs' : ∀ u ∈ R x, V.Sample G h p u (I u) (H u) := fun _ hu => hs _ (hsub hu)
    have ho' : Omits I D (R x) :=
      fun _ hs _ hu => ho _ (hsub hs) _ (hsub hu)
    obtain ⟨F',hf',hB',O,hO,hcO,haO,hsO⟩ := ih hs' ((filter_subset _ _).trans hd)
      (ho'.fresh (fun _ hu => (hs' _ hu).ideal) (hs t ht).ideal hfirst) hh
    obtain ⟨hnot,hanti⟩ := unrelated_insert hO haO
    refine ⟨F',hf'.trans hsub,hB',insert x O,
      insert_subset hxD (hO.trans (filter_subset _ _)),by rw [card_insert_of_notMem hnot,hcO],hanti,?_⟩
    intro u hu
    have hnot' := (mem_sdiff.mp (mem_inter.mp (hfirst u (hf' hu)).1).2).2
    have htu := hm u (mem_filter.mp (hf' hu)).1
    exact insert_subset (mem_active.mpr ⟨(mem_active.mp hx).1.trans htu.le,
      (hs' u (hf' hu)).must x (hd hxD) hnot'⟩) (hsO u hu)

end Erdos1183.Terminal.Giant.Window
