import Erdos1183.TerminalOmission

/-! A bounded overlap theorem. After p+1 incomparable omissions,
half the surviving distinguished movers have to be close to those
omissions. Fix all giant statuses in a two-step neighbourhood,
then p+1 more omissions are impossible. -/

namespace Erdos1183.Terminal.Giant.Window
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {t u q h p g n B : ℕ}
variable {I H : ℕ → Finset α} {A D G O W : Finset α} {F : Finset ℕ}

theorem Sample.crowded {I H : Finset α}
    (hs : V.Sample G h p t I H) (hd : O ⊆ G) (hc : p < O.card) (ha : Anti O)
    (ht : O ⊆ V.active t) : h ≤ (H ∩ V.around O).card := by
  by_contra! hsmall
  have hh := card_sdiff_add_card_inter H (V.around O)
  have hn := hs.many
  refine hc.not_ge (hs.opposite (H \ V.around O) sdiff_subset (by omega) O hd ha ?_)
  intro x y hx hy hc
  exact (mem_sdiff.mp hx).2 (neighbor ht hy (hs.active (mem_sdiff.mp hx).1) hc)

theorem Sample.block {I H : Finset α}
    (hs : V.Sample G h p t I H) (hd : O ⊆ G) (hc : p < O.card) (ha : Anti O)
    (ht : O ⊆ V.active t)
    (hd' : D ⊆ G \ (G ∩ V.around (V.around O))) (hc' : p < D.card)
    (ha' : Anti D) (ht' : D ⊆ V.active t) : False := by
  have hsub : D ⊆ G := hd'.trans sdiff_subset
  refine hc'.not_ge (hs.opposite (H ∩ V.around O) inter_subset_left
    (hs.crowded hd hc ha ht) D hsub ha' ?_)
  intro x y hx hy hxy
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  exact (mem_sdiff.mp (hd' hy)).2 (mem_inter.mpr ⟨hsub hy,mem_biUnion.mpr
    ⟨x,hx',together (hs.active hx) (ht' hy) hxy.symm⟩⟩)

omit [PartialOrder α] [Fintype α] in
theorem Omits.fixed (ho : Omits I G F) (hw : ∀ t ∈ F, W ∩ I t = A) :
    Omits I (G \ W) F := by
  intro t ht u hu htu
  obtain ⟨x,hx,h1,h2⟩ := ho t ht u hu htu
  refine ⟨x,mem_sdiff.mpr ⟨hx,?_⟩,h1,h2⟩
  intro hx'
  have hh := mem_inter.mpr ⟨hx',h1⟩
  rw [hw t ht,← hw u hu] at hh
  exact h2 (mem_inter.mp hh).2

def pool (p q : ℕ) := (p+1)*(2*q)*(2*q)
def treeCost (g p q : ℕ) :=
  (q+1)^(p+1) * (menuCost g p (pool p q) * (q+1)^(p+1))

theorem overlap (hb : V.Bound q) (hg : 0 < g)
    (hW : pool p q ≤ 2^g) (hK : pool p q*(2*q)*2 < 2^g)
    (hs : ∀ t ∈ F, V.Sample G h p t (I t) (H t)) (ho : Omits I G F) :
    F.card ≤ treeCost g p q := by
  by_contra! hc
  have hp : 0 < menuCost g p (pool p q) * (q+1)^(p+1) := by
    unfold menuCost
    positivity
  obtain ⟨F₁,h₁,hh,O,hoG,hoc,hoa,hot⟩ :=
    omission V hb hp hs Subset.rfl ho hc
  let W := G ∩ V.around (V.around O)
  have hW' : W.card ≤ pool p q := by
    refine (card_le_card (show W ⊆ V.around (V.around O) from inter_subset_right)).trans
      ((hb.around_size _).trans ?_)
    rw [pool,← hoc]
    exact Nat.mul_le_mul_right _ (hb.around_size _)
  have hF : ∀ J ∈ F₁.image I, V.Seen G h p J := by
    intro J hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact ⟨t,H t,hs t (h₁ ht)⟩
  have hM := menu hb hg (hW'.trans hW)
    ((Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right (2*q) hW')).trans_lt hK)
    inter_subset_left hF
  have hle : (traces (F₁.image I) W).card ≤ menuCost g p (pool p q) :=
    hM.trans (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hW') 1))
  let B A := F₁.filter fun t => W ∩ I t = A
  have hcover : ∀ t ∈ F₁, ∃ A ∈ traces (F₁.image I) W, t ∈ B A :=
    fun t ht => ⟨W ∩ I t,mem_traces.mpr ⟨I t,mem_image_of_mem I ht,rfl⟩,
      mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨A,_,_,he⟩ := large_branch _ _ B (card_pos.mp (hp.trans hh)) hcover
  have hlarge : (q+1)^(p+1) * 1 < (B A).card := by
    rw [mul_one]
    by_contra! hsmall
    exact hh.not_ge (he.trans (Nat.mul_le_mul hle hsmall))
  have hb₁ : B A ⊆ F₁ := filter_subset _ _
  have hb₂ := hb₁.trans h₁
  have hf : Omits I G (B A) := fun _ ht _ hu => ho _ (hb₂ ht) _ (hb₂ hu)
  have hf' : Omits I (G \ W) (B A) :=
    hf.fixed (A := A) fun _ ht => (mem_filter.mp ht).2
  obtain ⟨F₂,h₂,hh₂,D,hd,hdc,hda,hdt⟩ := omission V hb (Nat.succ_pos 0)
    (fun _ ht => hs _ (hb₂ ht)) sdiff_subset hf' hlarge
  obtain ⟨t,ht⟩ := card_pos.mp ((Nat.succ_pos 0).trans hh₂)
  have ht₁ := hb₁ (h₂ ht)
  exact (hs t (h₁ ht₁)).block hoG (by omega) hoa (hot t ht₁)
    hd (by omega) hda (hdt t ht)

end Erdos1183.Terminal.Giant.Window
