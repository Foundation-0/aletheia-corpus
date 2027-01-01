import Erdos1183.TerminalFlavor

/-! Polynomial row menus. Every row with a successful translate
has its true first point in the deterministic envelope. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {Ω β : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {A S Y : Finset ℕ} {P : World} {v : RunRow} {n i l q M j : ℕ}

theorem Anchor.Collar.inside (h : Anchor.Collar P S A n l) : A ⊆ S := by
  intro x hx
  simpa using (h x hx 0 (Nat.zero_le _)).1

theorem Anchor.Guarded.restrict {u t : ℕ} (h : Anchor.Guarded P S Y l u) (ht : t ≤ u) :
    Anchor.Guarded P S Y l t :=
  ⟨fun r hl hu => h.cap r hl (hu.trans ht),fun r hl hu => h.few r hl (hu.trans ht)⟩

theorem FixedAnchor.quote (h : ∀ a : FixedAnchor P S i,
    μ.P {ω | ω ∈ E ∧ a.sites ⊆ X ω} ≤ a.price) (ha : A ⊆ S) :
    AnchorQuote μ E X P S A i q 32 := by
  intro n d t x hx
  let a : FixedAnchor P S i := ⟨n,d,t,q,x,{hx with support := fun j r hr => ha (hx.support j r hr)}⟩
  refine (μ.P_mono ?_).trans (h a)
  rintro ω ⟨hω,hx⟩
  refine ⟨hω,?_⟩
  intro y hy
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
  exact hx j r (mem_range.mp hr)

theorem Anchor.noCrowd.shorten {G : ℤ → β} {b t : ℕ} (h : Anchor.noCrowd G v t b Y)
    (hm : M ≤ t) : Anchor.noCrowd G v M b Y := by
  intro i hi z
  refine (card_le_card ?_).trans (h i hi z)
  intro j hj
  obtain ⟨hj,hx,he⟩ := Anchor.mem_class.mp hj
  exact Anchor.mem_class.mpr ⟨hj.trans hm,hx,he⟩

def namedRows (A : Finset ℕ) (n : ℕ) :=
  let R := range (n^2+1)
  ((A ×ˢ R) ×ˢ (R ×ˢ R)).image fun p =>
    (⟨p.1.1-p.1.2,p.2.1,p.2.2⟩ : RunRow)

theorem namedRows.card (A : Finset ℕ) (n : ℕ) :
    (namedRows A n).card ≤ A.card*(n^2+1)^3 := by
  unfold namedRows
  refine card_image_le.trans_eq ?_
  simp only [card_product,card_range]
  ring

theorem namedRows.mem (hs : Y ⊆ A) (hj : j ≤ n^2) (hv : v.sites j ⊆ Y)
    (hd : v.step ≤ n^2) (hg : v.gaps ≤ n^2) : v ∈ namedRows A n := by
  refine mem_image.mpr ⟨((v.base+j,j),v.step,v.gaps),?_,?_⟩
  · exact mem_product.mpr ⟨mem_product.mpr ⟨hs (Anchor.first_mem hv),
      mem_range.mpr (Nat.lt_succ_of_le hj)⟩,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hd),mem_range.mpr (Nat.lt_succ_of_le hg)⟩⟩
  simp

theorem Anchor.Field.crowds (h : Anchor.Field P S A n l (idx n+3))
    (hi : l ≤ i) (hu : i ≤ idx n+3) (hm : Time.pad i ≤ n^2)
    (hp : Anchor.Ready P i 32) (hQ : AnchorQuote μ E X P S A i q 32)
    (hq : q ≤ 2^(4*i)) (ha : ∀ ω ∈ E, X ω ⊆ A)
    (hg : ∀ ω ∈ E, Anchor.Guarded P S (X ω) l (idx n+3)) :
    Costs μ E q ((namedRows A n).card*((n^2+1)*A.card)) (fun ω => Crowds P l i n (X ω)) := by
  let accepts (v : RunRow) :=
    0 < v.gaps ∧ v.gaps ≤ n^2 ∧ v.step ≤ n^2 ∧ P.book.Band i v.step
  let test (v : RunRow) (ω : Ω) :=
    accepts v → Anchor.noCrowd (Anchor.fair P l) v v.step (Anchor.quota i v) (X ω)
  have hh : ∀ v ∈ namedRows A n, Costs μ E q ((n^2+1)*A.card) (test v) := by
    intro v _
    by_cases hv : accepts v
    · obtain ⟨_,hj,hd,hb⟩ := hv
      have hstep : Anchor.Step P n l (idx n+3) i v.step :=
        ⟨hi,hu,hb,(Nat.mul_le_mul hm hd).trans_eq (show n^2*n^2=n^4 by ring)⟩
      exact ((h.crowd_price hstep le_rfl hp hQ hq ha hg).raise
        (Nat.mul_le_mul_right A.card (Nat.add_le_add_right hj 1))).imply (fun _ _ hz _ => hz)
    exact no_cost (fun _ _ hv' => (hv hv').elim)
  refine (Costs.all _ test hh).imply ?_
  intro ω hω ht v h0 hj hd hb t ht' z
  by_contra! hc
  obtain ⟨j,hj'⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  obtain ⟨hM,hx,_⟩ := Anchor.mem_class.mp hj'
  exact hc.not_ge (ht v (namedRows.mem (ha _ hω) (hM.trans hd) hx hd hj)
    ⟨h0,hj,hd,hb⟩ t ht' z)

end
end Erdos1183.Terminal.Run
