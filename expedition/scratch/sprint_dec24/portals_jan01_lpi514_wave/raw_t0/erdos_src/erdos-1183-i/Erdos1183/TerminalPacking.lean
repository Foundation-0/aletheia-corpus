import Erdos1183.TerminalNear

/-! Selecting k² separated sums from two independent lists.
The unweighted support guard is needed only for k by k products. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset
open scoped Classical

variable {D : Neighbourhood} {X Y U V S : Finset ℕ} {k P a : ℕ}

def Packing (D : Neighbourhood) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (x : ℤ)-y ∈ D.sets 2 → x = y

def Joint (D : Neighbourhood) (U V : Finset ℕ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, ∀ u' ∈ U, ∀ v' ∈ V,
    ((u : ℤ)+v)-(u'+v') ∈ D.sets 1 → u = u' ∧ v = v'

def Guard (D : Neighbourhood) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a U V, (U : Finset ℕ).card = k → (V : Finset ℕ).card = k →
    D.Joint U V → (∀ u ∈ U, ∀ v ∈ V, a+u+v ∈ S) → False

theorem Packing.sub (h : D.Packing X) (hu : U ⊆ X) : D.Packing U :=
  fun _ hx _ hy => h _ (hu hx) _ (hu hy)

theorem Joint.sub (h : D.Joint X Y) (hu : U ⊆ X) (hv : V ⊆ Y) : D.Joint U V :=
  fun _ hx _ hy _ hx' _ hy' => h _ (hu hx) _ (hv hy) _ (hu hx') _ (hv hy')

theorem Joint.insert {v : ℕ} (h : D.Joint U V) (hu : D.Packing U)
    (hn : ∀ x ∈ U, ∀ y ∈ U, ∀ w ∈ V, ((x : ℤ)+v)-(y+w) ∉ D.sets 1) :
    D.Joint U (insert v V) := by
  intro x hx z hz y hy w hw hh
  rcases mem_insert.mp hz with rfl | hz <;> rcases mem_insert.mp hw with h1 | hw
  · subst w
    rw [add_sub_add_right_eq_sub] at hh
    exact ⟨hu _ hx _ hy (D.mono (by decide : 1 ≤ 2) hh),rfl⟩
  · exact (hn x hx y hy w hw hh).elim
  · subst w
    exact (hn y hy x hx z hz (by rw [← neg_sub]; exact D.neg hh)).elim
  · exact h _ hx _ hz _ hy _ hw hh

theorem Packing.choose (hu : D.Packing U) (hy : D.Packing Y) (hk : U.card = k)
    (hY : k*k*k ≤ Y.card) : ∃ V ⊆ Y, V.card = k ∧ D.Joint U V := by
  let L := Y.powerset.filter (D.Joint U)
  have hne : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ _ _ hm => (notMem_empty _ hm).elim⟩⟩
  obtain ⟨V,hv,hm⟩ := exists_max_image L Finset.card hne
  obtain ⟨hsub,hj⟩ := mem_filter.mp hv
  have hvy := mem_powerset.mp hsub
  by_cases hc : k ≤ V.card
  · obtain ⟨W,hw,hc⟩ := exists_subset_card_eq hc
    exact ⟨W,hw.trans hvy,hc,hj.sub Subset.rfl hw⟩
  have hpos : 0 < k := Nat.pos_of_ne_zero (fun h => hc (by omega))
  obtain ⟨x,hx⟩ := card_pos.mp (hk.symm ▸ hpos)
  have hcov : ∀ v ∈ Y, ∃ p ∈ U ×ˢ U ×ˢ V,
      ((p.1 : ℤ)+v)-(p.2.1+p.2.2) ∈ D.sets 1 := by
    intro v hv
    by_cases hvm : v ∈ V
    · refine ⟨(x,x,v),mem_product.mpr ⟨hx,mem_product.mpr ⟨hx,hvm⟩⟩,?_⟩
      simpa using D.zero 1
    by_contra! hf
    have hn : ∀ a ∈ U, ∀ b ∈ U, ∀ w ∈ V, ((a : ℤ)+v)-(b+w) ∉ D.sets 1 :=
      fun a ha b hb w hw => hf (a,b,w) (mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hw⟩⟩)
    have hi : insert v V ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hvy),hj.insert hu hn⟩
    have := hm _ hi
    rw [card_insert_of_notMem hvm] at this
    omega
  choose! f hf hmem using hcov
  have hle : Y.card ≤ (U ×ˢ U ×ˢ V).card := by
    apply card_le_card_of_injOn f hf
    intro v hv w hw he
    have h1 := hmem v hv
    rw [he] at h1
    have h2 := D.add h1 (D.neg (hmem w hw))
    exact hy _ hv _ hw (by convert h2 using 1; ring)
  rw [card_product,card_product,hk,← Nat.mul_assoc] at hle
  have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hc) (Nat.mul_pos hpos hpos)
  omega

theorem Guard.no_product (h : D.Guard S k) (hk : 0 < k)
    (hx : D.Packing X) (hy : D.Packing Y) (hX : k*k*k ≤ X.card) (hY : k*k*k ≤ Y.card)
    (hs : ∀ x ∈ X, ∀ y ∈ Y, a+x+y ∈ S) : False := by
  have hle : k ≤ k*k*k :=
    (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_mul_of_pos_right _ hk)
  obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq (hle.trans hX)
  obtain ⟨V,hv,hv',hj⟩ := (hx.sub hu).choose hy hu' hY
  exact h a U V hu' hv' hj (fun _ hm _ hn => hs _ (hu hm) _ (hv hn))

end Erdos1183.Terminal.Neighbourhood
