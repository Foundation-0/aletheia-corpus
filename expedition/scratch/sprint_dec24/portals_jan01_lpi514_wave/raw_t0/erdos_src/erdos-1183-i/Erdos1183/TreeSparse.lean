import Erdos1183.TreeClockPacket

/-! A large set of bad horizontal starts gives a predetermined
list of disjoint full-key requests. Vertically repeated labels do
not cost any extra probability assumption. -/

namespace Erdos1183.Tree.Address
open Finset Word Growth Growth.Design Erdos1183.Tree.Dyadic Many
open scoped Classical BigOperators
noncomputable section

variable {r : Address} {U : Layout} {m e A D k : ℕ} {S I P : Finset ℕ}

def touched (r : Address) (P : Finset ℕ) := P.biUnion r.sample

def requests (r : Address) (U : Layout) (m e A k : ℕ) :=
  ((range r.n).powersetCard k).filter fun P : Finset ℕ =>
    (P : Set ℕ).PairwiseDisjoint (r.labels U m e) ∧ ∀ j ∈ P, A < (r.labels U m e j).card

theorem requests_count (r : Address) (U : Layout) (m e A k : ℕ) :
    (r.requests U m e A k).card ≤ r.n^k := by
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard,card_range]
  exact Nat.choose_le_pow _ _

theorem request_size (h : P ∈ r.requests U m e A k) :
    r.touched P ⊆ r.region ∧ A*k ≤ ((r.touched P).image fun y : ℕ => U.W m e y).card := by
  obtain ⟨hp,hs,hh⟩ := mem_filter.mp h
  obtain ⟨hi,hc⟩ := mem_powersetCard.mp hp
  constructor
  · exact biUnion_subset_iff_forall_subset.mpr fun _ hy => sample_inside (mem_range.mp (hi hy))
  rw [touched,biUnion_image]
  change A*k ≤ (P.biUnion (r.labels U m e)).card
  rw [card_biUnion hs]
  exact le_trans (show A*k = ∑ _ ∈ P, A by rw [sum_const,Nat.nsmul_eq_mul,hc,mul_comm]).le
    (sum_le_sum fun _ hj => (hh _ hj).le)

def WindowLoad (r : Address) (U : Layout) (m e D : ℕ) :=
  ∀ t ∈ r.shifts, Loads (fun j : ℕ => U.W m e j) (interval (r.x+t) r.n) D

theorem extract_count (hl : r.WindowLoad U m e D)
    (hi : I ⊆ range r.n) (ha : ∀ j ∈ I, A < (r.labels U m e j).card) :
    ∃ P ⊆ I, (P : Set ℕ).PairwiseDisjoint (r.labels U m e) ∧
      I.card ≤ P.card*r.shifts.card*(r.shifts.card*D) := by
  obtain ⟨P,hp,hs,hc⟩ := Tree.extract (G := I) (F := r.labels U m e)
    (T := fun i => {i}) (L := r.shifts.card) (B := r.shifts.card*D)
    (fun j hj => card_pos.mp ((Nat.zero_le _).trans_lt (ha j hj)))
    (fun _ _ => card_image_le.trans card_image_le) (by
      intro b
      let X := fun t => ((interval (r.x+t) r.n).filter fun j : ℕ => U.W m e j = b).image
        fun z => z-(r.x+t)
      have hx : contact I (fun i => {i}) (r.labels U m e) b ⊆ r.shifts.biUnion X := by
        intro i hh
        obtain ⟨j,hj,hb,he⟩ := mem_contact.mp hh
        obtain rfl := mem_singleton.mp he
        obtain ⟨z,hz,hb⟩ := mem_image.mp hb
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
        exact mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨r.x+t+i,mem_filter.mpr
          ⟨mem_image.mpr ⟨_,hi hj,rfl⟩,hb⟩,by omega⟩⟩
      exact (card_le_card hx).trans (union_cost _ X (fun _ ht =>
        card_image_le.trans (hl _ ht b))))
  exact ⟨P,hp,hs,by simpa using hc⟩

theorem request_exists (hl : r.WindowLoad U m e D)
    (hk : (k*r.shifts.card*(r.shifts.card*D))^12 < r.n) (hh : ¬ r.Sparse U m e S A) :
    ∃ P ∈ r.requests U m e A k, r.touched P ⊆ S := by
  let I := r.violations U m e S A
  have hn : r.n ≤ I.card^12 := le_of_not_gt hh
  obtain ⟨P,hp,hs,hc⟩ := extract_count (A := A) hl (filter_subset _ _ : I ⊆ _)
    (fun j hj => (mem_filter.mp hj).2.2)
  have ht : k ≤ P.card := by
    by_contra! hb
    exact hk.not_ge (hn.trans (Nat.pow_le_pow_left (hc.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb.le))) _))
  obtain ⟨T,hT,hk'⟩ := exists_subset_card_eq ht
  have hx : T ⊆ I := hT.trans hp
  refine ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hx.trans (filter_subset _ _),hk'⟩,
    hs.subset hT,fun j hj => (mem_filter.mp (hx hj)).2.2⟩,?_⟩
  exact biUnion_subset_iff_forall_subset.mpr fun _ hj => (mem_filter.mp (hx hj)).2.1

end
end Erdos1183.Tree.Address

