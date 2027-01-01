import Erdos1183.TreeFoot

/-! Quantitative disjoint extraction from sets of child query keys.
All counts are time unions. Child lengths may be unevenly concentrated. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {ι β γ J : Type*} [DecidableEq β] [DecidableEq γ]
    {G : Finset ι} {F : ι → Finset β} {T : ι → Finset ℕ}
    {L B M K : ℕ}

theorem largest_separated (G : Finset ι) (F : ι → Finset β) :
    ∃ P ⊆ G, (P : Set ι).PairwiseDisjoint F ∧
      ∀ i ∈ G, i ∈ P ∨ ∃ j ∈ P, ¬Disjoint (F i) (F j) := by
  let S := G.powerset.filter fun P : Finset ι => (P : Set ι).PairwiseDisjoint F
  have hne : S.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨P,hp,hmax⟩ := S.exists_max_image Finset.card hne
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  have hs := mem_powerset.mp hp
  refine ⟨P,hs,hd,?_⟩
  intro i hi
  by_cases hm : i ∈ P
  · exact Or.inl hm
  right
  by_contra hn
  have hin : insert i P ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hs),?_⟩
    rw [coe_insert]
    exact hd.insert (fun j hj _ => by_contra fun hh => hn ⟨j,hj,hh⟩)
  have := hmax _ hin
  rw [card_insert_of_notMem hm] at this
  omega

theorem union_cost (G : Finset ι) (F : ι → Finset β)
    (hF : ∀ i ∈ G, (F i).card ≤ L) : (G.biUnion F).card ≤ G.card*L := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ G, L := sum_le_sum hF
    _ = _ := by simp

/-- The upper bound B charges a key by all times of all children touching it. -/
theorem extract (hN : ∀ i ∈ G, (F i).Nonempty) (hL : ∀ i ∈ G, (F i).card ≤ L)
    (hB : ∀ b, (contact G T F b).card ≤ B) :
    ∃ P ⊆ G, (P : Set ι).PairwiseDisjoint F ∧
      (G.biUnion T).card ≤ P.card * L * B := by
  obtain ⟨P,hp,hd,hm⟩ := largest_separated G F
  have hh : G.biUnion T ⊆ (P.biUnion F).biUnion (contact G T F) := by
    intro t ht
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
    obtain ⟨b,hb,hb'⟩ : ∃ b ∈ F i, b ∈ P.biUnion F := by
      rcases hm i hi with he|⟨j,hj,he⟩
      · obtain ⟨b,hb⟩ := hN i hi
        exact ⟨b,hb,mem_biUnion.mpr ⟨i,he,hb⟩⟩
      · obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp he
        exact ⟨b,hb,mem_biUnion.mpr ⟨j,hj,hb'⟩⟩
    exact mem_biUnion.mpr ⟨b,hb',mem_contact.mpr ⟨i,hi,hb,ht⟩⟩
  refine ⟨P,hp,hd,(card_le_card hh).trans ?_⟩
  exact (union_cost _ _ (fun b _ => hB b)).trans
    (Nat.mul_le_mul_right _ (union_cost _ _ (fun i hi => hL i (hp hi))))

def project (Y : Finset J) (key : J → β → γ) (F : ι → Finset β) (i : ι) :=
  Y.biUnion fun j => (F i).image (key j)

variable {Y : Finset J} {key : J → β → γ} {R : Finset β}

omit [DecidableEq β] in
theorem project_nonempty (hy : Y.Nonempty) (key : J → β → γ)
    {i : ι} (hi : (F i).Nonempty) : (project Y key F i).Nonempty := by
  obtain ⟨j,hj⟩ := hy
  obtain ⟨x,hx⟩ := hi
  exact ⟨_,mem_biUnion.mpr ⟨j,hj,mem_image_of_mem (key j) hx⟩⟩

omit [DecidableEq β] in
theorem project_card (Y : Finset J) (key : J → β → γ) (F : ι → Finset β) (i : ι) :
    (project Y key F i).card ≤ Y.card * (F i).card :=
  union_cost _ _ (fun _ _ => card_image_le)

theorem project_contact (hR : ∀ i ∈ G, F i ⊆ R) (hB : ∀ b, (contact G T F b).card ≤ B)
    (hK : ∀ j ∈ Y, ∀ a, (R.filter fun b => key j b = a).card ≤ K) (a : γ) :
    (contact G T (project Y key F) a).card ≤ Y.card * K * B := by
  let Z := Y.biUnion fun j => R.filter fun b => key j b = a
  have hz : Z.card ≤ Y.card * K := union_cost _ _ (fun j hj => hK _ hj a)
  have hs : contact G T (project Y key F) a ⊆ Z.biUnion (contact G T F) := by
    intro t ht
    obtain ⟨i,hi,ha,ht⟩ := mem_contact.mp ht
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
    obtain ⟨b,hb,he⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨b,mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hR i hi hb,he⟩⟩,
      mem_contact.mpr ⟨i,hi,hb,ht⟩⟩
  exact (card_le_card hs).trans ((union_cost _ _ (fun b _ => hB b)).trans
    (Nat.mul_le_mul_right _ hz))

theorem extract_projected (hy : Y.Nonempty) (hN : ∀ i ∈ G, (F i).Nonempty)
    (hR : ∀ i ∈ G, F i ⊆ R) (hB : ∀ b, (contact G T F b).card ≤ B)
    (hK : ∀ j ∈ Y, ∀ a, (R.filter fun b => key j b = a).card ≤ K)
    (hL : ∀ i ∈ G, (project Y key F i).card ≤ L) :
    ∃ P ⊆ G, (P : Set ι).PairwiseDisjoint (project Y key F) ∧
      (G.biUnion T).card ≤ P.card * L * (Y.card * K * B) :=
  extract (fun i hi => project_nonempty hy key (hN i hi)) hL (project_contact hR hB hK)



open Nest

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {n b m A U Q : ℕ} {E : Finset ℕ} {G' : Finset Tile}
    {tag : J → ℕ → γ}

/-- The exact primitive-extraction implication on arbitrary fine tiles.
Only the per-location projected multiplicity and the actual child footprint
sizes are needed from the application. -/
theorem Nest.Rows.extract_tiles (r : Rows)
    (hk : b+n ≤ r.N) (hn : 4 ≤ n) (hr : Fintype.card α+1 ≤ r.D 0)
    (hA : ∀ i < n, A+U ≤ 2*r.cells b i) (hm : ∀ i < n, m ≤ 2*r.cells b i)
    (hwt : ∀ x, 0 < wt x) (ha : Cap α A) (hw : ∀ T ∈ G', T.Whole α)
    (hc : ∀ T ∈ G', T.Clean α) (hU : ∀ T ∈ G', T.D ≤ U) (hl : U ≤ m)
    (hact : ∀ t ≤ Fintype.card α, t ∉ E → (traces (busy α m t)).card ^ (8*16384) ≤ 2^n)
    (hQ : 4*(r.D 0 : ℝ) ≤ Q * gainBase^n)
    (hy : Y.Nonempty)
    (hK : ∀ j ∈ Y, ∀ a, ((range (weight wt univ+1)).filter fun z => tag j z = a).card ≤ K)
    (hL : ∀ T ∈ G', (project Y tag (fun T => T.foot wt) T).card ≤ L) :
    ∃ P ⊆ G', (P : Set Tile).PairwiseDisjoint (project Y tag (fun T => T.foot wt)) ∧
      (timesOf G').card ≤ P.card * L * (Y.card * K * (E.card + Q)) :=
  extract_projected hy (fun T _ => T.foot_nonempty wt) (fun T ht => (hc T ht).foot_inside wt)
    (r.foot_bound hk hn hr hA hm hwt ha hw hc hU hl hact hQ) hK hL

end Erdos1183.Tree

