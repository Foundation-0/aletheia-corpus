import Erdos1183.TerminalCleanGrid

/-! Independent rank choices above a common ideal. The generating
ideals need only be disjoint after subtracting the common base. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α τ : Type*} [PartialOrder α] [DecidableEq α]
variable {wt : α → ℕ} {B I J : Finset α} {K b a : ℕ} {U V S : Finset ℕ}

structure Factor (wt : α → ℕ) (B I : Finset α) (b : ℕ) (U : Finset ℕ) : Prop where
  zero : 0 ∈ U
  size : U.card = b+1
  hit : ∀ z ∈ U, ∃ X ⊆ I \ B, IsIdeal (B ∪ X) ∧ weight wt X = z

theorem factor_exists (hw : ∀ x, 0 < wt x) (hb : IsIdeal B) (hi : IsIdeal I)
    (hbig : b ≤ (I \ B).card) : ∃ U, Factor wt B I b U := by
  induction b generalizing I with
  | zero =>
    refine ⟨{0},⟨mem_singleton_self _,card_singleton _,?_⟩⟩
    intro z hz
    exact ⟨∅,empty_subset _,by simpa using hb,by simp [weight,mem_singleton.mp hz]⟩
  | succ b ih =>
    obtain ⟨x,hx,he⟩ := erase_candidate hi hb (card_pos.mp (by omega))
    have hdiff : I.erase x \ B = (I \ B).erase x := by
      ext y
      simp only [mem_sdiff,mem_erase,and_assoc]
    have hsize : b ≤ (I.erase x \ B).card := by
      rw [hdiff,card_erase_of_mem hx]
      omega
    obtain ⟨U,hU⟩ := ih he hsize
    let v := weight wt (I \ B)
    have hsub : I.erase x \ B ⊆ I \ B := by rw [hdiff]; exact erase_subset _ _
    have hnot : v ∉ U := by
      intro hm
      obtain ⟨X,hX,-,heq⟩ := hU.hit _ hm
      have hx' : x ∉ X := fun hx' => (mem_erase.mp (mem_sdiff.mp (hX hx')).1).1 rfl
      exact (weight_strict wt hw (hX.trans hsub) ⟨x,hx,hx'⟩).ne heq
    refine ⟨insert v U,⟨mem_insert_of_mem hU.zero,by rw [card_insert_of_notMem hnot,hU.size],?_⟩⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hm
    · have hbase : B ∪ (I \ B) = B ∪ I := by ext; simp
      exact ⟨_,Subset.refl _,by rw [hbase]; exact hb.union hi,rfl⟩
    · obtain ⟨X,hX,hj,heq⟩ := hU.hit _ hm
      exact ⟨X,hX.trans hsub,hj,heq⟩

theorem Factor.positive (h : Factor wt B I b U) (hb : 0 < b) : ∃ z ∈ U, 0 < z := by
  by_contra! hn
  have hu : U ⊆ {0} := fun z hz => mem_singleton.mpr (Nat.eq_zero_of_le_zero (hn z hz))
  have := card_le_card hu
  rw [h.size,card_singleton] at this
  omega

theorem Factor.square (hU : Factor wt B I b U) (hV : Factor wt B J b V)
    (hd : Disjoint (I \ B) (J \ B)) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S) :
    ∀ u ∈ U, ∀ v ∈ V, (a+weight wt B)+u+v ∈ S := by
  intro u hu v hv
  obtain ⟨X,hx,hi,rfl⟩ := hU.hit u hu
  obtain ⟨Y,hy,hj,rfl⟩ := hV.hit v hv
  have he : IsIdeal (B ∪ X ∪ Y) := by
    have h := hi.union hj
    rwa [← union_assoc,union_right_comm B X B,union_idempotent] at h
  have hbx : Disjoint B X := disjoint_sdiff.mono_right hx
  have hby : Disjoint (B ∪ X) Y :=
    disjoint_union_left.mpr ⟨disjoint_sdiff.mono_right hy,hd.mono hx hy⟩
  have ht := hs _ he
  rwa [weight,sum_union hby,sum_union hbx,← Nat.add_assoc,← Nat.add_assoc] at ht

def RectangleFree (S : Finset ℕ) (K : ℕ) : Prop :=
  ∀ a U V, (U : Finset ℕ).card = K+1 → (V : Finset ℕ).card = K+1 →
    (∀ u ∈ U, ∀ v ∈ V, a+u+v ∈ S) → False

theorem RectangleFree.difference (hr : RectangleFree S K)
    (hw : ∀ x, 0 < wt x) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hi : IsIdeal I) (hj : IsIdeal J) (hle : I.card ≤ J.card) : (I \ J).card < K := by
  by_contra! hge
  let B := I ∩ J
  have h1 : I \ B = I \ J := by ext; simp [B]
  have h2 : J \ B = J \ I := by ext; simp [B]
  have hci := card_sdiff_add_card_eq_card (show B ⊆ I from inter_subset_left)
  have hcj := card_sdiff_add_card_eq_card (show B ⊆ J from inter_subset_right)
  rw [← h1] at hge
  obtain ⟨U,hU⟩ := factor_exists hw (hi.inter hj) hi hge
  obtain ⟨V,hV⟩ := factor_exists hw (hi.inter hj) hj (show K ≤ (J \ B).card by omega)
  have hd : Disjoint (I \ B) (J \ B) := by
    rw [h1,h2]
    exact sdiff_disjoint.mono_right sdiff_subset
  exact hr _ _ _ hU.size hV.size (hU.square hV hd hs)

variable {W : Finset τ} {F : τ → Finset α} {R : τ → Finset ℕ}

theorem independent_sum (hb : IsIdeal B)
    (hf : ∀ i ∈ W, Factor wt B (F i) b (R i))
    (hd : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (F i \ B) (F j \ B))
    (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S) :
    ∀ z ∈ sums R W, (a+weight wt B)+z ∈ S := by
  intro z hz
  obtain ⟨f,hf',rfl⟩ := mem_sums.mp hz
  choose! X hX hi hw using fun i h => (hf i h).hit _ (hf' i h)
  have hdis : Disjoint B (W.biUnion X) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨i,hm,hy⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp (hX i hm hy)).2 hx
  have htop : IsIdeal (B ∪ W.biUnion X) := by
    intro x y hxy hy
    rcases mem_union.mp hy with h | h
    · exact mem_union_left _ (hb hxy h)
    obtain ⟨i,hm,hY⟩ := mem_biUnion.mp h
    rcases mem_union.mp (hi i hm hxy (mem_union_right _ hY)) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hm,h⟩)
  have hpair : (W : Set τ).PairwiseDisjoint X :=
    fun i him j hjm hij => (hd _ him _ hjm hij).mono (hX i him) (hX j hjm)
  have hu := hs _ htop
  unfold weight at hw
  rw [weight,sum_union hdis,sum_biUnion hpair,sum_congr rfl hw,← Nat.add_assoc] at hu
  exact hu

end Erdos1183.Terminal
