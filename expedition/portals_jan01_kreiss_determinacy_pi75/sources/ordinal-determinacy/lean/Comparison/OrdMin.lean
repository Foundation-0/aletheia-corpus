import Comparison.Project

/-! Reading an ordinal coordinate. Minimize its value separately
on each fiber and use zero off the projection. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples
namespace Control
variable {R S P n k j x y p q r l G : Z}

structure Bound (D Y G : Z) : Prop where
  old : G ∈ D
  ord : G.IsOrdinal
  zero : (∅ : Z) ∈ G
  above : ∀ x ∈ Y, x.IsOrdinal → x ∈ G

theorem bound (m : ModelsZF D) (hy : Y ∈ D) : ∃ G, Bound D Y G := by
  let W := insert (∅ : Z) Y
  have hw : W ∈ D := by unfold W; rw [ZFSet.insert_eq]; exact m.un (m.sing m.empty) hy
  have inc {x : Z} (h : x ∈ W) (o : x.IsOrdinal) : x ∈ W.rank.toZFSet := by
    have k := Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem h)
    rwa [o.toZFSet_rank_eq] at k
  exact ⟨_,m.rankOrdinal hw,isOrdinal_toZFSet _,inc (mem_insert _ _) isOrdinal_empty,
    fun _ t => inc (mem_insert_of_mem _ t)⟩

def Value (G z n t k : Z) :=
  pair n k ∈ t ∨ (k = z ∧ ¬ ∃ j ∈ G, pair n j ∈ t)

def Seen (P G z R n i k : Z) :=
  ∃ t ∈ P, pair i t ∈ R ∧ Value G z n t k

def Low (P G z R n i k : Z) :=
  (Seen P G z R n i k ∧ ∀ j ∈ k, ¬ Seen P G z R n i j) ∨
  (k = z ∧ ¬ ∃ t ∈ P, pair i t ∈ R)

def minima (I P G R n : Z) := filterPairs (prod I G) (Low P G ∅ R n)

theorem minima_mem (m : ModelsZF D) (hi : I ∈ D) (hp : P ∈ D) (hg : G ∈ D)
    (hr : R ∈ D) (hn : n ∈ D) : minima I P G R n ∈ D := by
  have p : Definable (α := Fin 5) (fun _ v => Low (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    intro β g x y; unfold Low Seen Value; firstOrder
  have v : InModel D ![P,G,∅,R,n] := by
    intro i; fin_cases i; exact hp; exact hg; exact m.empty; exact hr; exact hn
  exact internal_pairs m (m.product hi hg) (@p) v

theorem value_exists (h : (∅ : Z) ∈ G) (t n : Z) : ∃ k ∈ G, Value G ∅ n t k := by
  by_cases e : ∃ j ∈ G, pair n j ∈ t
  · obtain ⟨_,a,b⟩ := e
    exact ⟨_,a,.inl b⟩
  exact ⟨_,h,.inr ⟨rfl,e⟩⟩

theorem low_exists (g : Bound D Y G) (i P R n : Z) : ∃ k ∈ G, Low P G ∅ R n i k := by
  by_cases h : ∃ t ∈ P, pair i t ∈ R
  · obtain ⟨t,ht,e⟩ := h
    obtain ⟨k,hk,r⟩ := value_exists g.zero t n
    obtain ⟨v,⟨hv,s⟩,l⟩ := ZFSet.mem_wf.has_min {z | z ∈ G ∧ Seen P G ∅ R n i z}
      ⟨k,hk,t,ht,e,r⟩
    exact ⟨v,hv,.inl ⟨s,fun j hj a => l _ ⟨g.ord.mem_trans hj hv,a⟩ hj⟩⟩
  exact ⟨_,g.zero,.inr ⟨rfl,h⟩⟩

theorem low_unique (o : G.IsOrdinal) (hk : k ∈ G) (hj : j ∈ G)
    (a : Low P G z R n i k) (b : Low P G z R n i j) : k = j := by
  rcases a with ⟨u,h⟩|⟨rfl,h⟩ <;> rcases b with ⟨v,l⟩|⟨rfl,l⟩
  · rcases (o.mem hk).mem_trichotomous (o.mem hj) with e|e|e
    · exact (l _ e u).elim
    · exact e
    · exact (h _ e v).elim
  · obtain ⟨_,a,b,_⟩ := u
    exact (l ⟨_,a,b⟩).elim
  · obtain ⟨_,a,b,_⟩ := v
    exact (h ⟨_,a,b⟩).elim
  · rfl

theorem minima_fn (g : Bound D Y G) : IsFunc I G (minima I P G R n) := by
  refine ⟨by unfold minima filterPairs; exact sep_subset,?_⟩
  intro i hi
  obtain ⟨k,hk,b⟩ := low_exists g i P R n
  refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hk⟩,b⟩,?_⟩
  intro y hy
  unfold minima at hy
  obtain ⟨q,v⟩ := pair_filterPairs.mp hy
  exact low_unique g.ord (pair_mem_prod.mp q).2 hk v b

theorem minimizing (g : Bound D Y G) (h : i ∈ projection I P R) :
    ∃ t ∈ P, pair i t ∈ R ∧ ∃ k ∈ G, pair i k ∈ minima I P G R n ∧ Value G ∅ n t k := by
  obtain ⟨hi,e⟩ := mem_sep.mp h
  obtain ⟨k,hk,b⟩ := low_exists g i P R n
  obtain ⟨⟨t,ht,u,l⟩,_⟩ := b.resolve_right (fun k => k.2 e)
  exact ⟨_,ht,u,_,hk,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hk⟩,b⟩,l⟩
end Control

end
end UniversalDet.TA
