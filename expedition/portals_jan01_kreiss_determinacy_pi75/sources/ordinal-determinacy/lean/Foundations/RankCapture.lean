import Foundations.Nesting

/-! Collect the indices needed for the part of the hierarchy union
inside an arbitrary ambient set. Hence each initial rank, and each
restricted club filter, occurs as a set in one section. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Construct
variable {M B : Z} {η α : Ord}

def Index : Forcing.Binary (Fin 0) := fun M _ x d =>
  OrdinalTest d ∧ ∃ C ∈ M, Sets M d C ∧
    ∃ X ∈ M, Base M C X ∧ ∃ F ∈ M, Filter M d F ∧ RelL M X F x

theorem index_code : Forcing.Definable Index := by
  intro ι v x d
  unfold Index
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (sets_code _ _)
  apply Expressible.bound
  apply Expressible.conj (code_base _ _)
  apply Expressible.bound
  apply Expressible.conj (filter_code _ _)
  apply rel_code

theorem bounded_indices (m : ModelsZF M) (hb : B ∈ M) :
    ∃ α : Ord, α.toZFSet ∈ M ∧ ∀ x ∈ B, x ∈ (N M).carrier →
      ∃ η : Ord, η < α ∧ η.toZFSet ∈ M ∧ x ∈ component M η.toZFSet := by
  obtain ⟨T,ht,w⟩ := Forcing.collection m hb index_code
    (show InModel M (Fin.elim0 : Fin 0 → Z) from fun i => i.elim0)
  refine ⟨_,m.rankOrdinal ht,fun x h k => ?_⟩
  obtain ⟨d,hd,o,C,hc,c,X,hx,b,F,hf,f,r⟩ := w x h ((inside_iff m).mpr k)
  have u := m.trans _ ht hd
  obtain rfl := (sets_iff m hc).mp c
  obtain rfl := (base_iff m hc hx).mp b
  obtain rfl := (filter_iff m u hf).mp f
  have j : x ∈ component M d := mem_sep.mpr ⟨sub M k,r⟩
  rw [← (ordinal_iff.mp o).toZFSet_rank_eq] at u j
  exact ⟨_,rank_lt_of_mem hd,u,j⟩

def LargeSections (M : Z) :=
  ∀ α : Ord, α.toZFSet ∈ M → ∃ γ : Ord, α < γ ∧ γ.toZFSet ∈ M ∧ ClosedLetters M γ.toZFSet

theorem capture (m : ModelsZFC M) (high : Companion.Abundant M)
    (large : LargeSections M) (hb : B ∈ M) (ha : α.toZFSet ∈ M) :
    ∃ γ : Ord, α < γ ∧ γ.toZFSet ∈ M ∧ ClosedLetters M γ.toZFSet ∧
      ∀ x ∈ B, x ∈ (N M).carrier → x ∈ component M γ.toZFSet := by
  obtain ⟨β,hβ,w⟩ := bounded_indices m.1 hb
  have hm : (max α β).toZFSet ∈ M := by
    rcases le_total α β with e|e
    · rwa [max_eq_right e]
    rwa [max_eq_left e]
  obtain ⟨γ,lt,hγ,old⟩ := large _ hm
  obtain ⟨ag,bg⟩ := max_lt_iff.mp lt
  refine ⟨γ,ag,hγ,old,fun x h k => ?_⟩
  obtain ⟨η,l,hη,t⟩ := w x h k
  exact nesting m high hγ hη (l.trans bg).le old t

theorem rank_capture (m : ModelsZFC M) (high : Companion.Abundant M)
    (large : LargeSections M) (ha : α.toZFSet ∈ M) :
    ∃ γ : Ord, α < γ ∧ γ.toZFSet ∈ M ∧
      rankIn (N M).carrier α = rankIn (component M γ.toZFSet) α := by
  obtain ⟨γ,l,hγ,_,w⟩ := capture m high large (m.1.rank_mem ha) ha
  refine ⟨γ,l,hγ,?_⟩
  ext x
  rw [rankIn_iff,rankIn_iff]
  exact and_congr_left fun k =>
    ⟨fun h => w _ (rankIn_iff.mpr ⟨sub M h,k⟩) h,fun h => into m.1 hγ h⟩

theorem rank_mem (m : ModelsZFC M) (high : Companion.Abundant M)
    (large : LargeSections M) (ha : α.toZFSet ∈ M) :
    rankIn (N M).carrier α ∈ (N M).carrier := by
  obtain ⟨γ,_,hγ,e⟩ := rank_capture m high large ha
  rw [e]
  exact into m.1 hγ ((component_zf m.1 hγ).rank_mem (component_ordinal m.1 hγ ha))

theorem filter_mem (m : ModelsZFC M) (high : Companion.Abundant M)
    (large : LargeSections M) (hd : η.toZFSet ∈ M) :
    filter M η.toZFSet ∩ (N M).carrier ∈ (N M).carrier := by
  obtain ⟨γ,l,hγ,old,w⟩ := capture m high large (filter_in m.1 hd) hd
  have eq : filter M η.toZFSet ∩ (N M).carrier =
      filter M η.toZFSet ∩ component M γ.toZFSet := by
    ext x
    rw [mem_inter,mem_inter]
    exact and_congr_right fun h => ⟨w x h,fun k => into m.1 hγ k⟩
  rw [eq]
  exact into m.1 hγ (small_filter m high hγ (component_ordinal m.1 hγ hd)
    (Limit.Packing.sub l.le) old)

end
end UniversalDet.Foundations.Berkeley

namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M : Z} {δ : Ord}

theorem abundant (m : ModelsZF M) (unb : UnboundedSupercompacts M)
    (supply : Cross.Supply M) : Companion.Abundant M := by
  intro α ha
  obtain ⟨γ,lt,sc⟩ := unb _ ha
  obtain ⟨s,_⟩ := supply _ sc
  exact ⟨γ,lt,sc.2.1.limit m sc.1.le,⟨s⟩⟩

theorem large_sections (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (supply : Cross.Supply M)
    (sc : SupercompactIn M δ) (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a) : LargeSections M := by
  intro α ha
  obtain ⟨γ,l,b⟩ := unb _ ha
  refine ⟨γ,l,b.2.1.1,fun v => sequence m b.2.1 b.1.le s ord ?_⟩
  exact fun _ k => Cross.canonical_iff m cnt unb supply sc s r k

theorem large_of_comparison (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    {s : OrdinaryTower M δ} (h : CanonicalAt s N) : LargeSections M := by
  intro α ha
  obtain ⟨γ,l,b⟩ := unb _ ha
  exact ⟨γ,l,b.2.1.1,fun _ => sequence_of_comparison m cnt unb sc h b.2.1 b.1.le⟩

end
end UniversalDet.Foundations.Berkeley
