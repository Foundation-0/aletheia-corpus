import UniversalDet.IterationRank
import UniversalDet.IterationDC
import UniversalDet.SearchCollapse

/-! The actual one-step order of §3 over a transitive ground. At a finite
column b the last admissible rank is b. At an infinite column it is
strictly below b, as in the target V_(1+b) with ordinal addition. -/
namespace UniversalDet.Columns
open ZFSet Iteration Search.Code.Collapse Forcing
noncomputable section
variable {M x y p q : Z} {γ δ : Ord}

def args (p : Z) : Set Z := {x | ∃ y, pair x y ∈ p}

def Admissible (ω b r : Z) := r ∈ b ∨ (b ∈ ω ∧ r = b)

def Entry (M ω K D t : Z) :=
  ∃ a ∈ K, ∃ b ∈ D, ∃ u ∈ M, u = pair a b ∧
    ∃ z ∈ M, t = pair u z ∧ ∃ r ∈ M, RankIs M z r ∧ Admissible ω b r

def Limited (M K p : Z) :=
  ∃ i ∈ K, ∃ f ∈ M, UniqueValues f ∧ ∀ u ∈ M, ∀ z ∈ M, pair u z ∈ p →
    ∃ j ∈ i, pair j u ∈ f

def Test (M ω K D p : Z) :=
  UniqueValues p ∧ Limited M K p ∧ ∀ t ∈ p, Entry M ω K D t

theorem entry_formula {α : Type} (o k d t : α) :
    Expressible (fun M v => Entry M (v o) (v k) (v d) (v t)) := by
  unfold Entry Admissible
  firstOrder

theorem limited_formula {α : Type} (k p : α) :
    Expressible (fun M v => Limited M (v k) (v p)) := by
  unfold Limited
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj
  · apply unique_expressible
  · firstOrder

theorem test_formula {α : Type} (o k d p : α) :
    Expressible (fun M v => Test M (v o) (v k) (v d) (v p)) := by
  unfold Test
  apply Expressible.conj (unique_expressible p)
  apply Expressible.conj (limited_formula k p)
  apply Expressible.boundedAll
  apply entry_formula

def Good (M : Z) (γ δ : Ord) (p : Z) : Prop :=
  p ∈ M ∧ UniqueValues p ∧ SmallDomain M γ (args p) ∧
    ∀ t ∈ p, ∃ a ∈ γ.toZFSet, ∃ b ∈ δ.toZFSet, ∃ z ∈ M,
      t = pair (pair a b) z ∧ Admissible omegaZ b z.rank.toZFSet

theorem good_iff (m : ModelsZF M) (hk : γ.toZFSet ∈ M) (hd : δ.toZFSet ∈ M)
    (hp : p ∈ M) : Good M γ δ p ↔ Test M omegaZ γ.toZFSet δ.toZFSet p := by
  unfold Good Test Limited
  rw [and_iff_right hp]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · rintro ⟨i,hi,f,hf,uv,h⟩
      exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,f,hf,uv,fun u _ z _ e => h u ⟨z,e⟩⟩
    · rintro ⟨i,hi,f,hf,uv,h⟩
      obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
      refine ⟨j,hj,f,hf,uv,?_⟩
      rintro u ⟨z,hz⟩
      have hu := m.trans _ hp hz
      exact h u (fst_in m.trans hu) z (snd_in m.trans hu) hz
  · constructor
    · intro h t ht
      obtain ⟨a,ha,b,hb,z,hz,eq,ad⟩ := h t ht
      have hu := m.ordered (m.trans _ hk ha) (m.trans _ hd hb)
      exact ⟨a,ha,b,hb,_,hu,rfl,z,hz,eq,_,m.rankOrdinal hz,
        (rankIs_iff m hz (m.rankOrdinal hz)).mpr rfl,ad⟩
    · intro h t ht
      obtain ⟨a,ha,b,hb,_,_,rfl,z,hz,eq,r,hr,h,ad⟩ := h t ht
      obtain rfl := (rankIs_iff m hz hr).mp h
      exact ⟨a,ha,b,hb,z,hz,eq,ad⟩

def space (M : Z) (γ δ : Ord) :=
  prod (prod γ.toZFSet δ.toZFSet) (rankIn M δ)

def order (M : Z) (γ δ : Ord) :=
  ((space M γ δ).powerset ∩ M).sep (Test M omegaZ γ.toZFSet δ.toZFSet)

theorem Good.sub (h : Good M γ δ p) : p ⊆ space M γ δ := by
  intro t ht
  obtain ⟨a,ha,b,hb,z,hz,rfl,ad⟩ := h.2.2.2 t ht
  refine pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ha,hb⟩,rankIn_iff.mpr ⟨hz,?_⟩⟩
  apply Ordinal.toZFSet_mem_toZFSet_iff.mp
  rcases ad with u | ⟨_,e⟩
  · exact (isOrdinal_toZFSet δ).mem_trans u hb
  · exact e.symm ▸ hb

structure Ground (M : Z) (γ δ : Ord) : Prop where
  model : ModelsZF M
  row : γ.toZFSet ∈ M
  height : δ.toZFSet ∈ M

namespace Ground
variable (a : Ground M γ δ)
include a

theorem mem : p ∈ order M γ δ ↔ Good M γ δ p := by
  rw [order,mem_sep,mem_inter,mem_powerset]
  exact ⟨fun h => (good_iff a.model a.row a.height h.1.2).mpr h.2,
    fun h => ⟨⟨h.sub,h.1⟩,(good_iff a.model a.row a.height h.1).mp h⟩⟩

theorem internal : order M γ δ ∈ M := by
  have h : space M γ δ ∈ M :=
    a.model.product (a.model.product a.row a.height) (a.model.rank_mem a.height)
  apply (test_formula (some 0) (some 1) (some 2) none).sep a.model
    (a.model.power _ h) ![omegaZ,γ.toZFSet,δ.toZFSet]
  intro i
  fin_cases i
  · exact a.model.omega_mem
  · exact a.row
  · exact a.height

theorem base : Base M (order M γ δ) (reverse (order M γ δ)) :=
  ⟨a.model,reverse_order a.model a.internal⟩

end Ground
end
end UniversalDet.Columns
