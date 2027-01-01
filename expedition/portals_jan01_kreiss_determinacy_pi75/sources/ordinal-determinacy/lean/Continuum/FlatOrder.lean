import Continuum.FlatRule
namespace CanonicalContinuum.Flat
noncomputable section
open UniversalDet ZFSet UniversalDet.Iteration UniversalDet.Forcing
open UniversalDet.Search.Code UniversalDet.Search.Code.Collapse
open UniversalDet.Limit.Packing
local notation "Ord" => UniversalDet.Ord
variable {M V K D I J P Q R S A X Y U W G H L F p q r s t b x y z : Z}
variable {γ ε δ α β η τ : Ord} {ι : Type}
local notation "Γ" => γ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "E₀" => ε.toZFSet

open UniversalDet.Columns


/- Adapt the uniform column test and domain calculation in UniversalDet.Column
   and ColumnSize to support binary graphs using the same representation. -/
def Entry (M ω K D t : Z) :=
  ∃ a ∈ K, ∃ b ∈ D, ∃ u ∈ M, u = pair a b ∧
    ∃ z ∈ M, t = pair u z ∧ ∃ r ∈ M, RankIs M z r ∧ Rule ω D b z r

def Test (M ω K D p : Z) :=
  UniqueValues p ∧ Limited M K p ∧ ∀ t ∈ p, Entry M ω K D t

theorem entry_formula {α : Type} (o k d t : α) :
    Expressible (fun M v => Entry M (v o) (v k) (v d) (v t)) := by
  unfold Entry
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply rank_is
  apply rule_code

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
      t = pair (pair a b) z ∧ Rule omegaZ δ.toZFSet b z z.rank.toZFSet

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

def order (M : Z) (γ δ : Ord) :=
  ((space M γ δ).powerset ∩ M).sep (Test M omegaZ γ.toZFSet δ.toZFSet)

theorem Good.sub (h : Good M γ δ p) : p ⊆ space M γ δ := by
  intro t ht
  obtain ⟨a,ha,b,hb,z,hz,rfl,ad⟩ := h.2.2.2 t ht
  refine pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ha,hb⟩,rankIn_iff.mpr ⟨hz,?_⟩⟩
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp ad.1

theorem Good.small (r : Ground M γ δ) (h : Good M γ δ p) :
    SmallDomain M γ (p : Set Z) := by
  obtain ⟨α,lt,F,hF,u,c⟩ := h.2.2.1
  have hi := r.model.trans _ r.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  refine ⟨α,lt,_,follow_mem r.model hi h.1 hF,?_,?_⟩
  · intro i x y hx hy
    obtain ⟨hx,a,_,e,z,_,rfl⟩ := follow_read hx
    obtain ⟨hy,b,_,k,w,_,rfl⟩ := follow_read hy
    obtain rfl := u e k
    rw [h.2.1 hx hy]
  · intro x hx
    obtain ⟨a,_,b,_,z,hz,rfl,_⟩ := h.2.2.2 _ hx
    obtain ⟨i,hi,e⟩ := c _ ⟨z,hx⟩
    exact ⟨i,hi,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hx⟩,i,hi,_,hx,rfl,_,
      fst_in r.model.trans (r.model.trans _ h.1 hx),e,z,hz,rfl⟩⟩

namespace Ground
variable (a : Columns.Ground M γ δ)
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
  ⟨a.model,reverse_order a.model (internal a)⟩

end Ground

end
end CanonicalContinuum.Flat
