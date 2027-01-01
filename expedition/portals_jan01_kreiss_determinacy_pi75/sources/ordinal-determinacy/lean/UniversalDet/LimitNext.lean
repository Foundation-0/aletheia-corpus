import UniversalDet.LimitHartogs
import UniversalDet.LimitDC

/-!
# Regularity and dependent choice at a successor bound

Use DC at γ to choose partial enumerations, with fixed domain γ,
of every term of a purported short cofinal family below the first
ordinal not enumerated by γ. Flatten on a rectangle already enumerated
by γ. No simultaneous choices on a family of length κ are needed.
-/
namespace UniversalDet.Limit.Packing
noncomputable section
open ZFSet Iteration
variable {M F I : Z} {α γ κ : Ord}

namespace Next
variable (n : Next M γ κ)
include n

theorem shorter (m : ModelsZF M) (hg : γ.toZFSet ∈ M) (dc : HistoryDC M γ) :
    ∀ i < κ, HistoryDC M i := by
  intro i hi
  obtain ⟨_,hf,u,c⟩ := n.small i hi
  exact dc.cover m hg (low m n.mem hi) hf u c

theorem rectangle (m : ModelsZF M) (hg : γ.toZFSet ∈ M)
    (big : Ordinal.omega0 ≤ γ) (lt : α < κ) :
    Lists M γ.toZFSet (prod α.toZFSet γ.toZFSet) := by
  have h := max_lt lt (n.above m hg)
  have hh := low m n.mem h
  have a := (n.small _ h).square m hg hh
  have sq := Lists.chain (square m hg big) a m hg (m.product hg hg) (m.product hh hh)
  apply sq.adjust (fun _ k => k)
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
  exact pair_mem_prod.mpr ⟨sub (le_max_left α γ) hx,sub (le_max_right α γ) hy⟩

theorem many (m : ModelsZF M) (hg : γ.toZFSet ∈ M)
    (fn : IsFunc I κ.toZFSet F) :
    ∀ i ∈ I, ∃ t, pair i t ∈ options M I {γ.toZFSet}
      ((prod γ.toZFSet κ.toZFSet).powerset ∩ M) F := by
  intro i hi
  obtain ⟨X,hx,_⟩ := fn.2 i hi
  have hxk := (pair_mem_prod.mp (fn.1 hx)).2
  have hxm := m.trans _ n.mem hxk
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxk
  obtain ⟨f,hm,hu,hcov⟩ := n.small a ha
  let g := f ∩ prod γ.toZFSet κ.toZFSet
  have gm : g ∈ M := m.intersection hm (m.product hg n.mem)
  have gp : g ∈ (prod γ.toZFSet κ.toZFSet).powerset ∩ M :=
    mem_inter.mpr ⟨mem_powerset.mpr (fun _ he => (mem_inter.mp he).2),gm⟩
  refine ⟨pair γ.toZFSet g,pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨hi,pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,gp⟩⟩,
      _,hxm,hx,_,hg,_,gm,rfl,?_,?_⟩⟩
  · intro j x y h k
    exact hu (mem_inter.mp h).1 (mem_inter.mp k).1
  · intro x h
    obtain ⟨j,hj,hjx⟩ := hcov x h
    exact ⟨j,hj,mem_inter.mpr ⟨hjx,pair_mem_prod.mpr ⟨hj,sub ha.le h⟩⟩⟩

theorem regular (m : ModelsZF M) (hg : γ.toZFSet ∈ M)
    (big : Ordinal.omega0 ≤ γ) (dc : HistoryDC M γ) : RegularBound M κ := by
  intro a ha f hf fn
  have choice := short_choice m n.mem (n.shorter m hg dc)
  have hI := low m n.mem ha
  have hP := m.power _ (m.product hg n.mem)
  obtain ⟨c,hc,cf,s⟩ := choice a ha _ (m.product (m.sing hg) hP) _
    (options_mem m hI (m.sing hg) hP hf) options_subset (n.many m hg fn)
  have uv : ∀ i a g, pair i (pair a g) ∈ c → UniqueValues g := by
    intro i b g he
    obtain ⟨_,_,_,hu,_⟩ := option_data s he
    exact hu
  by_contra! bad
  apply n.large
  refine (n.rectangle m hg big ha).chain
    ⟨_,flattened_mem m hI hg n.mem hc,flat_unique (isFunc_unique cf) uv,?_⟩
    m hg (m.product hI hg) n.mem
  intro x h
  obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  obtain ⟨i,hi,X,entry,k⟩ := bad b hb
  have xk := (pair_mem_prod.mp (fn.1 entry)).2
  have bx : b.toZFSet ∈ X := by
    rcases ((isOrdinal_toZFSet κ).mem xk).mem_trichotomous (isOrdinal_toZFSet b) with e|e|e
    · exact (k ((isOrdinal_toZFSet b).isTransitive _ e)).elim
    · exact (k (fun _ p => e ▸ p)).elim
    · exact e
  obtain ⟨t,ht,_⟩ := cf.2 i hi
  have htm := (pair_mem_prod.mp (cf.1 ht)).2
  obtain ⟨d,hd,g,gm,rfl⟩ := mem_prod.mp htm
  obtain rfl := mem_singleton.mp hd
  obtain ⟨Y,_,p,_,cover⟩ := option_data s ht
  obtain rfl := isFunc_unique fn entry p
  obtain ⟨j,hj,hjx⟩ := cover _ bx
  have ij := pair_mem_prod.mpr ⟨hi,hj⟩
  exact ⟨_,ij,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ij,h⟩,
    i,m.trans _ hI hi,j,m.trans _ hg hj,rfl,_,snd_in m.trans (m.trans _ hc ht),
    ht,_,hg,g,m.trans _ hP gm,rfl,hjx⟩⟩

end Next
end
end UniversalDet.Limit.Packing
