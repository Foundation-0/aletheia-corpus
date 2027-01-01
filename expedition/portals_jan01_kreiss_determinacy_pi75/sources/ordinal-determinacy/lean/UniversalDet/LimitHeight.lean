import UniversalDet.LimitMap

/-!
# The collapsed ordinal height

The ordinals in the source are actual ordinals. The uncollapse need
not be continuous at its source height or even below it.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order

def up (π : Z → Z) (i : Ord) := (π i.toZFSet).rank

def NoLast (x : Z) : Prop := (∃ y ∈ x, y = y) ∧ ∀ y ∈ x, ∃ z ∈ x, y ∈ z

theorem noLast_iff (a : Ord) : NoLast a.toZFSet ↔ IsSuccLimit a := by
  rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  constructor
  · rintro ⟨⟨y,hy,_⟩,h⟩
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    refine ⟨(bot_le.trans_lt hi).ne',?_⟩
    intro j hj
    obtain ⟨z,hz,hjz⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)
    obtain ⟨k,hk,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact ⟨k,Ordinal.toZFSet_mem_toZFSet_iff.mp hjz,hk⟩
  · rintro ⟨ne,h⟩
    refine ⟨⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (bot_lt_iff_ne_bot.mpr ne),rfl⟩,?_⟩
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    obtain ⟨k,hjk,hk⟩ := h j hj
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hk,Ordinal.toZFSet_mem_toZFSet_iff.mpr hjk⟩

variable {M N K : Z} {π : Z → Z} {a b θ Θ : Ord}
namespace Map
variable (e : Map M N π)
include e

theorem ord (ha : a.toZFSet ∈ M) : π a.toZFSet = (up π a).toZFSet :=
  ((e.ordinal ha).mp (isOrdinal_toZFSet _)).toZFSet_rank_eq.symm

theorem lt (ha : a.toZFSet ∈ M) (hb : b.toZFSet ∈ M) : a < b ↔ up π a < up π b := by
  have h := e.elem.mem ha hb
  rwa [e.ord ha,e.ord hb,Ordinal.toZFSet_mem_toZFSet_iff,Ordinal.toZFSet_mem_toZFSet_iff] at h

theorem lim (ha : a.toZFSet ∈ M) : IsSuccLimit a ↔ IsSuccLimit (up π a) := by
  have p : Expressible (fun _ (v : Fin 1 → Z) => NoLast (v 0)) := by
    unfold NoLast
    firstOrder
  have h : NoLast a.toZFSet ↔ NoLast (π a.toZFSet) :=
    p.transfer e.elem e.left e.right (fun _ => a.toZFSet) (fun _ => ha)
  rwa [e.ord ha,noLast_iff,noLast_iff] at h

theorem zero : up π 0 = 0 := by
  have hz : (0 : Ord).toZFSet ∈ M :=
    e.left _ e.omega (Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)
  have p : Expressible (fun _ (v : Fin 1 → Z) => ∀ z ∈ v 0, ¬ z = z) := by firstOrder
  have h : ∀ z ∈ π (0 : Ord).toZFSet, ¬ z = z :=
    (p.transfer e.elem e.left e.right (fun _ => _) (fun _ => hz)).mp (by
      intro z h
      have he : z ∈ (0 : Ord).toZFSet := h
      rw [Ordinal.toZFSet_zero] at he
      exact False.elim (notMem_empty _ he))
  rw [e.ord hz] at h
  by_contra ne
  exact h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (bot_lt_iff_ne_bot.mpr ne)) rfl

theorem succ (ha : (a+1).toZFSet ∈ M) : up π (a+1) = up π a + 1 := by
  have h := e.left _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ a))
  have p : Expressible (fun _ (v : Fin 2 → Z) => ∀ y ∈ v 1, y = v 0 ∨ y ∈ v 0) := by firstOrder
  let v := ![a.toZFSet,(a+1).toZFSet]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact h
    · exact ha
  have hs : ∀ y ∈ π (a+1).toZFSet, y = π a.toZFSet ∨ y ∈ π a.toZFSet :=
    (p.transfer e.elem e.left e.right v hv).mp (by
      intro y hy
      change y ∈ (a+1).toZFSet at hy
      rw [Ordinal.toZFSet_add_one,mem_insert_iff] at hy
      exact hy)
  rw [e.ord h,e.ord ha] at hs
  refine le_antisymm ?_ (succ_le_iff.mpr ((e.lt h ha).mp (lt_succ a)))
  by_contra! lt
  rcases hs _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) with eq|mem
  · exact (lt_succ _).ne' (Ordinal.toZFSet_injective eq)
  · exact (lt_succ _).asymm (Ordinal.toZFSet_mem_toZFSet_iff.mp mem)

end Map

/-- θ is the source ordinal corresponding to the full height Θ. -/
structure Height (M N : Z) (π : Z → Z) (θ Θ : Ord) : Prop extends Map M N π where
  top : θ.toZFSet ∈ M
  image : π θ.toZFSet = Θ.toZFSet

namespace Height
variable (e : Height M N π θ Θ)
include e

theorem top_eq : up π θ = Θ := Ordinal.toZFSet_injective ((e.ord e.top).symm.trans e.image)

theorem mem (h : a < θ) : a.toZFSet ∈ M :=
  e.left _ e.top (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

theorem below (h : a < θ) : up π a < Θ :=
  ((e.lt (e.mem h) e.top).mp h).trans_eq e.top_eq

theorem limit (lim : IsSuccLimit Θ) : IsSuccLimit θ :=
  (e.lim e.top).mpr (e.top_eq.symm ▸ lim)

theorem same (hk : K ∈ M) (ord : ∀ i : Ord, i < Θ ↔ i.toZFSet ∈ π K)
    (i : Ord) : i < θ ↔ i.toZFSet ∈ K := by
  constructor
  · intro h
    apply (e.elem.mem (e.mem h) hk).mpr
    rw [e.ord (e.mem h)]
    exact (ord _).mp (e.below h)
  · intro h
    have hm := e.left _ hk h
    have hp := (e.elem.mem hm hk).mp h
    rw [e.ord hm] at hp
    exact (e.lt hm e.top).mpr (((ord _).mpr hp).trans_eq e.top_eq.symm)

theorem ranks (hk : K ∈ M) (t : ModelsZF (π K)) (ord : ∀ i : Ord, i < Θ ↔ i.toZFSet ∈ π K)
    (x : Z) (hx : x ∈ K) : x.rank < θ :=
  (e.same hk ord _).mpr ((e.zf hk t).rankOrdinal hx)

end Height

theorem height_of_named (e : Map M N π) (h : Named M π Θ.toZFSet) :
    ∃ θ, Height M N π θ Θ := by
  obtain ⟨x,hx,eq⟩ := h
  have ho : x.IsOrdinal := (e.ordinal hx).mpr (eq.symm ▸ isOrdinal_toZFSet _)
  exact ⟨x.rank,e,ho.toZFSet_rank_eq.symm ▸ hx,
    (congrArg π ho.toZFSet_rank_eq).trans eq⟩

end
end UniversalDet.Limit
