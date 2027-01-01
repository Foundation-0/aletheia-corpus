import UniversalDet.ColumnSize
import UniversalDet.IterationNoLists

/-! Literal internal closure of the actual collapse and preservation
of old-letter sequences. -/
namespace UniversalDet.Columns
open ZFSet Iteration Search.Code.Collapse Forcing
noncomputable section
variable {M P I f t p q g : Z} {γ δ τ : Ord}

def joint (P I f : Z) := ⋃₀ (P.sep fun p => ∃ i ∈ I, pair i p ∈ f)

theorem joint_in (m : ModelsZF M) (hp : P ∈ M) (hi : I ∈ M) (hf : f ∈ M) :
    joint P I f ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  exact m.union _ (e.sep m hp ![I,f] (by intro i; fin_cases i; exact hi; exact hf))

theorem joint_mem : t ∈ joint P I f ↔ ∃ p ∈ P, ∃ i ∈ I, pair i p ∈ f ∧ t ∈ p := by
  constructor
  · intro h
    obtain ⟨p,hp,ht⟩ := mem_sUnion.mp h
    obtain ⟨hp,i,hi,k⟩ := mem_sep.mp hp
    exact ⟨p,hp,i,hi,k,ht⟩
  · rintro ⟨p,hp,i,hi,k,ht⟩
    exact mem_sUnion_of_mem ht (mem_sep.mpr ⟨hp,i,hi,k⟩)

theorem chain_uv (u : ∀ p ∈ P, UniqueValues p)
    (d : ∀ p ∈ P, (∃ i ∈ I, pair i p ∈ f) →
      ∀ q ∈ P, (∃ i ∈ I, pair i q ∈ f) → p ⊆ q ∨ q ⊆ p) :
    UniqueValues (joint P I f) := by
  intro i x y hx hy
  obtain ⟨p,hp,a,ha,hap,hx⟩ := joint_mem.mp hx
  obtain ⟨q,hq,b,hb,hbq,hy⟩ := joint_mem.mp hy
  rcases d p hp ⟨a,ha,hap⟩ q hq ⟨b,hb,hbq⟩ with h|h
  · exact u q hq (h hx) hy
  · exact u p hp hx (h hy)

theorem desc_uv (u : ∀ p ∈ P, UniqueValues p)
    (func : IsFunc τ.toZFSet P f) (h : Descends τ.toZFSet P (reverse P) f) :
    UniqueValues (joint P τ.toZFSet f) := by
  apply chain_uv u
  rintro p hp ⟨a,ha,e⟩ q hq ⟨b,hb,k⟩
  obtain ⟨i,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  obtain ⟨j,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  rcases lt_trichotomy i j with lt|eq|lt
  · exact .inl (reverse_mem.mp (h _ hb _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) q hq p hp k e)).2.2
  · subst j
    obtain rfl := isFunc_unique func e k
    exact .inl (fun _ h => h)
  · exact .inr (reverse_mem.mp (h _ ha _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) p hp q hq e k)).2.2

namespace Ready
variable (r : Ready M γ δ)
include r

theorem closed (ht : τ < γ) :
    OrdinalClosed M (order M γ δ) (reverse (order M γ δ)) τ := by
  intro α le f hf func h
  have lt := le.trans_lt ht
  have hi := r.model.trans _ r.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have hu := desc_uv (fun _ k => (r.mem.mp k).2.1) func h
  have cover : ∀ t ∈ joint (order M γ δ) α.toZFSet f, ∃ i p, pair i p ∈ f ∧ t ∈ p := by
    intro t ht
    obtain ⟨p,_,i,_,e,k⟩ := joint_mem.mp ht
    exact ⟨i,p,e,k⟩
  have small := r.mem.mpr (r.combine lt hf func (joint_in r.model r.internal hi hf) hu cover)
  exact ⟨_,small,fun i hI p hp e => reverse_mem.mpr
    ⟨small,hp,fun _ k => joint_mem.mpr ⟨p,hp,i,hI,e,k⟩⟩⟩

theorem old (gen : Generic M (order M γ δ) (reverse (order M γ δ)) g)
    (ht : τ < γ) (hf : f ∈ extension M g) (func : IsFunc τ.toZFSet M f) : f ∈ M :=
  no_lists r.base (r.model.trans _ r.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr ht))
    (r.dc τ ht) (r.closed ht) gen hf func

theorem cover {L : Z} (gen : Generic M (order M γ δ) (reverse (order M γ δ)) g)
    (hl : L ∈ rankIn M δ) (ne : L.Nonempty) :
    ∃ f ∈ extension M g, Approx.Surjects γ.toZFSet L f :=
  r.covers r.limit (Ordinal.omega0_pos.trans r.infinite) r.cardinal gen hl ne

end Ready
end
end UniversalDet.Columns
