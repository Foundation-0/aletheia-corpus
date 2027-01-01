import Continuum.ShiftTerminal

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Limit UniversalDet.Forcing CanonicalContinuum.Reuse
variable {Ω : Cardinal.{0}} {M N T V U : Z}
  {E D : Ord → Z} {d g : Ord → Ord} {θ : Ord} {π : Z → Z} {B : Ord → Prop}
local notation "V₀" => vonNeumann Ω.ord

/-- Retain the reflection of the chosen critical point. This is the initial
rank-link calculation with the predicate made explicit. -/
theorem initial_reflected (v : Vopenka Ω) :
    ∃ B : Ord → Prop, RankLinks Ω.ord V₀ B ∧ ∀ i, B i → Reflected V₀ i := by
  let A : Ord → Z := fun _ => V₀
  have s : Limit.Stage Ω (A 0) := base_stage v.1
  have ready : Limit.Ready Ω A 0 :=
    ⟨fun _ _ => s,fun _ h => False.elim (not_lt_of_ge bot_le h)⟩
  have build : Limit.Build A (.eq 0 0) 0 :=
    ⟨fun _ h => False.elim (not_lt_of_ge bot_le h),
      fun _ h lim => False.elim (not_lt_of_ge h lim.pos)⟩
  have pre : Prefix Ω (Seed.aux (A 0)) (Iteration.Direct (A 0)) := by
    have empty := s.small s.model.empty
    refine ⟨fun _ _ => empty,fun _ _ => empty,?_,?_,?_⟩
    · exact fun _ _ _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ _ _ _ _ h => (notMem_empty _ h).elim
  exact ⟨_,rank_links (E := A) (K := 0) v ready (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le).pos build rfl
    pre (fun _ => False) (fun _ _ => rfl) (F := id) (fun _ h => h),fun _ k => k.reflected⟩

theorem initial_supply (t : Limit.Tower θ D d) (h : RankLinks θ (D 0) B)
    (r : ∀ i < θ, B i → Reflected (D 0) i) : Reuse.Supply (D 0) := by
  have m := t.zf t.lim.pos
  have ord := t.ords _ t.lim.pos
  intro a ha
  obtain ⟨δ,lt,δt,k,high⟩ := h a ((ord _).mpr ha)
  have cut := r δ δt k
  obtain ⟨b,_,i,j,db,bi,ij,jt,_,_,_,l,w⟩ := high _ δt
  have wide : LiftedWitness (D 0) δ b :=
    ⟨j,l,(ord _).mp jt,w.graph,w.critical.elem,w.critical.fixed,
      by rw [w.height]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr bi⟩
  have card := wide.cardinal m ((ord _).mp ((bi.trans ij).trans jt)) db
    w.critical.source w.leftCut
  refine ⟨δ,lt,⟨⟨cut.mem,cut.model m,cut.elem⟩,card.1,card.2,?_⟩,?_⟩
  · intro η _ hη
    obtain ⟨x,ηx,y,z,_,xy,_,_,_,_,_,q,u⟩ := high η ((ord _).mpr hη)
    exact Iteration.restrict_witness m u.critical.source
      (rankIn_iff.mpr ⟨hη,(Ordinal.rank_toZFSet _).trans_lt ηx⟩) u.graph u.critical.elem
      ⟨u.critical.fixed,by rw [u.height]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ηx.trans xy)⟩
  intro η hη
  obtain ⟨x,p,y,z,kx,xy,yz,zt,_,_,_,u⟩ := high η ((ord _).mpr hη)
  exact ⟨x,p,y,z,kx,xy,yz,(ord _).mp (xy.trans (yz.trans zt)),(ord _).mp zt,u⟩

end
end CanonicalContinuum.Flat.Shift
