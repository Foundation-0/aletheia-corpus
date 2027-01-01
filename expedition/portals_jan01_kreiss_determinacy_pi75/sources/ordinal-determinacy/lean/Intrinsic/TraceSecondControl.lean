import Intrinsic.TraceDecisions

/-! Ordinal control when the domain is an arbitrary set and the
index may fail to be an ordinal. The value of the index function
away from the ordinal bound is zero. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion
open TA.Tuples
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

namespace SecondPlay
open TA.Control
variable {G : Z}

def partialId (I G : Z) := filterPairs (prod I G)
  (fun i k => k = i ∨ (i ∉ G ∧ k = ∅))

theorem partialId_mem (m : ModelsZF D) (hi : I ∈ D) (hg : G ∈ D) : partialId I G ∈ D := by
  have p : Definable (α := Fin 2) (fun _ v i k => k = i ∨ (i ∉ v 0 ∧ k = v 1)) := by
    intro β g i k; firstOrder
  have v : InModel D ![G,(∅ : Z)] := by intro i; fin_cases i; exact hg; exact m.empty
  exact internal_pairs m (m.product hi hg) (@p) v

theorem partialId_fn (h : (∅ : Z) ∈ G) : IsFunc I G (partialId I G) := by
  refine ⟨by unfold partialId filterPairs; exact sep_subset,?_⟩
  intro i hi
  by_cases k : i ∈ G
  · refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,k⟩,.inl rfl⟩,?_⟩
    intro z e
    exact (pair_filterPairs.mp e).2.resolve_right (fun q => q.1 k)
  · refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,h⟩,.inr ⟨k,rfl⟩⟩,?_⟩
    intro z e
    obtain ⟨p,q⟩ := pair_filterPairs.mp e
    exact (q.resolve_left (fun r => k (r ▸ (pair_mem_prod.mp p).2))).2

theorem control (c : Arena D I Y U) (s : I ⊆ Y) :
    Prepare D (fun _ H => ∀ A b f, Tuples.Witness D I Y U H A b f →
      Controlled I H (hull Y H b f) b) := by
  obtain ⟨G,g⟩ := bound c.zf c.domain
  have p := Prepare.named c.zf (partialId_mem c.zf c.index g.old)
  apply (Prepare.both c.zf c.dc (Prepare.both c.zf c.dc p (basic c.zf c.dc c.index g.old))
    (Prepare.both c.zf c.dc (lock_ready c g) (minima_ready c g))).refine_of
  rintro _ _ _ H _ _ ⟨⟨id,_,con⟩,reads⟩ A b f w z h hz
  rcases mem_hull.mp h with rfl|⟨a,k⟩|⟨k,n,hn,e⟩
  · have hb := g.above _ (s w.index) hz
    exact ⟨_,id,G,g.ord,partialId_fn g.zero,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w.index,hb⟩,.inl rfl⟩⟩
  · have l := g.above _ k hz
    exact ⟨_,con z l a,G,g.ord,constant_fn l,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w.index,l⟩,rfl⟩⟩
  · obtain ⟨F,t,j,r⟩ := read_coord c g w reads hn (g.above _ k hz) e
    exact ⟨_,t,G,g.ord,j,r⟩

end SecondPlay

end
end UniversalDet.Intrinsic
