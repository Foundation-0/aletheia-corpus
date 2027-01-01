import Foundations.TestTransfer

/-! Pull an approximated subset back through the surrogate map from
the ground alphabet. The only restriction graph needed is on that
alphabet. -/
namespace UniversalDet.Foundations.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley
variable {M D V J L W X Y K B A F Q S C G : Z} {δ θ α : Ord} {i : Z → Z}

theorem graph_fn (m : ModelsZF D) (u : Image D) (hx : X ∈ D) :
    IsFunc X (u.map X) (graphOn X u.map) := by
  constructor
  · intro p h
    obtain ⟨x,rfl⟩ := mem_range.mp h
    exact pair_mem_prod.mpr ⟨x.property,(u.elem.mem (m.trans _ hx x.property) hx).mp x.property⟩
  intro x h
  exact ⟨u.map x,pair_graphOn.mpr ⟨h,rfl⟩,fun _ k => (pair_graphOn.mp k).2⟩

theorem pullback (d : ModelsZF D) (u : Image D) (l : ModelsZF L)
    (ha : A ∈ D) (hb : B ∈ D) (sub : A ⊆ B) (hc : C ∈ D) (hf : F ∈ D)
    (onto : Onto C B F) (bl : B ∈ L) (cl : C ∈ L) (fl : F ∈ L)
    (bil : u.map B ∈ L) (cil : u.map C ∈ L) (fil : u.map F ∈ L)
    (graph : graphOn C u.map ∈ L) (lt : C.rank < θ)
    (test : Test L θ (u.map B) (u.map A)) : A ∈ L := by
  let t := compose C (u.map C) (u.map B) (graphOn C u.map) (u.map F)
  have ht : t ∈ L := l.compose_mem cl cil bil graph fil
  have mapfn : IsFunc (u.map C) (u.map B) (u.map F) := by
    have c : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
    exact (c.transfer u.elem d.trans u.trans ![C,B,F]
      (by intro i; fin_cases i; exact hc; exact hb; exact hf)).mp onto.1
  have fn : IsFunc C (u.map B) t := compose_function (graph_fn d u hc) mapfn
  have small := rankIn_iff.mpr (show C ∈ L ∧ C.rank < θ from ⟨cl,lt⟩)
  have bound : t ⊆ prod (rankIn L θ) (u.map B) := by
    intro p h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (fn.1 h)
    exact pair_mem_prod.mpr ⟨rankIn_iff.mpr ⟨l.trans _ cl hx,(rank_lt_of_mem hx).trans lt⟩,hy⟩
  obtain ⟨S,hs,k⟩ := test C small t (mem_inter.mpr ⟨mem_powerset.mpr bound,ht⟩) fn
  have y := (mem_inter.mp hs).2
  have read (x) (hx : x ∈ C) (z) (hz : z ∈ B) (w : pair x z ∈ F) :
      z ∈ A ↔ ∃ r ∈ S, pair x r ∈ t := by
    have b := d.trans _ hb hz
    have z' := (u.elem.mem b hb).mp hz
    have w' : pair x (u.map z) ∈ t := pair_mem_compose.mpr
      ⟨hx,z',_,(u.elem.mem (d.trans _ hc hx) hc).mp hx,pair_graphOn.mpr ⟨hx,rfl⟩,
        u.elem.entry d.trans u.trans hf w⟩
    have e := (u.elem.mem b ha).trans (k x hx _ z' w').symm
    refine ⟨fun h => ⟨_,e.mp h,w'⟩,?_⟩
    rintro ⟨r,hr,v⟩
    exact e.mpr ((fn.2 x hx).unique v w' ▸ hr)
  have eq : A = B.sep (fun z => ∃ x ∈ C, pair x z ∈ F ∧ ∃ r ∈ S, pair x r ∈ t) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨x,hx,w⟩ := onto.2 z (sub h)
      exact ⟨sub h,x,hx,w,(read x hx z (sub h) w).mp h⟩
    rintro ⟨h,x,hx,w,e⟩
    exact (read _ hx _ h w).mpr e
  rw [eq]
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1) ∧
        ∃ r ∈ v (some 2), pair x r ∈ v (some 3)) := by firstOrder
  exact c.sep l bl ![C,F,S,t] (by intro i; fin_cases i; exact cl; exact fl; exact y; exact ht)

end
end UniversalDet.Foundations.Transfer
