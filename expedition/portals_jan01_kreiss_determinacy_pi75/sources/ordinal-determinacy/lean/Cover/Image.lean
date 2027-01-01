import Cover.Tests

/-! A small ambient set has exactly the expected image. The low-rank
domain and the surjection belong to the source cut, and every argument
of the surjection is fixed by the chosen embedding. -/
namespace UniversalDet.Stronger.Cover
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Foundations
open Foundations.Berkeley Foundations.Transfer Foundations.Preserve
variable {M D V J L W X Y K B A F Q S C G : Z} {δ θ α : Ord} {i : Z → Z}


theorem image_exact {ζ : Ord} (m : ModelsZF M)
    (d : ModelsZF (rankIn M θ)) (v : ModelsZF (rankIn M ζ))
    (full : Agreement.ClosedUnderSubsets (rankIn M θ) M)
    (e : Elementary (fun _ => False) (rankIn M θ) (rankIn M ζ) i)
    (dt : δ < θ) (mov : MovesPast i δ θ) (hd : δ.toZFSet ∈ M)
    (ha : A ∈ rankIn M θ) (sm : Approx.SmallIn M δ A) :
    ∀ z ∈ i A, ∃ y ∈ A, z = i y := by
  obtain ⟨β,b,t,ht,surj⟩ := sm
  have hb := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr b)
  have dom := m.rank_mem hb
  have bound : (rankIn M β).rank < δ := (rankIn_le _ _).trans_lt b
  have inD := rankIn_iff.mpr (show rankIn M β ∈ M ∧ (rankIn M β).rank < θ from
    ⟨dom,bound.trans dt⟩)
  have td := full _ (d.product inD ha) _ ht surj.1.1
  have code' : Expressible (fun _ (v : Fin 3 → Z) =>
      ∀ y ∈ v 1, ∃ x ∈ v 0, pair x y ∈ v 2) := by firstOrder
  have hit : ∀ z ∈ i A, ∃ x ∈ i (rankIn M β), pair x z ∈ i t :=
    (code'.transfer e d.trans v.trans ![rankIn M β,A,t]
      (by intro a; fin_cases a; exact inD; exact ha; exact td)).mp surj.2
  have fix := fixes d v e dt mov.1
  have fn := Extender.map_func d e v.trans inD ha td surj.1
  rw [fix _ dom bound] at hit fn
  intro z hz
  obtain ⟨x,hx,k⟩ := hit _ hz
  obtain ⟨y,l,_⟩ := surj.1.2 x hx
  have p := e.entry d.trans v.trans td l
  rw [fix _ (m.trans _ dom hx) ((rank_lt_of_mem hx).trans bound)] at p
  exact ⟨_,(pair_mem_prod.mp (surj.1.1 l)).2,(fn.2 x hx).unique k p⟩

/-- In the target inner model a cover is obtained by composing the
restricted graph on C with the image of the map enumerating B. -/
theorem image_cover (d : ModelsZF D) (u : Image D) (l : ModelsZF L)
    (ha : A ∈ D) (hb : B ∈ D) (sub : A ⊆ B) (hc : C ∈ D) (hf : F ∈ D)
    (onto : Onto C B F) (ne : B.Nonempty) (cl : C ∈ L)
    (bil : u.map B ∈ L) (cil : u.map C ∈ L) (fil : u.map F ∈ L)
    (graph : graphOn C u.map ∈ L) (lt : C.rank < θ)
    (all : ∀ z ∈ u.map A, ∃ y ∈ A, z = u.map y) : Covered L θ (u.map B) (u.map A) := by
  let t := compose C (u.map C) (u.map B) (graphOn C u.map) (u.map F)
  have ht : t ∈ L := l.compose_mem cl cil bil graph fil
  have img := Extender.map_func d u.elem u.trans hc hb hf onto.1
  have fn : IsFunc C (u.map B) t := compose_function (graph_fn d u hc) img
  have small := rankIn_iff.mpr (show C ∈ L ∧ C.rank < θ from ⟨cl,lt⟩)
  have bound : t ⊆ prod (rankIn L θ) (u.map B) := by
    intro p h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (fn.1 h)
    exact pair_mem_prod.mpr ⟨rankIn_iff.mpr ⟨l.trans _ cl hx,(rank_lt_of_mem hx).trans lt⟩,hy⟩
  obtain ⟨b,bB⟩ := ne
  obtain ⟨a,aC,_⟩ := onto.2 _ bB
  refine ⟨C,small,⟨a,aC,rfl⟩,t,mem_inter.mpr ⟨mem_powerset.mpr bound,ht⟩,fn,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := all z hz
  obtain ⟨x,hx,xy⟩ := onto.2 y (sub hy)
  exact ⟨x,hx,pair_mem_compose.mpr
    ⟨hx,(u.elem.mem (d.trans _ ha hy) hb).mp (sub hy),_,
      (u.elem.mem (d.trans _ hc hx) hc).mp hx,pair_graphOn.mpr ⟨hx,rfl⟩,
      u.elem.entry d.trans u.trans hf xy⟩⟩

end
end UniversalDet.Stronger.Cover
