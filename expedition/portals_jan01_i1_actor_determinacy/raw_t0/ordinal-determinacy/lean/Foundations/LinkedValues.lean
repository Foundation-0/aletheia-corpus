import Foundations.SeedValues

/-! Evaluate a ground function and its image on the same seed. The
common predicate Hits makes their values linked by a single table. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a : Z}
open GHCode
variable {w E z : Z} {ι : Type}
variable {x y : Z}

theorem subset_image (v : ModelsZF V) (j : Image V) (hc : C ∈ V) (hy : Y ∈ V)
    (h : ∀ x ∈ C, x ⊆ Y) (hx : x ∈ j.map C) : x ⊆ j.map Y := by
  have p : Expressible (fun _ (w : Fin 2 → Z) => ∀ x ∈ w 0, ∀ a ∈ x, a ∈ w 1) := by firstOrder
  exact fun a t => (p.transfer j.elem v.trans j.trans ![C,Y]
    (by intro l; fin_cases l; exact hc; exact hy)).mp (fun _ k _ b => h _ k b) _ hx _ t

theorem linked_values (d : ModelsZFC D) (v : ModelsZFC V) (cnt : (V : Set Z).Countable)
    (sub : D ⊆ V) (full : Agreement.ClosedUnderSubsets D V)
    (sd : SupercompactIn D κ) (sv : SupercompactIn V κ) (hk : rankIn V κ ∈ D)
    (e : Elementary (fun _ => False) D V i) (sm : SmallColumns D V (rankIn V κ) i)
    (inv : InvarianceAt s) (hy : Y ∈ D) (hc : C ∈ D) (inc : ∀ x ∈ C, x ⊆ Y)
    (hg : graphOn C i ∈ V)
    (g : Grid D κ Y B R X s) (u : Grid V κ (i Y) (i B) (i R) (i X) s)
    (k : s.Index) (hx : x ∈ (s.images k).map C)
    (edge : pair x y ∈ (s.images k).map (graphOn C i)) :
    Linked D (rankIn V κ) X i x y := by
  let j := s.images k
  obtain ⟨I,hi,F,hf,f,p⟩ := generate d v cnt sub full sv hk inv hc k hx
  have old := same_countable d.1 sub (Agreement.old d.1 full) (low hi)
  have lowI : CountableIn D I ∈ rankIn D κ := by
    rw [Cross.same (Magidor.cut d.1 sd) hi]
    exact countable_in (Magidor.cut d.1 sd) hi
  have fixed (a : Z) (w : a ∈ CountableIn D I) : i a = a := by
    have l := (Magidor.cut d.1 sd).trans _ lowI w
    have hv : a ∈ rankIn V κ := rankIn_iff.mpr ⟨sub (low l),(rankIn_iff.mp l).2⟩
    exact (sm _ (low hv) ((Magidor.cut v.1 sv).trans _ hv)).2
  have eq : i (CountableIn D I) = CountableIn V I := by
    rw [old]
    have hv : CountableIn D I ∈ rankIn V κ :=
      rankIn_iff.mpr ⟨sub (low lowI),(rankIn_iff.mp lowI).2⟩
    exact (sm _ (low hv) ((Magidor.cut v.1 sv).trans _ hv)).2
  have f' := map_func d.1 e v.1.trans (low lowI) hc hf f
  rw [eq] at f'
  have p' : pair (imageSupport j.map I) y ∈ j.map (i F) := by
    refine triangle v.1 j (sub hf) hg (e.maps hf) ?_ p edge
    intro a z b l w
    obtain ⟨_,rfl⟩ := pair_graphOn.mp w
    have t := e.entry d.1.trans v.1.trans hf l
    rwa [fixed _ (pair_mem_prod.mp (f.1 l)).1] at t
  obtain ⟨T,ht,t⟩ := make_table d.1 hk hy g.probes g.edges hf g.here
  have t' := t.move d.1 v.1 e sm sv hy g.probes g.edges hf g.here ht
  have sx : x ⊆ X := by
    rw [← g.image k]
    exact subset_image v.1 j (sub hc) (sub hy) inc hx
  have iy : ∀ z ∈ i C, z ⊆ i Y := by
    have c : Expressible (fun _ (w : Fin 2 → Z) => ∀ z ∈ w 0, ∀ a ∈ z, a ∈ w 1) := by firstOrder
    exact fun _ l _ r => (c.transfer e d.1.trans v.1.trans ![C,Y]
      (by intro m; fin_cases m; exact hc; exact hy)).mp (fun _ h _ b => inc _ h b) _ l _ r
  have sy : y ⊆ i X := by
    rw [← u.image k]
    have fn := map_func v.1 j.elem j.trans (countable_in v.1 (sub (low hi))) (e.maps hc) (e.maps hf) f'
    exact subset_image v.1 j (e.maps hc) (e.maps hy) iy (pair_mem_prod.mp (fn.1 p')).2
  exact ⟨T,ht,Hits j I,t.read d.1 v.1 sub sd g hi hf f k p sx,
    t'.read v.1 v.1 (fun _ h => h) sv u
      (rankIn_iff.mpr ⟨sub (low hi),(rankIn_iff.mp hi).2⟩) (e.maps hf) f' k p' sy⟩

end
end UniversalDet.Foundations.Extender
