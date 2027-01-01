import Foundations.SeedDecode

/-! Generate arbitrary elements of j(C) using the ordinary ordinal
representatives. Choice in D supplies the ground ordinal listing. -/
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

theorem map_func (d : ModelsZF D) (e : Elementary (fun _ => False) D V i)
    (v : V.IsTransitive) (hx : X ∈ D) (hy : Y ∈ D) (hf : F ∈ D) (f : IsFunc X Y F) :
    IsFunc (i X) (i Y) (i F) :=
  ((Expressible.mapping (0 : Fin 3) 1 2).transfer e d.trans v ![X,Y,F]
    (by intro j; fin_cases j; exact hx; exact hy; exact hf)).mp f

theorem triangle (v : ModelsZF V) (j : Image V)
    (hf : F ∈ V) (hg : G ∈ V) (ht : T ∈ V)
    (h : ∀ u x y, pair u x ∈ F → pair x y ∈ G → pair u y ∈ T)
    (l : pair a x ∈ j.map F) (g : pair x y ∈ j.map G) : pair a y ∈ j.map T := by
  have code : Expressible (fun W (p : Fin 3 → Z) =>
    ∀ u ∈ W, ∀ x ∈ W, ∀ y ∈ W, pair u x ∈ p 0 → pair x y ∈ p 1 → pair u y ∈ p 2) := by
    firstOrder
  have u := j.trans _ (j.elem.maps hf) l
  have w := j.trans _ (j.elem.maps hg) g
  exact (code.transfer j.elem v.trans j.trans ![F,G,T]
    (by intro k; fin_cases k; exact hf; exact hg; exact ht)).mp
    (fun _ _ _ _ _ _ => h _ _ _) _ (fst_in j.trans u) _ (snd_in j.trans u) _ (snd_in j.trans w) l g

theorem generate (d : ModelsZFC D) (v : ModelsZFC V) (cnt : (V : Set Z).Countable)
    (sub : D ⊆ V) (closed : Agreement.ClosedUnderSubsets D V)
    (sc : SupercompactIn V κ) (hk : rankIn V κ ∈ D) (inv : InvarianceAt s)
    (hc : C ∈ D) (k : s.Index) (hx : x ∈ (s.images k).map C) :
    ∃ I ∈ rankIn D κ, ∃ F ∈ D, IsFunc (CountableIn D I) C F ∧
      pair (imageSupport (s.images k).map I) x ∈ (s.images k).map F := by
  let j := s.images k
  obtain ⟨Y,hy,o,f,hf⟩ := Listing.wellorder d.1 d.2 hc
  have onto := (Bounds.bijection f).1
  have c : Expressible (fun _ (p : Fin 3 → Z) => ∀ x ∈ p 0, ∃ a ∈ p 1, pair a x ∈ p 2) := by
    firstOrder
  obtain ⟨a,ha,l⟩ := (c.transfer j.elem v.1.trans j.trans ![C,Y,letterZ f]
    (by intro i; fin_cases i; exact sub hc; exact sub hy; exact sub hf)).mp onto.2 x hx
  change a ∈ j.map Y at ha
  have oa := (maps_ordinal j.elem v.1.trans j.trans (sub hy) o).mem ha
  rw [← oa.toZFSet_rank_eq] at ha l
  have av := image_member_old s ⟨sub hy,fun _ t => o.mem t⟩ k ha
  have ne : Y.Nonempty := by
    have b : Expressible (fun _ (p : Fin 1 → Z) => ∃ x ∈ p 0, x = x) := by firstOrder
    obtain ⟨u,w,_⟩ := (b.transfer j.elem v.1.trans j.trans ![Y]
      (by intro i; fin_cases i; exact sub hy)).mpr ⟨_,ha,rfl⟩
    exact ⟨_,w⟩
  let b : Board D Y κ V := ⟨d.1,v,cnt,sub,Agreement.old d.1 closed,
    sc.2.1.limit v.1 sc.1.le,hy,o,ne,s⟩
  have sm : ∀ U ∈ V, U.rank < κ → U ∈ D :=
    fun _ u w => d.1.trans _ hk (rankIn_iff.mpr ⟨u,w⟩)
  obtain ⟨g,hg,r⟩ := Agreement.full b sc.2.1.1 inv.1.reps sm _ av
    (fun t => by rw [show (b.tower.images t).map Y = j.map Y from inv.2.1 Y (sub hy) o t k]; exact ha)
  have gd := Agreement.seen d.1 closed hy g hg
  have ht := d.1.compose_mem (countable_in d.1 g.inside) hy hc gd hf
  refine ⟨_,rankIn_iff.mpr ⟨g.inside,g.small⟩,_,ht,compose_function g.fn onto.1,?_⟩
  refine triangle v.1 j hg (sub hf) (sub ht) ?_ ((b.rep_iff hg).mp r k) l
  intro u z y p q
  exact pair_mem_compose.mpr ⟨(pair_mem_prod.mp (g.fn.1 p)).1,(pair_mem_prod.mp (onto.1.1 q)).2,
    z,(pair_mem_prod.mp (g.fn.1 p)).2,p,q⟩

end
end UniversalDet.Foundations.Extender
