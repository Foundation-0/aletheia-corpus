import Foundations.SeedTable

/-! A single external predicate on the rows reads the tower value.
No membership of that predicate in either ground is required. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a : Z}
open GHCode
variable {w E z : Z} {ι : Type}
variable {x : Z}

def Hits (j : Image V) (I q : Z) :=
  ∃ U ∈ V, ∃ A ∈ V, q = pair U A ∧
    pair (imageSupport j.map I) (imageSupport j.map U) ∈ j.map A

theorem Table.read (d : ModelsZF D) (v : ModelsZF V) (sub : D ⊆ V)
    (sc : SupercompactIn D κ) (grid : Grid D κ Y B R X s)
    (hi : I ∈ rankIn D κ) (hf : F ∈ D) (f : IsFunc (CountableIn D I) C F)
    (k : s.Index) (l : pair (imageSupport (s.images k).map I) x ∈ (s.images k).map F)
    (hx : x ⊆ X) (t : Table D omegaZ (rankIn V κ) Y B R ∅ F X T) :
    Decodes (rankIn V κ) X T (Hits (s.images k) I) x := by
  let j := s.images k
  refine ⟨hx,?_⟩
  intro a ha
  have u (z : Z) (hz : z ∈ B) (w : Stands D omegaZ Y B R ∅ z a) :=
    grid.read a ha z hz w
  have test (g : Probe D Y κ) (hg : g.Visible D) (c : Represents s g.support g.graph a)
      (A : Z) (hA : A ∈ D) (inc : Incidence D F g.graph A) :
      pair (imageSupport j.map I) (imageSupport j.map g.support) ∈ j.map A ↔ a ∈ x :=
    Incidence.test v j (sub hf) (sub hg) (sub hA) (isFunc_unique f) (isFunc_unique g.fn)
      l (c k) (inc.up d sub hf hg hA)
  constructor
  · intro ax
    obtain ⟨z,hz,h⟩ := (grid.chart.2.2 _ (d.trans _ grid.here ha)).mp ha
    obtain ⟨g,hg,rfl,c⟩ := u _ hz h
    have hu : g.support ∈ rankIn D κ := rankIn_iff.mpr ⟨g.inside,g.small⟩
    obtain ⟨A,hA,inc⟩ := incidence_exists d sc hf hg hi hu f g.fn
    have p := (Magidor.cut d sc).ordered hu hA
    have pq := rankIn_iff.mp p
    have q : pair g.support A ∈ rankIn V κ := rankIn_iff.mpr ⟨sub pq.1,pq.2⟩
    exact ⟨_,q,⟨_,sub g.inside,_,sub (low hA),rfl,(test g hg c A (low hA) inc).mpr ax⟩,
      (t _ q _ ha).mpr ⟨_,hz,h,_,g.inside,_,hg,rfl,A,low hA,rfl,inc⟩⟩
  · rintro ⟨q,hq,⟨U,_,A,_,rfl,h⟩,w⟩
    obtain ⟨z,hz,p,_,_,_,_,r,_,hA,b,inc⟩ := (t _ hq _ ha).mp w
    obtain ⟨g,hg,rfl,c⟩ := u z hz p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    exact (test g hg c _ hA inc).mp h

end
end UniversalDet.Foundations.Extender
