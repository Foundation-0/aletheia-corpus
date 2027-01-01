import Literature.Realized
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {j' : Z → Z}

def listed (D X : Z) := ∃ K ∈ D, ∃ F ∈ D, Index X K F

theorem listing (D X : Z) :
    listed D X ↔ ∃ K ∈ D, Search.Code.Listing.OrdinalTest K ∧
      ∃ F ∈ D, IsFunc X K F ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ k ∈ K,
        pair x k ∈ F → pair y k ∈ F → x = y := by
  constructor
  · rintro ⟨K,k,F,f,q⟩
    exact ⟨_,k,Search.Code.Listing.ordinal_iff.mpr q.ord,_,f,q.fn,
      fun _ _ _ _ _ _ => q.inj⟩
  rintro ⟨K,k,o,F,f,g,q⟩
  refine ⟨_,k,_,f,Search.Code.Listing.ordinal_iff.mp o,g,?_⟩
  intro x y i a b
  have u := pair_mem_prod.mp (g.1 a)
  exact q _ u.1 _ (pair_mem_prod.mp (g.1 b)).1 _ u.2 a b

namespace Hit
variable (h : Hit D N I U P G j' x)
include h

theorem down (d : X ∈ D) (l : listed N (j' X)) : listed D X := by
  have p : Expressible (fun W (v : Fin 1 → Z) =>
    ∃ K ∈ W, Search.Code.Listing.OrdinalTest K ∧
      ∃ F ∈ W, IsFunc (v 0) K F ∧ ∀ x ∈ v 0, ∀ y ∈ v 0, ∀ k ∈ K,
        pair x k ∈ F → pair y k ∈ F → x = y) := by
    unfold Search.Code.Listing.OrdinalTest
    firstOrder
  exact (listing D X).mpr ((p.transfer h.elem h.zf.trans h.trans
    (fun _ => X) (fun _ => d)).mpr ((listing N (j' X)).mp l))

theorem index (w : ModelsZFC W) (lr : IsLR W N) (ad : AD N)
    (t : Theta N K) (b : j' I ∈ K) : listed D (measures D I) := by
  have d := dom h.base
  apply h.down (measures_internal h.zf d)
  rw [h.measure_image d]
  obtain ⟨_,_,_,k,_,f,r,_⟩ := Reduction.indices w lr ad t b ⟨_,h.in_base⟩
  exact ⟨_,k,_,f,r⟩

theorem capture (w : ModelsZFC W) (lr : IsLR W N)
    (u : Uniform D U P) (c : Collect D U P) (o : (j' I).IsOrdinal)
    (game : CutTree.Available N (image j' x (seed h.old h.zf)))
    (lt : a ∈ image j' x (seed h.old h.zf)) :
    ∃ T ∈ range D N j' x, IsMeasure N (j' I) T ∧ Realizes (j' I) (range D N j' x) T a := by
  have d := h.space u c (dom h.base)
  have cr : Cantor N ∈ range D N j' x := by
    have r := h.copy _ (cantor_mem h.zf)
    unfold Cantor at r ⊢
    rw [h.power h.zf.omega_mem,h.omega] at r
    exact r
  have b := h.in_range (seed h.old h.zf)
  have l := o.subset_of_mem h.in_base
  have r : powers N (image j' x (seed h.old h.zf)) ∈ range D N j' x := by
    have p : Expressible (fun W (v : Option (Fin 1) → Z) =>
        ∀ B ∈ W, B ∈ v none ↔ ∀ i ∈ B, i ∈ v (some 0)) := by firstOrder
    have a : powers N (image j' x (seed h.old h.zf)) ∈ N := h.target.power _ (d.hull.sub b)
    apply d.hull.unique p (fun _ => _) (fun _ => b) a
    intro X y
    constructor
    · intro r
      ext B
      rw [mem_powers]
      exact ⟨fun e => ⟨h.trans _ y e,fun i => (r _ (h.trans _ y e)).mp e i⟩,
        fun e => (r _ e.1).mpr (fun _ z => e.2 z)⟩
    rintro rfl B e
    exact ⟨fun u _ z => (mem_powers.mp u).2 z,fun u => mem_powers.mpr ⟨e,fun i => u i⟩⟩
  obtain ⟨T,r,s,q⟩ := CutTree.realize w lr.1 d.hull b cr r d.omega d.alg l game lt
  exact ⟨_,r,d.measure r s q,q⟩

end Hit

end Pullback

end
end UniversalDet.Literature
