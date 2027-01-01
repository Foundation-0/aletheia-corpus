import UniversalDet.LimitTower

/-!
# Reading an embedding graph in the collapsed model

The graph is itself a named set, so its inverse image is the full graph
of the source map. Pointwise commutation is needed only on its domain.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet

variable {M N T : Z} {π q : Z → Z} {a θ Θ : Ord} {E D : Ord → Z} {d g : Ord → Ord}

namespace Map
variable (e : Map M N π)
include e

theorem pull_graph {R G : Z} (hr : R ∈ M) (hg : G ∈ M)
    (he : π G = graphOn (π R) q) :
    ∃ j : Z → Z, G = graphOn R j ∧ ∀ x ∈ R, j x ∈ M ∧ π (j x) = q (π x) := by
  have entries (x : Z) (hx : x ∈ R) : ∃ y ∈ M, pair x y ∈ G := by
    have h := e.left _ hr hx
    have p : pair (π x) (q (π x)) ∈ π G := by
      rw [he]
      exact pair_graphOn.mpr ⟨(e.elem.mem h hr).mp hx,rfl⟩
    exact (e.reads h hg).mpr ⟨_,snd_in e.right (e.right _ (e.elem.maps hg) p),p⟩
  classical
  let j (x : Z) := if hx : x ∈ R then (entries x hx).choose else ∅
  have spec (x : Z) (hx : x ∈ R) : j x ∈ M ∧ pair x (j x) ∈ G := by
    unfold j
    rw [dite_eq_left hx]
    exact (entries x hx).choose_spec
  have comm (x : Z) (hx : x ∈ R) : j x ∈ M ∧ π (j x) = q (π x) := by
    obtain ⟨h,hp⟩ := spec x hx
    have p := (e.link (e.left _ hr hx) h hg).mp hp
    rw [he] at p
    exact ⟨h,(pair_graphOn.mp p).2⟩
  have p : Expressible (fun W (v : Fin 2 → Z) =>
      ∀ z ∈ v 0, ∃ x ∈ v 1, ∃ y ∈ W, z = pair x y) := by firstOrder
  let v := ![G,R]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hg
    · exact hr
  have shape : ∀ z ∈ G, ∃ x ∈ R, ∃ y ∈ M, z = pair x y :=
    (p.transfer e.elem e.left e.right v hv).mpr (by
      intro z hz
      change z ∈ π G at hz
      have hN := e.right _ (e.elem.maps hg) hz
      rw [he] at hz
      obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hz
      exact ⟨x,hx,_,snd_in e.right hN,rfl⟩)
  refine ⟨j,?_,comm⟩
  ext z
  rw [mem_graphOn]
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := shape z hz
    have hp := (e.link (e.left _ hr hx) hy hg).mp hz
    rw [he] at hp
    have hy' := e.inj hy (comm x hx).1 ((pair_graphOn.mp hp).2.trans (comm x hx).2.symm)
    exact ⟨x,hx,congrArg (pair x) hy'⟩
  · rintro ⟨x,hx,rfl⟩
    exact (spec x hx).2

theorem nat (n : ℕ) : π (natZ n) = natZ n := by
  have h (i : ℕ) := e.left _ e.omega (natZ_in_omega i)
  have u : up π n = n := by
    induction n with
    | zero => rw [Nat.cast_zero,e.zero]
    | succ n ih =>
      rw [Nat.cast_succ,e.succ,ih]
      rw [← Nat.cast_succ]
      exact h _
  exact (e.ord (a := n) (h n)).trans (congrArg _ u)

end Map

theorem Height.read_table (e : Height M N π θ Θ) (h : Named M π (table Θ E))
    (ha : a < θ) : Named M π (E (up π a)) :=
  e.graph (A := Θ.toZFSet) (f := fun x => E x.rank) h (e.mem ha)
    (by rw [e.ord (e.mem ha)]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (e.below ha))

theorem Height.pull_ord (e : Height M N π θ Θ) {i : Ord}
    (h : Named M π i.toZFSet) (hi : i < Θ) : ∃ j < θ, up π j = i := by
  obtain ⟨j,r⟩ := height_of_named e.toMap h
  exact ⟨j,(e.lt r.top e.top).mpr (r.top_eq.trans_lt (hi.trans_eq e.top_eq.symm)),r.top_eq⟩

namespace Collapse
variable (c : Collapse M N π θ Θ D E d g T)
include c

theorem origin : π (D 0) = E 0 :=
  (c.stage 0 c.limit.pos).trans (congrArg _ c.zero)

theorem belongs {x : Z} (hx : x ∈ D 0) : x ∈ M := c.left _ (c.inside _ c.limit.pos) hx

theorem ground : Elementary (fun _ => False) (D 0) (E 0) π := by
  rw [← c.origin]
  exact Iteration.restriction c.elem c.left c.right (c.inside _ c.limit.pos)

theorem ground_mem {x : Z} (hx : x ∈ M) : x ∈ D 0 ↔ π x ∈ E 0 := by
  rw [c.elem.mem hx (c.inside _ c.limit.pos),c.origin]

theorem level (ha : a < θ) : π (rankIn (D 0) a) = rankIn (E 0) (up π a) :=
  Iteration.map_rankIn c.ground (c.zf c.limit.pos) (c.tower.zf c.tower.lim.pos).trans
    ((c.ords c.limit.pos _).mp ha)

theorem level_mem (ha : a < θ) : rankIn (D 0) a ∈ M :=
  c.belongs ((c.zf c.limit.pos).rank_mem ((c.ords c.limit.pos _).mp ha))

theorem level_iff (ha : a < θ) {x : Z} (hx : x ∈ M) :
    x ∈ rankIn (D 0) a ↔ π x ∈ rankIn (E 0) (up π a) := by
  rw [c.elem.mem hx (c.level_mem ha),c.level ha]

end Collapse
end
end UniversalDet.Limit
