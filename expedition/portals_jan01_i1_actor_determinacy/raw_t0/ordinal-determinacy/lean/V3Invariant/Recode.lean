import V3Invariant.Atoms
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Referee
namespace Hereditarily
variable {h q r E₀ t Q L₀ : Z}

def Upper (P R p : Z) := P.sep fun q=>relates R p q

theorem Upper.fn (m : ModelsZF M) (a : P ∈ M) (r : R ∈ M) : Fn M (Upper P R) := by
  unfold Upper relates
  model

theorem Upper.le (b : Forcing.Base M P R) (a : q ∈ P) :
    Upper P R q ⊆ Upper P R p ↔ relates R p q := by
  refine ⟨fun h=>(mem_sep.mp (h (mem_sep.mpr ⟨a,b.order.refl _ a⟩))).2,?_⟩
  intro h x j
  exact mem_sep.mpr ⟨(mem_sep.mp j).1,b.order.trans _ _ _ h (mem_sep.mp j).2⟩

theorem Upper.atomless (b : Forcing.Base M P R) (h : ∀ p ∈ P, ¬Atom P R p) :
    Atomless (im P (Upper P R)) := by
  intro a i
  obtain ⟨p,e,rfl⟩ := im_iff.mp i
  have n := h p e
  unfold Atom at n
  push Not at n
  obtain ⟨q,j,u,r,v,w,t⟩ := n
  refine ⟨_,im_iff.mpr ⟨_,j,rfl⟩,_,im_iff.mpr ⟨_,v,rfl⟩,
    (Upper.le b e).mpr u,(Upper.le b e).mpr w,?_⟩
  rintro ⟨z,i,l,k⟩
  obtain ⟨x,a,rfl⟩ := im_iff.mp i
  exact t _ a ((Upper.le b j).mp l) ((Upper.le b v).mp k)

theorem Upper.rev (b : Forcing.Base M P R) (g : Generic M P R G) :
    RevGen M (im P (Upper P R)) (im G (Upper P R)) := by
  obtain ⟨p,a⟩ := g.nonempty
  have u : im G (Upper P R) ⊆ im P (Upper P R) := by
    intro x i
    obtain ⟨q,j,rfl⟩ := im_iff.mp i
    exact im_iff.mpr ⟨_,g.cond _ j,rfl⟩
  refine ⟨⟨_,im_iff.mpr ⟨_,a,rfl⟩⟩,fun _ h=>u h,?_,?_,?_⟩
  · intro x i y j k
    obtain ⟨q,h,rfl⟩ := im_iff.mp i
    obtain ⟨r,e,rfl⟩ := im_iff.mp j
    exact im_iff.mpr ⟨_,g.upward _ h _ e ((Upper.le b e).mp (reverse_mem.mp k).2.2),rfl⟩
  · intro x i y j
    obtain ⟨q,h,rfl⟩ := im_iff.mp i
    obtain ⟨r,e,rfl⟩ := im_iff.mp j
    obtain ⟨z,k,w,t⟩ := g.directed _ h _ e
    have d := u (im_iff.mpr ⟨_,k,rfl⟩)
    exact ⟨_,im_iff.mpr ⟨_,k,rfl⟩,reverse_mem.mpr
      ⟨d,u i,(Upper.le b (g.cond _ h)).mpr w⟩,reverse_mem.mpr
      ⟨d,u j,(Upper.le b (g.cond _ e)).mpr t⟩⟩
  intro D j z
  have m := b.model
  have e := b.order.conditions
  have f := b.order.order
  have d : P.sep (fun x=>Upper P R x ∈ D) ∈ M := Rel.sep m e (by unfold Upper relates; model)
  obtain ⟨q,h,i⟩ := b.meet g d fun x i=>by
    have w := g.cond _ i
    obtain ⟨y,v,t⟩ := z.2.1 _ (im_iff.mpr ⟨_,w,rfl⟩)
    obtain ⟨r,l,rfl⟩ := im_iff.mp (z.1 _ v)
    exact ⟨_,mem_sep.mpr ⟨l,v⟩,(Upper.le b w).mp (reverse_mem.mp t).2.2⟩
  exact ⟨_,im_iff.mpr ⟨_,h,rfl⟩,(mem_sep.mp i).2⟩

theorem Upper.lists (b : Forcing.Base M P R) (s : Lists M omegaZ P) (a : P.Nonempty) :
    Lists M omegaZ (im P (Upper P R)) := by
  have m := b.model
  have c := im_count m (Tower.count_of_lists m b.order.conditions (fun _ i=>i) s)
    (Upper.fn m b.order.conditions b.order.order)
  rcases (TA.small_iff.mp c).2.2 with t|⟨f,i,j,h⟩
  · obtain ⟨x,e⟩ := a
    exact (t ⟨_,im_iff.mpr ⟨_,e,rfl⟩,rfl⟩).elim
  exact ⟨_,i,isFunc_unique j,h⟩

theorem Upper.eq (b : Forcing.Base M P R) (g : Generic M P R G) :
    extension M G = extension M (im G (Upper P R)) := by
  have c := Upper.rev b g
  have v := revBase b.model (im_mem b.model b.order.conditions
    (Upper.fn b.model b.order.conditions b.order.order))
  have j := v.zf c
  have d := v.ground c b.order.conditions
  have q := v.ground c b.order.order
  have y := v.generic_mem c
  have e : G = P.sep (fun z=>Upper P R z ∈ im G (Upper P R)) := by
    ext z
    rw [mem_sep]
    refine ⟨fun i=>⟨g.cond _ i,im_iff.mpr ⟨_,i,rfl⟩⟩,?_⟩
    rintro ⟨i,w⟩
    obtain ⟨x,u,t⟩ := im_iff.mp w
    exact g.upward _ u _ i ((Upper.le b i).mp (by rw [t]))
  have h : G ∈ extension M (im G (Upper P R)) := by
    nth_rw 2 [e]
    exact Rel.sep j d (p:=fun z=>Upper P R z ∈ im G (Upper P R)) (by unfold Upper relates; model)
  exact le_antisymm (extension_inside j (v.ground c) h)
    (extension_inside (b.zf g) (b.ground g) (im_mem (b.zf g) (b.generic_mem g)
      (Upper.fn (b.zf g) (b.ground g b.order.conditions) (b.ground g b.order.order))))

end Hereditarily
end
end V3Invariant
