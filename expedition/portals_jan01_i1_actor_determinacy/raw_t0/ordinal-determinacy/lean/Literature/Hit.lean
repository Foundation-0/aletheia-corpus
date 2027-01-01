import Literature.Expressions
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {α : Type} {j' : Z → Z}

def graph (a : Unary D) := graphOn (Cantor D) a.val
def image (j : Z → Z) (x : Z) (a : Unary D) := ev (j (graph a)) x

theorem old (m : ModelsZF D) (a : Unary D) : graph a ∈ D :=
  graph_mem m (cantor_mem m) a.code

structure Hit (D N I U P G : Z) (j : Z → Z) (x : Z) : Prop extends Source D I U P G where
  trans : N.IsTransitive
  elem : Elementary (fun _ => False) D N j
  meets : ∀ A ∈ G, x ∈ j A

namespace Hit
variable (h : Hit D N I U P G j' x)
include h

theorem point : x ∈ j' (Cantor D) := h.meets _ h.toSource.ultra.unit

theorem unique (a : Unary D) : ∃! y, pair x y ∈ j' (graph a) := by
  have m := h.zf
  have c := cantor_mem m
  have e := old m a
  have p : Expressible (fun W (v : Fin 2 → Z) =>
      ∀ y ∈ v 0, ∃ z ∈ W, pair y z ∈ v 1 ∧ ∀ t ∈ W, pair y t ∈ v 1 → t = z) := by firstOrder
  have eq := (p.transfer h.elem m.trans h.trans ![Cantor D, graph a]
    (by intro i; fin_cases i; exact c; exact e)).mp
  have r : ∀ y ∈ Cantor D, ∃ z ∈ D, pair y z ∈ graph a ∧ ∀ t ∈ D, pair y t ∈ graph a → t = z :=
    fun y b => ⟨_,a.code.val (mem_powers.mp b).1,pair_graphOn.mpr ⟨b,rfl⟩,
      fun _ _ l => (pair_graphOn.mp l).2⟩
  obtain ⟨z,_,l,w⟩ := eq r x h.point
  exact ⟨z,l,fun _ t => w _ (snd_in h.trans (h.trans _ (h.elem.maps e) t)) t⟩

theorem check (a : Unary D) :
    checkApp (j' (graph a)) x = image j' x a := checked (h.unique a)

theorem in_target (a : Unary D) : image j' x a ∈ N := by
  rw [← h.check]
  have r := h.elem.maps (cantor_mem h.zf)
  exact app_old h.trans (h.elem.maps (old h.zf a)) (h.trans _ r h.point)

theorem hit_iff (b : B ∈ powers D (Cantor D)) : B ∈ G ↔ x ∈ j' B := by
  refine ⟨h.meets _,?_⟩
  intro k
  by_contra bad
  have t := h.meets _ ((h.toSource.ultra.decides _ b).resolve_left bad)
  have p : Expressible (fun _ (v : Fin 2 → Z) => ∀ y ∈ v 0, y ∉ v 1) := by firstOrder
  have d := (mem_powers.mp b).1
  have m := h.zf
  exact (p.transfer h.elem m.trans h.trans ![Cantor D \ B,B]
    (by intro i; fin_cases i; exact m.difference (cantor_mem m) d; exact d)).mp
    (fun _ l => (mem_sdiff.mp l).2) _ t k

theorem ground (z : Z) (u : z ∈ D) : image j' x (Unary.ground u) = j' z := by
  have m := h.zf
  have p : Expressible (fun _ (v : Fin 3 → Z) => ∀ y ∈ v 0, pair y (v 1) ∈ v 2) := by firstOrder
  have t := (p.transfer h.elem m.trans h.trans ![Cantor D,z,graph (Unary.ground u)]
    (by intro i; fin_cases i; exact cantor_mem m; exact u; exact old m _)).mp
    (fun _ r => pair_graphOn.mpr ⟨r,rfl⟩) x h.point
  obtain ⟨_,l,w⟩ := h.unique (Unary.ground u)
  exact (unique_app l w).trans (w _ t).symm

end Hit

end Pullback

end
end UniversalDet.Literature
