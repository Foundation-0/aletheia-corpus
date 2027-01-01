import Erdos1183.CleanYReads
import Erdos1183.CleanYClass

/-!
Build a concrete supermask gate from its physical W positions.
The family of first-conditioned slab variables is chosen by the
plane. The resulting mask and all observation scopes are canonical.
-/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth
open scoped Classical
noncomputable section

variable {W : Type} {Ω M D G : Type*} {Λ : G → Type*} {J n : ℕ}
    [Fintype G] [DecidableEq D] [DecidableEq W] [DecidableEq G]
    [∀ g, DecidableEq (Λ g)] {p : Plane W G Λ D J n}

structure Row (p : Plane W G Λ D J n) (Ω M : Type*) where
  size : ℕ
  height : ℕ
  short : height ≤ 2*J
  scale : Schedule.Scale J height size (Growth.budget height)
  key : Fin size → W
  main : Fin size → M
  double : Double (p.coarse ∘ key)
  word : Ω → Word size
  target : Ω → Word size

namespace Row
variable (a : p.Row Ω M)

def mask (y : Draws W Λ) := univ.filter fun i => y ∈ p.takes (a.key i)

omit [DecidableEq W] [DecidableEq G] [∀ g, DecidableEq (Λ g)] in
theorem hit (y : Draws W Λ) (i : Fin a.size) :
    i ∈ a.mask y ↔ y ∈ p.takes (a.key i) :=
  mem_filter.trans (and_iff_right (mem_univ _))

def gate : Opening.Gate Ω W M (Index W Λ) (Letter W Λ) J where
  size := a.size
  height := a.height
  R := Growth.budget a.height
  scale := a.scale
  key := a.key
  main := a.main
  parts := Fintype.card (Used (p.coarse ∘ a.key))
  part := label (p.coarse ∘ a.key)
  onto := label_onto _
  double := label_double a.double
  q := grouped (label (p.coarse ∘ a.key)) (p.points ∘ a.key)
  mask := a.mask
  read i := by
    intro x y he
    dsimp only
    rw [propext (a.hit x i),propext (a.hit y i)]
    exact p.reads (a.key i) x y fun z hz => he z (in_group _ _ _ hz)
  sep := (label_projects (p.projects a.key)).groups univ
  word := a.word
  target := a.target

theorem scope_eq : a.gate.scope = univ.biUnion (p.points ∘ a.key) :=
  grouped_all _ _

theorem positive : a.gate.scope.Nonempty := by
  have hi : 0 < a.size := by
    exact Nat.cast_pos.mp (show 0 < (a.size:ℝ) from zero_lt_one.trans_le a.gate.positive)
  let i : Fin a.size := ⟨0,hi⟩
  rw [a.scope_eq]
  exact ⟨_,mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ none)⟩⟩

theorem small : a.gate.scope.card ≤ (J+1)*a.size := by
  rw [a.scope_eq]
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => J+1)
    (fun i _ => p.finite (a.key i))).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]

theorem incident {z : Index W Λ} (h : z ∈ a.gate.scope) :
    ∃ w ∈ univ.image a.key, w ∈ p.piece z := by
  rw [a.scope_eq] at h
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp h
  exact ⟨a.key i,mem_image_of_mem _ hi,p.touches hh⟩

variable [Fintype W] [∀ g, Fintype (Λ g)]

theorem marginal (r : p.Kernel Ω) (x : Ω) :
    (a.gate.row x).Marginals (r.law x) (Schedule.Zrate J) := by
  intro i
  have he : {y | i ∈ (a.gate.row x).mask y} = p.takes (a.key i) :=
    Set.ext (fun y => a.hit y i)
  rw [he]
  exact r.marginal _ _

end Row
end
end Erdos1183.Near.Remote.Plane
