import Literature.Bits
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}

structure Room (D I U P H Y : Z) : Prop where
  zf : ModelsZF D
  base : IsMeasure D I U
  old : Y ∈ D
  hull : Hull H Y
  mapH : P ∈ H
  fn : IsFunc (Cantor D) I P
  ordH : I ∈ H
  cond : pos D U P ∈ H
  space : powers D (pos D U P) ∈ Y
  omega : omegaZ ∈ H

namespace Room
variable (r : Room D I U P H Y)
include r

theorem prior (a : A ∈ H) : A ∈ D := r.zf.trans _ r.old (r.hull.sub a)

theorem basic (a : i ∈ omegaZ) : i ∈ H := by
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  exact r.hull.nat r.omega n

end Room


def target (Q : Z) := omegaZ.sep fun i => ∃ n ∈ omegaZ, ∀ y ∈ ev Q n, i ∈ y

def Approaches (z x : Z) := ∀ i ∈ omegaZ, ∃ n : ℕ, ∀ k : ℕ, n ≤ k →
  (i ∈ ev z (natZ k) ↔ i ∈ x)

theorem target_real (m : ModelsZF D) (q : Q ∈ D) : target Q ∈ Cantor D := by
  have o := m.omega_mem
  exact mem_powers.mpr ⟨Rel.sep m o (by model),sep_subset⟩

theorem Room.approaches (r : Room D I U P H Y) (q : Chain D (pos D U P) H T Q)
    (j : ∀ n : ℕ, ev z (natZ n) ∈ ev Q (natZ n)) : Approaches z (target Q) := by
  intro i a
  have d := bits_dense r.zf r.base (r.prior r.mapH) r.fn (r.prior (r.basic a))
  have b := bits_in r.hull r.cond (r.basic a) (r.hull.trans _ r.space (mem_sep.mp d).1)
  obtain ⟨n,A,_,e,s⟩ := q.2.2.2.2 _ b d
  refine ⟨n,fun k l => ?_⟩
  rcases (mem_sep.mp e).2 with v|v
  · exact iff_of_true (v _ (s (q.down l (j k))))
      (mem_sep.mpr ⟨a,_,natZ_in_omega n,fun _ y => v _ (s y)⟩)
  refine iff_of_false (v _ (s (q.down l (j k)))) ?_
  intro w
  obtain ⟨u,t,y⟩ := (mem_sep.mp w).2
  obtain ⟨m,rfl⟩ := omegaZ_cases t
  exact v _ (s (q.down (Nat.le_max_left n m) (j _))) (y _ (q.down (Nat.le_max_right n m) (j _)))

end Fusion

end
end UniversalDet.Literature
