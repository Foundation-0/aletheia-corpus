import Sym2CubicHankel.HankelMomentCone

open Lean.Grind Std
open Sym2CubicHankel

namespace Probe14

def lawNC : List (Pt Rat) := [((5 : Rat) / 12, -1), ((8 : Rat) / 15, (1 : Rat)/2), ((1 : Rat)/20, 3)]

#check List.not_mem_nil

example (p : Pt Rat) (hp : p ∈ lawNC) : 0 ≤ p.1 := by
  simp only [lawNC] at hp
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hp
  rcases hp with h | h | h
  · rw [h]; grind
  · rw [h]; grind
  · rw [h]; grind

theorem lawNC_mom0 : mom lawNC 0 = 1 := by
  unfold lawNC mom
  simp only [List.map_cons, List.map_nil, sumL, sumL_nil]
  grind

theorem lawNC_mom : mom lawNC 0 = 1 ∧ mom lawNC 1 = 0 ∧ mom lawNC 2 = 1 ∧ mom lawNC 3 = 1 ∧ mom lawNC 4 = 9/2 := by
  unfold lawNC mom
  simp only [List.map_cons, List.map_nil, sumL, sumL_nil]
  grind

end Probe14
