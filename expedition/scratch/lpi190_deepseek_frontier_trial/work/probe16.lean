import Sym2CubicHankel.HankelMomentCone

open Lean.Grind Std
open Sym2CubicHankel

namespace Probe16

set_option maxHeartbeats 2000000

section Boundary

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem bounds_sq_five (s : K) (hs : s ^ 2 = 5) (hpos : 0 < s) : 1 < s ∧ s < 3 := by
  have hposle : 0 ≤ s := by grind
  have hss : s * s = 5 := by
    have := pow2_eq s
    rw [this] at hs
    exact hs
  constructor
  · by_cases hle : s ≤ 1
    · have hm := OrderedRing.mul_le_mul_of_nonneg_right hle hposle
      have hm2 : s * s ≤ 1 * s := hm
      rw [hss] at hm2
      grind
    · grind
  · by_cases hle : s < 3
    · exact hle
    · have h3 : 3 ≤ s := by grind
      have hm := OrderedRing.mul_le_mul_of_nonneg_left h3 hposle
      have hm2 : s * 3 ≤ s * s := hm
      rw [hss] at hm2
      grind

def lawLowNC (s t : K) : List (Pt K) :=
  [((s + 1) * t / 2, -((s - 1) / 2)), ((s - 1) * t / 2, (s + 1) / 2)]

theorem lawLowNC_isLaw (s t : K) (hs : s ^ 2 = 5) (hpos : 0 < s)
    (hst : s * t = 1) (htpos : 0 < t) : IsLaw (lawLowNC s t) := by
  have hb := bounds_sq_five s hs hpos
  have hspos : 0 ≤ s := by grind
  constructor
  · intro p hp
    simp only [lawLowNC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]
      have hn : 0 < (s + 1) * t / 2 := by
        have h1 : 0 < s + 1 := by grind
        have h2 : 0 < (s + 1) * t := OrderedRing.mul_pos h1 htpos
        -- /2
        have h3 : 0 < (2 : K) := by grind
        -- use div = mul inv? avoid: maybe grind knows div positivity? 
        grind
      grind
    · rw [h]
      have hn : 0 < (s - 1) * t / 2 := by
        have h1 : 0 < s - 1 := by grind
        have h2 : 0 < (s - 1) * t := OrderedRing.mul_pos h1 htpos
        have h3 : 0 < (2 : K) := by grind
        grind
      grind
  constructor
  · intro p hp
    simp only [lawLowNC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]
      constructor <;> grind
    · rw [h]
      constructor <;> grind
  · unfold lawLowNC mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem lawLowNC_moments (s t : K) (hs : s ^ 2 = 5)
    (hst : s * t = 1) :
    mom (lawLowNC s t) 0 = 1 ∧ mom (lawLowNC s t) 1 = 0 ∧ mom (lawLowNC s t) 2 = 1
      ∧ mom (lawLowNC s t) 3 = 1 ∧ mom (lawLowNC s t) 4 = 2 := by
  unfold lawLowNC mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

end Boundary

end Probe16
