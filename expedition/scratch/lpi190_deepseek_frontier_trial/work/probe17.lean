import Sym2CubicHankel.HankelMomentCone

open Lean.Grind Std
open Sym2CubicHankel

namespace Probe17

set_option maxHeartbeats 2000000

section BoundaryCM

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem bounds_sq_41_4 (s : K) (hs : s ^ 2 = 41 / 4) (hpos : 0 < s) :
    (3 : K) / 2 < s ∧ s < 7 / 2 := by
  have hposle : 0 ≤ s := by grind
  have hss : s * s = 41 / 4 := by
    have := pow2_eq s
    rw [this] at hs
    exact hs
  constructor
  · by_cases hle : s ≤ 3 / 2
    · have h1 := OrderedRing.mul_le_mul_of_nonneg_left hle hposle
      have h2 := OrderedRing.mul_le_mul_of_nonneg_left hle (show (0 : K) ≤ 3 / 2 by grind)
      grind
    · grind
  · by_cases hlt : s < 7 / 2
    · exact hlt
    · have hge : 7 / 2 ≤ s := by grind
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left hge hposle
      grind

def lawLowCM (s t : K) : List (Pt K) :=
  [((s + 3 / 2) * t / 2, -((s - 3 / 2) / 2)), ((s - 3 / 2) * t / 2, (s + 3 / 2) / 2)]

theorem lawLowCM_isLaw (s t : K) (hs : s ^ 2 = 41 / 4) (hpos : 0 < s)
    (hst : s * t = 1) (htpos : 0 < t) : IsLaw (lawLowCM s t) := by
  have hb := bounds_sq_41_4 s hs hpos
  constructor
  · intro p hp
    simp only [lawLowCM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]
      have hn : 0 < (s + 3 / 2) * t / 2 := by
        have h1 : 0 < s + 3 / 2 := by grind
        have h2 : 0 < (s + 3 / 2) * t := OrderedRing.mul_pos h1 htpos
        have h3 : 0 < (2 : K) := by grind
        grind
      grind
    · rw [h]
      have hn : 0 < (s - 3 / 2) * t / 2 := by
        have h1 : 0 < s - 3 / 2 := by grind
        have h2 : 0 < (s - 3 / 2) * t := OrderedRing.mul_pos h1 htpos
        have h3 : 0 < (2 : K) := by grind
        grind
      grind
  constructor
  · intro p hp
    simp only [lawLowCM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]
      constructor <;> grind
    · rw [h]
      constructor <;> grind
  · unfold lawLowCM mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem lawLowCM_moments (s t : K) (hs : s ^ 2 = 41 / 4)
    (hst : s * t = 1) :
    mom (lawLowCM s t) 0 = 1 ∧ mom (lawLowCM s t) 1 = 0 ∧ mom (lawLowCM s t) 2 = 2
      ∧ mom (lawLowCM s t) 3 = 3 ∧ mom (lawLowCM s t) 4 = 17 / 2 := by
  unfold lawLowCM mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

end BoundaryCM

end Probe17
