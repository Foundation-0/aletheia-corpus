import Door29.Normals
import Door29.Gram

/-! # Deleting summands vanishing on every restricted direction -/

namespace Door25.Lower

open Lean.Grind Semiring
open AddCommMonoid (zero_add)
open Door25.LA Door25.Pivot

variable {K : Type} [Field K] {n m d : Nat}

def sumOn {ι : Type} (f : ι → K) : List ι → K
  | [] => 0
  | i :: l => f i + sumOn f l

theorem sumOn_map {ι κ : Type} (f : ι → K) (g : κ → ι) (l : List κ) :
    sumOn f (l.map g) = sumOn (fun i => f (g i)) l := by
  induction l <;> simp_all only [List.map_nil, List.map_cons, sumOn]

theorem sumOn_get {ι : Type} (f : ι → K) (l : List ι) :
    sumOn f l = fsum (fun i => f (l.get i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sumOn, ih]
    rfl

theorem sumOn_range (f : Fin m → K) : sumOn f (List.finRange m) = fsum f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.finRange_succ, sumOn, sumOn_map, ih, fsum]

theorem sumOn_filter (f : Fin m → K) (s : List (Fin m)) (zero : ∀ i ∈ s, f i = 0)
    (l : List (Fin m)) :
    sumOn f (l.filter (fun i => !decide (i ∈ s))) = sumOn f l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp only [List.filter_cons, h, decide_true, Bool.not_true, Bool.false_eq_true,
        ite_false, ih, sumOn, zero i h, zero_add]
    · simp only [List.filter_cons, h, decide_false, Bool.not_false, ite_true, sumOn, ih]

theorem erase_sum (f : Fin m → K) (s : List (Fin m)) (zero : ∀ i ∈ s, f i = 0) :
    fsum (fun j => f ((outside s).get j)) = fsum f := by
  rw [← sumOn_get, outside, sumOn_filter f s zero, sumOn_range]

theorem nodup_map {b : Fin n → Fin m} (inj : ∀ i j, b i = b j → i = j)
    {s : List (Fin n)} (hs : s.Nodup) : (s.map b).Nodup := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨ni, ns⟩ := List.nodup_cons.mp hs
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih ns⟩
    intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    exact ni ((inj j i e) ▸ hj)

/-- Reindex the surviving terms by the complement of the killed list. -/
theorem erase_slice (x y : Fin m → Fin n → K) (a : Fin m → K)
    (s : List (Fin m)) (zero : ∀ i ∈ s, a i = 0) :
    slice (fun j => x ((outside s).get j)) (fun j => y ((outside s).get j))
      (fun j => a ((outside s).get j)) = slice x y a := by
  apply Sq.ext
  intro i j
  exact erase_sum (fun k => a k * (x k i * y k j)) s
    (fun k hk => by rw [zero k hk, zero_mul])

theorem erase_frame {x y : Fin m → Fin n → K} {a : Fin d → Fin m → K} {D : Fin d → Sq K n}
    (h : SliceFrame x y a D) (s : List (Fin m)) (zero : ∀ i, ∀ j ∈ s, a i j = 0) :
    SliceFrame (fun j => x ((outside s).get j)) (fun j => y ((outside s).get j))
      (fun i j => a i ((outside s).get j)) D := by
  constructor
  · intro i
    rw [erase_slice x y (a i) s (zero i)]
    exact h.left i
  · intro i
    rw [erase_slice x y (a i) s (zero i)]
    exact h.right i
  · intro i j ij
    rw [erase_slice x y (a i) s (zero i), erase_slice x y (a j) s (zero j)]
    exact h.cross i j ij

end Door25.Lower
