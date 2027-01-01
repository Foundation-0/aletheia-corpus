import Mathlib.Tactic

/-!
# From the equation to equality — formal core (Lean 4)

A small measured piece, formalized. This file proves exact finite
identities behind the door-law measurements and states the deficiency
definitions. It makes **no claim about P vs NP**, no asymptotic claim,
and no claim about `n → ∞`. What is proved is listed in REPORT-AR.md;
what remains open (the normal/Edgeworth approximation as a theorem,
Poisson at the door, any link from `G` to P/NP separation or equality)
is stated there as open, not assumed here.
-/

namespace DoorLaw

/-- All subsets of a weight list, as lists. -/
def subsets : List ℤ → List (List ℤ)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

/-- Number of subsets whose weights sum to the target: the measured `S`. -/
def S (xs : List ℤ) (t : ℤ) : ℕ :=
  ((subsets xs).filter (fun s => s.sum = t)).length

/-- Sum of squares of the weights. -/
def sumSq (xs : List ℤ) : ℤ := (xs.map (· ^ 2)).sum

theorem subsets_length (xs : List ℤ) :
    (subsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [subsets, ih, pow_succ]
      ring

/-- The solution count never exceeds the number of subsets. -/
theorem S_le (xs : List ℤ) (t : ℤ) : S xs t ≤ 2 ^ xs.length := by
  unfold S
  calc ((subsets xs).filter (fun s => s.sum = t)).length
      ≤ (subsets xs).length := List.length_filter_le _ _
    _ = 2 ^ xs.length := subsets_length xs

/-- A planted key is always counted: if some subset hits the target,
`S ≥ 1`. This is the `1` in the Poisson-at-the-door formula
`S = 1 + Poisson(λ)`, as an exact finite statement. -/
theorem one_le_S_of_mem {xs : List ℤ} {t : ℤ} {s : List ℤ}
    (hs : s ∈ subsets xs) (hsum : s.sum = t) : 1 ≤ S xs t := by
  unfold S
  have hmem : s ∈ (subsets xs).filter (fun s => s.sum = t) :=
    List.mem_filter.mpr ⟨hs, by simp [hsum]⟩
  exact List.length_pos_of_mem hmem

/-- Total of all subset sums. -/
def totalSubsetSums (xs : List ℤ) : ℤ :=
  ((subsets xs).map List.sum).sum

/-- Exact mean identity: `2 * Σ_{subsets} sum = 2^n * Σ weights`.
Equivalently the average subset sum is `μ_c = (Σ xᵢ) / 2`, the centre
used in every door-constant session. -/
theorem two_mul_totalSubsetSums (xs : List ℤ) :
    2 * totalSubsetSums xs = (2 : ℤ) ^ xs.length * xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hmap : ((subsets xs).map (x :: ·)).map List.sum
          = (subsets xs).map (fun s => x + s.sum) := by
        rw [List.map_map]; rfl
      have hsum : ((subsets xs).map (fun s => x + s.sum)).sum
          = (2 : ℤ) ^ xs.length * x + totalSubsetSums xs := by
        simp [List.sum_map_add, List.map_const, List.sum_replicate, subsets_length, totalSubsetSums]
      simp only [totalSubsetSums, subsets, List.map_append, List.sum_append,
        List.sum_cons] 
      rw [hmap, hsum]
      have ih' := ih
      simp only [totalSubsetSums] at ih'
      rw [List.length_cons, pow_succ]
      linarith [ih']

/-- Total squared deviation of subset sums from the centre, scaled:
`Σ_{subsets} (2·sum − Σ weights)²`. -/
def devSq (xs : List ℤ) : ℤ :=
  ((subsets xs).map (fun s => (2 * s.sum - xs.sum) ^ 2)).sum

/-- **Conditional variance, exact.** For fixed weights, with each element
independently in or out,
`Σ_{subsets} (2·sum − Σx)² = 2^n · Σx²`.
Dividing by `2^n` gives `E[(2·sum − Σx)²] = Σx²`, i.e.
`Var(sum) = Σx² / 4 = σ_c²` — the corrected variance of session II,
here as a theorem rather than a measurement. The session-I error
(variance over random weights as well) is exactly the difference
between this identity and its unconditional analogue. -/
theorem devSq_eq (xs : List ℤ) :
    devSq xs = (2 : ℤ) ^ xs.length * sumSq xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hmap : ((subsets xs).map (x :: ·)).map
            (fun s => (2 * s.sum - (x :: xs).sum) ^ 2)
          = (subsets xs).map (fun s => ((2 * s.sum - xs.sum) + x) ^ 2) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro s _
        simp only [Function.comp_apply, List.sum_cons]
        ring_nf
      have hleft : (subsets xs).map
            (fun s => (2 * s.sum - (x :: xs).sum) ^ 2)
          = (subsets xs).map (fun s => ((2 * s.sum - xs.sum) - x) ^ 2) := by
        apply List.map_congr_left
        intro s _
        simp only [List.sum_cons]
        ring_nf
      have hpair : ∀ s : List ℤ,
          ((2 * s.sum - xs.sum) - x) ^ 2 + ((2 * s.sum - xs.sum) + x) ^ 2
            = 2 * (2 * s.sum - xs.sum) ^ 2 + 2 * x ^ 2 := by
        intro s; ring
      simp only [devSq, subsets, List.map_append, List.sum_append]
      rw [hleft, hmap, ← List.sum_map_add]
      have : (subsets xs).map
            (fun s => ((2 * s.sum - xs.sum) - x) ^ 2
              + ((2 * s.sum - xs.sum) + x) ^ 2)
          = (subsets xs).map
            (fun s => 2 * (2 * s.sum - xs.sum) ^ 2 + 2 * x ^ 2) :=
        List.map_congr_left (fun s _ => hpair s)
      simp only [this, List.sum_map_add, List.map_const, List.sum_replicate, subsets_length, nsmul_eq_mul]
      have ih' := ih
      simp only [devSq] at ih'
      have hmul : ((subsets xs).map
            (fun i => 2 * (2 * i.sum - xs.sum) ^ 2)).sum
          = 2 * ((subsets xs).map
            (fun s => (2 * s.sum - xs.sum) ^ 2)).sum := by
        exact List.sum_map_mul_left (l := subsets xs) (r := (2 : ℤ))
          (f := fun s => (2 * s.sum - xs.sum) ^ 2)
      rw [hmul, ih']
      simp [sumSq, subsets_length, pow_succ]
      ring

/-- If `g` divides every weight and a subset hits `t`, then `g ∣ t`.
The `g` factor of session II, exact direction: targets not divisible
by `g` have `S = 0`. -/
theorem dvd_target_of_S_pos {xs : List ℤ} {t g : ℤ}
    (hg : ∀ x ∈ xs, g ∣ x) (hS : 0 < S xs t) : g ∣ t := by
  unfold S at hS
  rw [List.length_pos_iff_exists_mem] at hS
  obtain ⟨s, hs⟩ := hS
  rw [List.mem_filter] at hs
  have hsub : ∀ y ∈ s, y ∈ xs := by
    -- every element of a subset is an element of the original list
    have key : ∀ (ys : List ℤ) (u : List ℤ), u ∈ subsets ys →
        ∀ y ∈ u, y ∈ ys := by
      intro ys
      induction ys with
      | nil =>
          intro u hu y hy
          simp [subsets] at hu
          subst hu
          simp at hy
      | cons a ys ih =>
          intro u hu y hy
          simp only [subsets, List.mem_append, List.mem_map] at hu
          rcases hu with hu | ⟨v, hv, rfl⟩
          · exact List.mem_cons_of_mem _ (ih u hu y hy)
          · simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact List.mem_cons_self _ _
            · exact List.mem_cons_of_mem _ (ih v hv y hy)
    exact key xs s hs.1
  have : g ∣ s.sum := by
    apply List.dvd_sum
    intro y hy
    exact hg y (hsub y hy)
  have hsum : s.sum = t := by simpa using hs.2
  rwa [hsum] at this

/-- Effort ceiling, finite form: the number of distinct subset sums
never exceeds the number of subsets. (The measured ceiling
`effort ≤ n·W` needs the range bound and is stated open in the report;
this is the part that is a theorem today.) -/
theorem distinct_sums_le (xs : List ℤ) :
    ((subsets xs).map List.sum).dedup.length ≤ 2 ^ xs.length := by
  calc ((subsets xs).map List.sum).dedup.length
      ≤ ((subsets xs).map List.sum).length := List.Sublist.length_le (List.dedup_sublist _)
    _ = (subsets xs).length := by simp
    _ = 2 ^ xs.length := subsets_length xs

end DoorLaw

namespace Deficiency

/-- A deficiency ratio: failures over total, as a rational in `[0,1]`
whenever `failures ≤ total` and `total > 0`. -/
def ratio (failures total : ℕ) : ℚ := failures / total

theorem ratio_nonneg (f t : ℕ) : 0 ≤ ratio f t := by
  unfold ratio
  positivity

theorem ratio_le_one {f t : ℕ} (h : f ≤ t) (ht : 0 < t) :
    ratio f t ≤ 1 := by
  unfold ratio
  rw [div_le_one (by exact_mod_cast ht)]
  exact_mod_cast h

/-- The two deficiencies, as a pair: specification (what the question
left outside) and achievement (what was not achieved inside the
declared bounds). They are independent coordinates: the second can be
zero while the first is present. -/
structure Pair where
  specification : ℚ
  achievement : ℚ

/-- Independence, witnessed: achievement zero with specification
present is a valid pair. (Question-distance `d0`: conversion `1`,
achievement deficiency `0`, specification deficiency present.) -/
theorem achievement_zero_spec_present :
    ∃ p : Pair, p.achievement = 0 ∧ 0 < p.specification :=
  ⟨⟨1 / 2, 0⟩, rfl, by norm_num⟩

/-- The governing declaration `G = (μ, γ, A, δmax, π)`, as data.
Declaring it is a definition, not a theorem about any problem class. -/
structure Declaration (Goal Inclination Archive Policy : Type) where
  μ : Inclination
  γ : Goal
  A : Archive
  δmax : ℚ
  π : Policy
  δmax_nonneg : 0 ≤ δmax
  δmax_le_one : δmax ≤ 1

/-- Acceptance inside a declaration: measured deficiency at most the
permitted deficiency fixed before the work. -/
def accepts {Goal Inclination Archive Policy : Type}
    (G : Declaration Goal Inclination Archive Policy) (δ : ℚ) : Prop :=
  δ ≤ G.δmax

end Deficiency
