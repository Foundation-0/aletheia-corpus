import Ising.Shared.Criticality.BubbleDivergence.ReflSwitch
import Ising.Shared.Criticality.BubbleDivergence.LatticeDefs

/-!
# Bubble divergence, stage S9b (L7): diagonal monotonicity of the two-point function

Everything in this file is proved from the site-plane Messager–Miracle-Solé inequality
`bubble_siteplane_mms` (a corollary of the reflected switching lemma) and the lattice reflection
structures `bubble_latticeRS`:

* `bubble_gibbs_refl_le`: site-plane monotonicity in a symmetric finite region of the lattice,
  for any lattice reflection with a height function;
* `bubble_diag_twoPoint_refl_le`: the same in infinite volume (regions `Λ_K ∪ θ Λ_K`);
* `bubble_twoPoint_diag_le`, `bubble_twoPoint_antidiag_le` (referee L7): monotonicity across
  the diagonal site planes `x_i - x_j = c` and `x_i + x_j = c` (reflections `bubbleDiagRefl`,
  `bubbleAntiRefl`);
* `bubble_twoPoint_cone_ge` (referee L7): `g(|x|₁) ≤ G(x)` on the cone `|x₁|, |x₂| ≤ x₀`, by
  induction on `|x₁| + |x₂|`.
-/

open Filter Topology

namespace Ising3D

/-- **Site-plane Messager–Miracle-Solé on the lattice**, finite volume: for a lattice
reflection `θ` with height function `p` (as in `bubble_latticeRS`) and a finite region
invariant under `θ`, `⟨σ_o σ_{θ x}⟩ ≤ ⟨σ_o σ_x⟩` for `o, x` strictly on the same side. -/
theorem bubble_gibbs_refl_le (θ : Site → Site) (hθ : Function.Involutive θ) (p : Site → ℤ)
    (hp : ∀ x, p (θ x) = -p x) (hfix : ∀ x, p x = 0 → θ x = x)
    (hstep : ∀ x d, |p (x + unitVec d) - p x| ≤ 1)
    (hbond : ∀ x d, ∃ d', θ (x + unitVec d) = θ x + unitVec d' ∨
      θ (x + unitVec d) + unitVec d' = θ x)
    (Λ : Finset Site) (hΛ : ∀ x ∈ Λ, θ x ∈ Λ) (β : ℝ) (hβ : 0 ≤ β) (o x : Site)
    (ho : o ∈ Λ) (hx : x ∈ Λ) (hpo : p o < 0) (hpx : p x < 0) :
    gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S o * spin S (θ x)) ≤
      gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S o * spin S x) := by
  rw [gibbs_eq_graphGibbs, gibbs_eq_graphGibbs]
  exact bubble_siteplane_mms (bubble_latticeRS θ hθ p hp hfix hstep hbond Λ hΛ) β hβ o x
    (Finset.mem_filter.2 ⟨ho, hpo⟩) (Finset.mem_filter.2 ⟨hx, hpx⟩)

/-- **Messager–Miracle-Solé in infinite volume for a lattice reflection.** Let `θ` be a lattice
reflection with height function `p` (as in `bubble_gibbs_refl_le`) which moves the cubes by a
bounded amount `r`. If the origin and `x` are strictly on the negative side of the plane
`p = 0`, then `G(θ x) ≤ G(x)`. -/
theorem bubble_diag_twoPoint_refl_le (θ : Site → Site) (hθ : Function.Involutive θ)
    (p : Site → ℤ) (hp : ∀ x, p (θ x) = -p x) (hfix : ∀ x, p x = 0 → θ x = x)
    (hstep : ∀ x d, |p (x + unitVec d) - p x| ≤ 1)
    (hbond : ∀ x d, ∃ d', θ (x + unitVec d) = θ x + unitVec d' ∨
      θ (x + unitVec d) + unitVec d' = θ x)
    (r : ℕ) (hr : ∀ (K : ℕ) (y : Site), y ∈ cube K → θ y ∈ cube (K + r))
    (β : ℝ) (hβ : 0 ≤ β) (x : Site) (hp0 : p 0 < 0) (hpx : p x < 0) :
    twoPoint β (θ x) ≤ twoPoint β x := by
  set Λ : ℕ → Finset Site := fun n ↦ cube n ∪ (cube n).image θ with hΛ
  have hinv : ∀ n, ∀ y ∈ Λ n, θ y ∈ Λ n := by
    intro n y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem θ hy)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      rw [hθ z]
      exact Finset.mem_union_left _ hz
  have h₁ : ∀ n, cube n ⊆ Λ n := fun n ↦ Finset.subset_union_left
  have h₂ : ∀ n, Λ n ⊆ cube (n + r) := fun n ↦
    Finset.union_subset (cube_subset_cube (Nat.le_add_right n r))
      (Finset.image_subset_iff.2 fun y hy ↦ hr n y hy)
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube {0, x}
  refine le_of_tendsto_of_tendsto (tendsto_twoPoint_of_sandwich β hβ _ Λ r h₁ h₂)
    (tendsto_twoPoint_of_sandwich β hβ x Λ r h₁ h₂) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h0 : (0 : Site) ∈ Λ n := h₁ n (cube_subset_cube hn (hn₀ (by simp)))
  have hxΛ : x ∈ Λ n := h₁ n (cube_subset_cube hn (hn₀ (by simp)))
  exact bubble_gibbs_refl_le θ hθ p hp hfix hstep hbond (Λ n) (hinv n) β hβ 0 x h0 hxΛ hp0 hpx

/-! ### The diagonal reflections -/

/-- The `i`-th coordinate of the reflection in the plane `x_i - x_j = c`. -/
theorem bubbleDiagRefl_apply_fst {i j : Fin 3} (hij : i ≠ j) (c : ℤ) (x : Site) :
    bubbleDiagRefl i j c x i = x j + c := by
  simp [bubbleDiagRefl, Function.update_of_ne hij]

/-- The `j`-th coordinate of the reflection in the plane `x_i - x_j = c`. -/
theorem bubbleDiagRefl_apply_snd (i j : Fin 3) (c : ℤ) (x : Site) :
    bubbleDiagRefl i j c x j = x i - c := by
  simp [bubbleDiagRefl]

/-- The reflection in the plane `x_i - x_j = c` does not change the other coordinates. -/
theorem bubbleDiagRefl_apply_of_ne {i j l : Fin 3} (hi : l ≠ i) (hj : l ≠ j) (c : ℤ)
    (x : Site) : bubbleDiagRefl i j c x l = x l := by
  simp [bubbleDiagRefl, Function.update_of_ne hi, Function.update_of_ne hj]

/-- The reflection in the plane `x_i - x_j = c` is an involution. -/
theorem bubbleDiagRefl_involutive {i j : Fin 3} (hij : i ≠ j) (c : ℤ) :
    Function.Involutive (bubbleDiagRefl i j c) := by
  intro x
  funext l
  by_cases hi : l = i
  · subst hi
    rw [bubbleDiagRefl_apply_fst hij, bubbleDiagRefl_apply_snd]
    ring
  · by_cases hj : l = j
    · subst hj
      rw [bubbleDiagRefl_apply_snd, bubbleDiagRefl_apply_fst hij]
      ring
    · rw [bubbleDiagRefl_apply_of_ne hi hj, bubbleDiagRefl_apply_of_ne hi hj]

/-- The reflection in the plane `x_i - x_j = c` turns unit steps in the direction `i` into unit
steps in the direction `j`. -/
theorem bubbleDiagRefl_add_unitVec_fst {i j : Fin 3} (hij : i ≠ j) (c : ℤ) (x : Site) :
    bubbleDiagRefl i j c (x + unitVec i) = bubbleDiagRefl i j c x + unitVec j := by
  funext l
  by_cases hi : l = i
  · subst hi
    simp [bubbleDiagRefl_apply_fst hij, unitVec, hij, Ne.symm hij]
  · by_cases hj : l = j
    · subst hj
      simp [bubbleDiagRefl_apply_snd, unitVec]
      ring
    · simp [bubbleDiagRefl_apply_of_ne hi hj, unitVec, hi, hj]

/-- The reflection in the plane `x_i - x_j = c` turns unit steps in the direction `j` into unit
steps in the direction `i`. -/
theorem bubbleDiagRefl_add_unitVec_snd {i j : Fin 3} (hij : i ≠ j) (c : ℤ) (x : Site) :
    bubbleDiagRefl i j c (x + unitVec j) = bubbleDiagRefl i j c x + unitVec i := by
  funext l
  by_cases hi : l = i
  · subst hi
    simp [bubbleDiagRefl_apply_fst hij, unitVec]
    ring
  · by_cases hj : l = j
    · subst hj
      simp [bubbleDiagRefl_apply_snd, unitVec, hij, Ne.symm hij]
    · simp [bubbleDiagRefl_apply_of_ne hi hj, unitVec, hi, hj]

/-- The reflection in the plane `x_i - x_j = c` commutes with unit steps in the directions
other than `i` and `j`. -/
theorem bubbleDiagRefl_add_unitVec_of_ne {i j d : Fin 3} (hij : i ≠ j) (hi : d ≠ i)
    (hj : d ≠ j) (c : ℤ) (x : Site) :
    bubbleDiagRefl i j c (x + unitVec d) = bubbleDiagRefl i j c x + unitVec d := by
  funext l
  by_cases hli : l = i
  · subst hli
    simp [bubbleDiagRefl_apply_fst hij, unitVec, Ne.symm hi, Ne.symm hj]
  · by_cases hlj : l = j
    · subst hlj
      simp [bubbleDiagRefl_apply_snd, unitVec, Ne.symm hi, Ne.symm hj]
    · simp [bubbleDiagRefl_apply_of_ne hli hlj, unitVec]

/-- The reflection in the plane `x_i - x_j = c` maps the cube `Λ_K` into `Λ_{K + |c|}`. -/
theorem bubbleDiagRefl_mem_cube {i j : Fin 3} (hij : i ≠ j) (c : ℤ) (K : ℕ) (y : Site)
    (hy : y ∈ cube K) : bubbleDiagRefl i j c y ∈ cube (K + c.natAbs) := by
  rw [mem_cube_iff_abs_le] at hy ⊢
  intro l
  have hi := hy i
  have hj := hy j
  have hl := hy l
  rw [abs_le] at hi hj hl ⊢
  push_cast
  have hc := abs_le.1 (le_refl |c|)
  by_cases hli : l = i
  · subst hli
    rw [bubbleDiagRefl_apply_fst hij]
    constructor <;> linarith [hc.1, hc.2]
  · by_cases hlj : l = j
    · subst hlj
      rw [bubbleDiagRefl_apply_snd]
      constructor <;> linarith [hc.1, hc.2]
    · rw [bubbleDiagRefl_apply_of_ne hli hlj]
      constructor <;> linarith [hc.1, hc.2, abs_nonneg c]

/-- The mirror image of `x` in the plane `y_i - y_j = x_i - x_j + 1`. -/
theorem bubbleDiagRefl_self {i j : Fin 3} (hij : i ≠ j) (x : Site) :
    bubbleDiagRefl i j (x i - x j + 1) x = x + unitVec i - unitVec j := by
  funext l
  by_cases hi : l = i
  · subst hi
    simp [bubbleDiagRefl_apply_fst hij, unitVec, hij]
    ring
  · by_cases hj : l = j
    · subst hj
      simp [bubbleDiagRefl_apply_snd, unitVec, Ne.symm hij]
      ring
    · simp [bubbleDiagRefl_apply_of_ne hi hj, unitVec, hi, hj]

/-! ### The anti-diagonal reflections -/

/-- The `i`-th coordinate of the reflection in the plane `x_i + x_j = c`. -/
theorem bubbleAntiRefl_apply_fst {i j : Fin 3} (hij : i ≠ j) (c : ℤ) (x : Site) :
    bubbleAntiRefl i j c x i = c - x j := by
  simp [bubbleAntiRefl, Function.update_of_ne hij]

/-- The `j`-th coordinate of the reflection in the plane `x_i + x_j = c`. -/
theorem bubbleAntiRefl_apply_snd (i j : Fin 3) (c : ℤ) (x : Site) :
    bubbleAntiRefl i j c x j = c - x i := by
  simp [bubbleAntiRefl]

/-- The reflection in the plane `x_i + x_j = c` does not change the other coordinates. -/
theorem bubbleAntiRefl_apply_of_ne {i j l : Fin 3} (hi : l ≠ i) (hj : l ≠ j) (c : ℤ)
    (x : Site) : bubbleAntiRefl i j c x l = x l := by
  simp [bubbleAntiRefl, Function.update_of_ne hi, Function.update_of_ne hj]

/-- The reflection in the plane `x_i + x_j = c` is an involution. -/
theorem bubbleAntiRefl_involutive {i j : Fin 3} (hij : i ≠ j) (c : ℤ) :
    Function.Involutive (bubbleAntiRefl i j c) := by
  intro x
  funext l
  by_cases hi : l = i
  · subst hi
    rw [bubbleAntiRefl_apply_fst hij, bubbleAntiRefl_apply_snd]
    ring
  · by_cases hj : l = j
    · subst hj
      rw [bubbleAntiRefl_apply_snd, bubbleAntiRefl_apply_fst hij]
      ring
    · rw [bubbleAntiRefl_apply_of_ne hi hj, bubbleAntiRefl_apply_of_ne hi hj]

/-- The reflection in the plane `x_i + x_j = c` turns unit steps in the direction `i` into
backward unit steps in the direction `j`. -/
theorem bubbleAntiRefl_add_unitVec_fst {i j : Fin 3} (hij : i ≠ j) (c : ℤ) (x : Site) :
    bubbleAntiRefl i j c (x + unitVec i) + unitVec j = bubbleAntiRefl i j c x := by
  funext l
  by_cases hi : l = i
  · subst hi
    simp [bubbleAntiRefl_apply_fst hij, unitVec, hij, Ne.symm hij]
  · by_cases hj : l = j
    · subst hj
      simp [bubbleAntiRefl_apply_snd, unitVec]
      ring
    · simp [bubbleAntiRefl_apply_of_ne hi hj, unitVec, hi, hj]

/-- The reflection in the plane `x_i + x_j = c` turns unit steps in the direction `j` into
backward unit steps in the direction `i`. -/
theorem bubbleAntiRefl_add_unitVec_snd {i j : Fin 3} (hij : i ≠ j) (c : ℤ) (x : Site) :
    bubbleAntiRefl i j c (x + unitVec j) + unitVec i = bubbleAntiRefl i j c x := by
  funext l
  by_cases hi : l = i
  · subst hi
    simp [bubbleAntiRefl_apply_fst hij, unitVec]
    ring
  · by_cases hj : l = j
    · subst hj
      simp [bubbleAntiRefl_apply_snd, unitVec, hij, Ne.symm hij]
    · simp [bubbleAntiRefl_apply_of_ne hi hj, unitVec, hi, hj]

/-- The reflection in the plane `x_i + x_j = c` commutes with unit steps in the directions
other than `i` and `j`. -/
theorem bubbleAntiRefl_add_unitVec_of_ne {i j d : Fin 3} (hij : i ≠ j) (hi : d ≠ i)
    (hj : d ≠ j) (c : ℤ) (x : Site) :
    bubbleAntiRefl i j c (x + unitVec d) = bubbleAntiRefl i j c x + unitVec d := by
  funext l
  by_cases hli : l = i
  · subst hli
    simp [bubbleAntiRefl_apply_fst hij, unitVec, Ne.symm hi, Ne.symm hj]
  · by_cases hlj : l = j
    · subst hlj
      simp [bubbleAntiRefl_apply_snd, unitVec, Ne.symm hi, Ne.symm hj]
    · simp [bubbleAntiRefl_apply_of_ne hli hlj, unitVec]

/-- The reflection in the plane `x_i + x_j = c` maps the cube `Λ_K` into `Λ_{K + |c|}`. -/
theorem bubbleAntiRefl_mem_cube {i j : Fin 3} (hij : i ≠ j) (c : ℤ) (K : ℕ) (y : Site)
    (hy : y ∈ cube K) : bubbleAntiRefl i j c y ∈ cube (K + c.natAbs) := by
  rw [mem_cube_iff_abs_le] at hy ⊢
  intro l
  have hi := hy i
  have hj := hy j
  have hl := hy l
  rw [abs_le] at hi hj hl ⊢
  push_cast
  have hc := abs_le.1 (le_refl |c|)
  by_cases hli : l = i
  · subst hli
    rw [bubbleAntiRefl_apply_fst hij]
    constructor <;> linarith [hc.1, hc.2]
  · by_cases hlj : l = j
    · subst hlj
      rw [bubbleAntiRefl_apply_snd]
      constructor <;> linarith [hc.1, hc.2]
    · rw [bubbleAntiRefl_apply_of_ne hli hlj]
      constructor <;> linarith [hc.1, hc.2, abs_nonneg c]

/-- The mirror image of `x` in the plane `y_i + y_j = x_i + x_j + 1`. -/
theorem bubbleAntiRefl_self {i j : Fin 3} (hij : i ≠ j) (x : Site) :
    bubbleAntiRefl i j (x i + x j + 1) x = x + unitVec i + unitVec j := by
  funext l
  by_cases hi : l = i
  · subst hi
    simp [bubbleAntiRefl_apply_fst hij, unitVec, hij]
    ring
  · by_cases hj : l = j
    · subst hj
      simp [bubbleAntiRefl_apply_snd, unitVec, Ne.symm hij]
      ring
    · simp [bubbleAntiRefl_apply_of_ne hi hj, unitVec, hi, hj]

/-! ### Diagonal and anti-diagonal monotonicity -/

/-- **Diagonal monotonicity** (referee L7): moving one unit from the `j`-th to the `i`-th
coordinate does not increase the two-point function when `x_j ≤ x_i` (reflection in the plane
`y_i - y_j = x_i - x_j + 1`). -/
theorem bubble_twoPoint_diag_le (β : ℝ) (hβ : 0 ≤ β) (i j : Fin 3) (hij : i ≠ j) (x : Site)
    (h : x j ≤ x i) : twoPoint β (x + unitVec i - unitVec j) ≤ twoPoint β x := by
  have key := bubble_diag_twoPoint_refl_le (bubbleDiagRefl i j (x i - x j + 1))
    (bubbleDiagRefl_involutive hij _) (fun y ↦ y i - y j - (x i - x j + 1)) ?_ ?_ ?_ ?_
    (x i - x j + 1).natAbs (bubbleDiagRefl_mem_cube hij _) β hβ x ?_ ?_
  · rwa [bubbleDiagRefl_self hij] at key
  · intro y
    simp only [bubbleDiagRefl_apply_fst hij, bubbleDiagRefl_apply_snd]
    ring
  · intro y hy
    funext l
    by_cases hi : l = i
    · subst hi
      rw [bubbleDiagRefl_apply_fst hij]
      omega
    · by_cases hj : l = j
      · subst hj
        rw [bubbleDiagRefl_apply_snd]
        omega
      · rw [bubbleDiagRefl_apply_of_ne hi hj]
  · intro y d
    have hii : (unitVec i) i = 1 := by simp [unitVec]
    have hij' : (unitVec j) i = 0 := by simp [unitVec, hij]
    have hji : (unitVec i) j = 0 := by simp [unitVec, Ne.symm hij]
    have hjj : (unitVec j) j = 1 := by simp [unitVec]
    rw [abs_le]
    by_cases hi : d = i
    · subst hi
      simp only [Pi.add_apply, hii, hji]
      constructor <;> linarith
    · by_cases hj : d = j
      · subst hj
        simp only [Pi.add_apply, hij', hjj]
        constructor <;> linarith
      · have hdi : (unitVec d) i = 0 := by simp [unitVec, hi]
        have hdj : (unitVec d) j = 0 := by simp [unitVec, hj]
        simp only [Pi.add_apply, hdi, hdj]
        constructor <;> linarith
  · intro y d
    by_cases hi : d = i
    · rw [hi]
      exact ⟨j, Or.inl (bubbleDiagRefl_add_unitVec_fst hij _ _)⟩
    · by_cases hj : d = j
      · rw [hj]
        exact ⟨i, Or.inl (bubbleDiagRefl_add_unitVec_snd hij _ _)⟩
      · exact ⟨d, Or.inl (bubbleDiagRefl_add_unitVec_of_ne hij hi hj _ _)⟩
  · simp only [Pi.zero_apply]
    omega
  · omega

/-- **Anti-diagonal monotonicity** (referee L7): increasing the `i`-th and the `j`-th
coordinates by one does not increase the two-point function when `0 ≤ x_i + x_j` (reflection
in the plane `y_i + y_j = x_i + x_j + 1`). -/
theorem bubble_twoPoint_antidiag_le (β : ℝ) (hβ : 0 ≤ β) (i j : Fin 3) (hij : i ≠ j)
    (x : Site) (h : 0 ≤ x i + x j) :
    twoPoint β (x + unitVec i + unitVec j) ≤ twoPoint β x := by
  have key := bubble_diag_twoPoint_refl_le (bubbleAntiRefl i j (x i + x j + 1))
    (bubbleAntiRefl_involutive hij _) (fun y ↦ y i + y j - (x i + x j + 1)) ?_ ?_ ?_ ?_
    (x i + x j + 1).natAbs (bubbleAntiRefl_mem_cube hij _) β hβ x ?_ ?_
  · rwa [bubbleAntiRefl_self hij] at key
  · intro y
    simp only [bubbleAntiRefl_apply_fst hij, bubbleAntiRefl_apply_snd]
    ring
  · intro y hy
    funext l
    by_cases hi : l = i
    · subst hi
      rw [bubbleAntiRefl_apply_fst hij]
      omega
    · by_cases hj : l = j
      · subst hj
        rw [bubbleAntiRefl_apply_snd]
        omega
      · rw [bubbleAntiRefl_apply_of_ne hi hj]
  · intro y d
    have hii : (unitVec i) i = 1 := by simp [unitVec]
    have hij' : (unitVec j) i = 0 := by simp [unitVec, hij]
    have hji : (unitVec i) j = 0 := by simp [unitVec, Ne.symm hij]
    have hjj : (unitVec j) j = 1 := by simp [unitVec]
    rw [abs_le]
    by_cases hi : d = i
    · subst hi
      simp only [Pi.add_apply, hii, hji]
      constructor <;> linarith
    · by_cases hj : d = j
      · subst hj
        simp only [Pi.add_apply, hij', hjj]
        constructor <;> linarith
      · have hdi : (unitVec d) i = 0 := by simp [unitVec, hi]
        have hdj : (unitVec d) j = 0 := by simp [unitVec, hj]
        simp only [Pi.add_apply, hdi, hdj]
        constructor <;> linarith
  · intro y d
    by_cases hi : d = i
    · rw [hi]
      exact ⟨j, Or.inr (bubbleAntiRefl_add_unitVec_fst hij _ _)⟩
    · by_cases hj : d = j
      · rw [hj]
        exact ⟨i, Or.inr (bubbleAntiRefl_add_unitVec_snd hij _ _)⟩
      · exact ⟨d, Or.inl (bubbleAntiRefl_add_unitVec_of_ne hij hi hj _ _)⟩
  · simp only [Pi.zero_apply]
    omega
  · omega

/-- A site on the first coordinate axis is a multiple of `unitVec 0`. -/
theorem bubble_cone_axis_eq (x : Site) (h0 : 0 ≤ x 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    x = (x 0).toNat • unitVec 0 := by
  have hc : (((x 0).toNat : ℕ) : ℤ) = x 0 := Int.toNat_of_nonneg h0
  funext j
  fin_cases j
  · simp [unitVec, hc]
  · simp [unitVec, h1]
  · simp [unitVec, h2]

/-- Coordinates of the diagonal step `x + e₀ - e_j` (`j = 1, 2`) and of the anti-diagonal step
`x + e₀ + e_j`. -/
theorem bubble_cone_coords (x : Site) :
    ((x + unitVec 0 - unitVec 1) 0 = x 0 + 1 ∧ (x + unitVec 0 - unitVec 1) 1 = x 1 - 1 ∧
        (x + unitVec 0 - unitVec 1) 2 = x 2) ∧
      ((x + unitVec 0 + unitVec 1) 0 = x 0 + 1 ∧ (x + unitVec 0 + unitVec 1) 1 = x 1 + 1 ∧
        (x + unitVec 0 + unitVec 1) 2 = x 2) ∧
      ((x + unitVec 0 - unitVec 2) 0 = x 0 + 1 ∧ (x + unitVec 0 - unitVec 2) 1 = x 1 ∧
        (x + unitVec 0 - unitVec 2) 2 = x 2 - 1) ∧
      ((x + unitVec 0 + unitVec 2) 0 = x 0 + 1 ∧ (x + unitVec 0 + unitVec 2) 1 = x 1 ∧
        (x + unitVec 0 + unitVec 2) 2 = x 2 + 1) := by
  simp [unitVec]

/-- One step of the descent to the axis: a site `y` of the cone with `G(y) ≤ G(x)`, the same
value of `x₀ + |x₁| + |x₂|` and a smaller value of `|x₁| + |x₂|` transports the bound. -/
theorem bubble_cone_step (β : ℝ) (n : ℕ)
    (ih : ∀ y : Site, |y 1| ≤ y 0 → |y 2| ≤ y 0 → (|y 1| + |y 2|).toNat = n →
      bubbleAxis β (y 0 + |y 1| + |y 2|).toNat ≤ twoPoint β y)
    (x y : Site) (hle : twoPoint β y ≤ twoPoint β x) (hy1 : |y 1| ≤ y 0) (hy2 : |y 2| ≤ y 0)
    (hn : (|y 1| + |y 2|).toNat = n) (hs : y 0 + |y 1| + |y 2| = x 0 + |x 1| + |x 2|) :
    bubbleAxis β (x 0 + |x 1| + |x 2|).toNat ≤ twoPoint β x := by
  rw [← hs]
  exact (ih y hy1 hy2 hn).trans hle

/-- The cone bound, by induction on `|x₁| + |x₂|`. -/
theorem bubble_cone_induction (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    ∀ x : Site, |x 1| ≤ x 0 → |x 2| ≤ x 0 → (|x 1| + |x 2|).toNat = n →
      bubbleAxis β (x 0 + |x 1| + |x 2|).toNat ≤ twoPoint β x := by
  induction n with
  | zero =>
    intro x h1 h2 hn
    have a1 := abs_nonneg (x 1)
    have a2 := abs_nonneg (x 2)
    have e1 : x 1 = 0 := abs_eq_zero.1 (by omega)
    have e2 : x 2 = 0 := abs_eq_zero.1 (by omega)
    have h0 : 0 ≤ x 0 := a1.trans h1
    have hx := bubble_cone_axis_eq x h0 e1 e2
    have hm : (x 0 + |x 1| + |x 2|).toNat = (x 0).toNat := by
      rw [e1, e2, abs_zero, add_zero, add_zero]
    rw [hm, bubbleAxis, ← hx]
  | succ n ih =>
    intro x h1 h2 hn
    obtain ⟨⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨f0, f1, f2⟩, ⟨g0, g1, g2⟩⟩ := bubble_cone_coords x
    rw [abs_le] at h1 h2
    rcases lt_trichotomy (x 1) 0 with hneg | hzero | hpos
    · -- `x 1 < 0`: anti-diagonal step in the coordinates `0, 1`
      have hle := bubble_twoPoint_antidiag_le β hβ 0 1 (by decide) x (by omega)
      have hx1 : |x 1| = -x 1 := abs_of_neg hneg
      have hy1 : |x 1 + 1| = -(x 1 + 1) := abs_of_nonpos (by omega)
      rw [hx1] at hn
      refine bubble_cone_step β n ih x _ hle ?_ ?_ ?_ ?_
      · rw [d1, d0, hy1]
        omega
      · rw [d2, d0, abs_le]
        omega
      · rw [d1, d2, hy1]
        omega
      · rw [d0, d1, d2, hy1, hx1]
        omega
    · -- `x 1 = 0`: move in the coordinates `0, 2`
      have hx1 : |x 1| = 0 := by rw [hzero, abs_zero]
      rw [hx1] at hn
      rcases lt_trichotomy (x 2) 0 with hneg2 | hzero2 | hpos2
      · have hle := bubble_twoPoint_antidiag_le β hβ 0 2 (by decide) x (by omega)
        have hx2 : |x 2| = -x 2 := abs_of_neg hneg2
        have hy2 : |x 2 + 1| = -(x 2 + 1) := abs_of_nonpos (by omega)
        rw [hx2] at hn
        refine bubble_cone_step β n ih x _ hle ?_ ?_ ?_ ?_
        · rw [g1, g0, hx1]
          omega
        · rw [g2, g0, hy2]
          omega
        · rw [g1, g2, hy2, hx1]
          omega
        · rw [g0, g1, g2, hy2, hx1, hx2]
          omega
      · rw [hzero2, abs_zero] at hn
        omega
      · have hle := bubble_twoPoint_diag_le β hβ 0 2 (by decide) x (by omega)
        have hx2 : |x 2| = x 2 := abs_of_pos hpos2
        have hy2 : |x 2 - 1| = x 2 - 1 := abs_of_nonneg (by omega)
        rw [hx2] at hn
        refine bubble_cone_step β n ih x _ hle ?_ ?_ ?_ ?_
        · rw [f1, f0, hx1]
          omega
        · rw [f2, f0, hy2]
          omega
        · rw [f1, f2, hy2, hx1]
          omega
        · rw [f0, f1, f2, hy2, hx1, hx2]
          omega
    · -- `0 < x 1`: diagonal step in the coordinates `0, 1`
      have hle := bubble_twoPoint_diag_le β hβ 0 1 (by decide) x (by omega)
      have hx1 : |x 1| = x 1 := abs_of_pos hpos
      have hy1 : |x 1 - 1| = x 1 - 1 := abs_of_nonneg (by omega)
      rw [hx1] at hn
      refine bubble_cone_step β n ih x _ hle ?_ ?_ ?_ ?_
      · rw [c1, c0, hy1]
        omega
      · rw [c2, c0, abs_le]
        omega
      · rw [c1, c2, hy1]
        omega
      · rw [c0, c1, c2, hy1, hx1]
        omega

/-- **The two-point function dominates its axis values at the same `ℓ¹` distance** on the cone
`|x₁| ≤ x₀`, `|x₂| ≤ x₀` (referee L7): `g(|x|₁) ≤ G(x)`. -/
theorem bubble_twoPoint_cone_ge (β : ℝ) (hβ : 0 ≤ β) (x : Site) (h1 : |x 1| ≤ x 0)
    (h2 : |x 2| ≤ x 0) : bubbleAxis β (x 0 + |x 1| + |x 2|).toNat ≤ twoPoint β x :=
  bubble_cone_induction β hβ _ x h1 h2 rfl

end Ising3D
