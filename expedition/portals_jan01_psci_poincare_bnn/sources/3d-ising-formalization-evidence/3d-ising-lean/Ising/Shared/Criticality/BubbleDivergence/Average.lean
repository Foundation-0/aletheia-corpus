import Ising.Shared.Criticality.BubbleDivergence.LatticeDefs

/-!
# Bubble divergence, stage S10a (L8): the averaged inequality

* `bubble_window_shift` (referee L8a, proved; `bubble_window_shift_aux` is its telescoping
  identity): for an antitone nonnegative `f : ℕ → ℝ` and
  `a + j ≤ n₀`, `Σ_{n = n₀}^{M} (f(n - j) - f(n + j)) ≤ 2 j f(a)`.
* `bubble_window_sum_le` (referee L8, the inequality (*'), locked): for `N ≥ 2`,
  `Σ_{n = N}^{2N} a(n) ≤ 6 (N + 1) χ_{2N} g(N - 1)
      + 12 (4N + 1)² g(⌈N/2⌉) Σ_{j = 0}^{2N} j g(max(2j - 2, 0))`,
  where `a(n) = bubbleDirTerm β (0, true) n`.
-/

open Filter Topology

namespace Ising3D

/-- Telescoping identity behind the window-shift lemma, in terms of the partial sums of `f`. -/
theorem bubble_window_shift_aux (f : ℕ → ℝ) (j n₀ : ℕ) (hj : j ≤ n₀) (d : ℕ) :
    ∑ n ∈ Finset.Ico n₀ (n₀ + d), (f (n - j) - f (n + j)) =
      (∑ m ∈ Finset.range (n₀ + j), f m - ∑ m ∈ Finset.range (n₀ - j), f m) -
        (∑ m ∈ Finset.range (n₀ + d + j), f m - ∑ m ∈ Finset.range (n₀ + d - j), f m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : n₀ + (d + 1) + j = (n₀ + d + j) + 1 := by omega
    have h2 : n₀ + (d + 1) - j = (n₀ + d - j) + 1 := by omega
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih, add_assoc n₀ d 1, h1, h2,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- **The window-shift lemma** (referee L8a): for `f : ℕ → ℝ` antitone and nonnegative and
`a + j ≤ n₀`, `Σ_{n = n₀}^{M} (f(n - j) - f(n + j)) ≤ 2 j f(a)`. -/
theorem bubble_window_shift (f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ m, 0 ≤ f m) (a j n₀ M : ℕ)
    (h : a + j ≤ n₀) :
    ∑ n ∈ Finset.Icc n₀ M, (f (n - j) - f (n + j)) ≤ 2 * j * f a := by
  have hj : j ≤ n₀ := by omega
  have h2j : (0 : ℝ) ≤ 2 * j * f a := mul_nonneg (by positivity) (hf0 a)
  rcases Nat.lt_or_ge M n₀ with hM | hM
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact h2j
  obtain ⟨d, rfl⟩ : ∃ d, M = n₀ + d := ⟨M - n₀, by omega⟩
  have hIcc : Finset.Icc n₀ (n₀ + d) = Finset.Ico n₀ (n₀ + (d + 1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, bubble_window_shift_aux f j n₀ hj (d + 1)]
  have hmono : ∑ m ∈ Finset.range (n₀ + (d + 1) - j), f m ≤
      ∑ m ∈ Finset.range (n₀ + (d + 1) + j), f m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun m _ _ ↦ hf0 m
  have hwin : ∑ m ∈ Finset.range (n₀ + j), f m - ∑ m ∈ Finset.range (n₀ - j), f m ≤
      2 * j * f a := by
    rw [← Finset.sum_Ico_eq_sub f (by omega : n₀ - j ≤ n₀ + j)]
    calc ∑ m ∈ Finset.Ico (n₀ - j) (n₀ + j), f m
        ≤ ∑ _m ∈ Finset.Ico (n₀ - j) (n₀ + j), f a :=
          Finset.sum_le_sum fun m hm ↦ hf (by have := (Finset.mem_Ico.1 hm).1; omega)
      _ = 2 * j * f a := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : n₀ + j - (n₀ - j) = 2 * j := by omega
          rw [this]
          push_cast
          ring
  linarith

/-- Moving a nonnegative coordinate further from the origin does not increase the two-point
function: for `0 ≤ c ≤ c'`, `G(x[i ↦ c']) ≤ G(x[i ↦ c])`. -/
theorem bubble_avg_twoPoint_update_le (β : ℝ) (hβ : 0 ≤ β) (x : Site) (i : Fin 3) {c c' : ℤ}
    (hc : 0 ≤ c) (hcc : c ≤ c') :
    twoPoint β (Function.update x i c') ≤ twoPoint β (Function.update x i c) := by
  have h := twoPoint_add_nsmul_unitVec_le β hβ i (Function.update x i c) (by simpa using hc)
    (c' - c).toNat
  convert h using 2
  funext d
  by_cases hd : d = i
  · subst hd
    simp [unitVec]
    omega
  · simp [unitVec, hd]

/-- Moving a coordinate to `0` does not decrease the two-point function:
`G(x[i ↦ c]) ≤ G(x[i ↦ 0])`. -/
theorem bubble_avg_twoPoint_update_zero (β : ℝ) (hβ : 0 ≤ β) (x : Site) (i : Fin 3) (c : ℤ) :
    twoPoint β (Function.update x i c) ≤ twoPoint β (Function.update x i 0) := by
  rcases le_total 0 c with hc | hc
  · exact bubble_avg_twoPoint_update_le β hβ x i le_rfl hc
  · have h := twoPoint_sub_nsmul_unitVec_le β hβ i (Function.update x i 0) (by simp) (-c).toNat
    convert h using 2
    funext d
    by_cases hd : d = i
    · subst hd
      simp [unitVec]
      omega
    · simp [unitVec, hd]

/-- The two-point function on the first axis, `g`, is antitone. -/
theorem bubble_avg_axis_antitone (β : ℝ) (hβ : 0 ≤ β) : Antitone (bubbleAxis β) := by
  intro m m' h
  have e : m' • unitVec 0 = m • unitVec 0 + (m' - m) • unitVec 0 := by
    rw [← add_nsmul, Nat.add_sub_cancel' h]
  unfold bubbleAxis
  rw [e]
  exact twoPoint_add_nsmul_unitVec_le β hβ 0 _ (by simp [unitVec]) _

/-- A site with nonnegative first coordinate: `G(x) ≤ g(x₀)`. -/
theorem bubble_avg_twoPoint_le_axis (β : ℝ) (hβ : 0 ≤ β) (x : Site) (hx : 0 ≤ x 0) :
    twoPoint β x ≤ bubbleAxis β (x 0).toNat := by
  have h1 := bubble_avg_twoPoint_update_zero β hβ x 1 (x 1)
  have h2 := bubble_avg_twoPoint_update_zero β hβ (Function.update x 1 0) 2 (x 2)
  rw [Function.update_eq_self] at h1
  have e : Function.update (Function.update x 1 0) 2 (x 2) = Function.update x 1 0 := by
    funext d
    fin_cases d <;> simp
  have e2 : Function.update (Function.update x 1 0) 2 0 = (x 0).toNat • unitVec 0 := by
    funext d
    fin_cases d <;> simp [unitVec]
    omega
  rw [e] at h2
  unfold bubbleAxis
  rw [← e2]
  linarith

/-- The `y`-factor of the direction term `(0, +)`: if `m ≤ 2n - 2y₀`, then
`G(R_n y - y) ≤ g(m)`. -/
theorem bubble_avg_refl_sub_le (β : ℝ) (hβ : 0 ≤ β) (n m : ℕ) (y : Site)
    (h : (m : ℤ) ≤ 2 * n - 2 * y 0) :
    twoPoint β (bubbleRefl (0, true) n y - y) ≤ bubbleAxis β m := by
  have e : bubbleRefl (0, true) n y - y = (2 * (n : ℤ) - 2 * y 0).toNat • unitVec 0 := by
    funext d
    fin_cases d <;> simp [bubbleRefl, bubbleSiteRefl, bubbleSign, unitVec]
    omega
  rw [e]
  exact bubble_avg_axis_antitone β hβ (by omega)

/-- A neighbour `y` of `x` has `y₀ ≤ x₀ + 1`. -/
theorem bubble_avg_nbrs_coord_le {x y : Site} (h : y ∈ bubbleNbrs x) : y 0 ≤ x 0 + 1 := by
  obtain ⟨d, rfl | rfl⟩ := mem_bubbleNbrs.1 h <;> fin_cases d <;> simp [unitVec]
  omega

/-- A site has at most six neighbours. -/
theorem bubble_avg_card_nbrs_le (x : Site) : (bubbleNbrs x).card ≤ 6 := by
  unfold bubbleNbrs
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun d ↦ x + unitVec d)
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun d ↦ x - unitVec d)
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- The near part of the averaged inequality (*'): the sites `x ∈ Λ_{n-1}` with `x₀ ≥ a`,
weighted by `g(2(n - x₀) - 2)` and summed over `n ∈ [N, 2N]`, are controlled by the window-shift
lemma in the first coordinate, for each value of `j = n - x₀` and each transverse position. -/
theorem bubble_avg_near_le (β : ℝ) (hβ : 0 ≤ β) (N a : ℕ) :
    ∑ n ∈ Finset.Icc N (2 * N), ∑ x ∈ cube (n - 1),
        (if (a : ℤ) ≤ x 0 then (twoPoint β x - twoPoint β (bubbleRefl (0, true) n x)) *
          bubbleAxis β (2 * (n - (x 0).toNat) - 2) else 0) ≤
      2 * (4 * (N : ℝ) + 1) ^ 2 * bubbleAxis β a *
        ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * bubbleAxis β (2 * j - 2) := by
  classical
  set f : Site → ℕ → ℝ := fun z i ↦ twoPoint β (Function.update z 0 (i : ℤ)) with hf
  set T : Finset Site := (cube (2 * N)).filter fun z ↦ z 0 = 0 with hT
  set K : ℕ × Site × ℕ → ℝ := fun p ↦
    (if a + p.1 ≤ p.2.2 then f p.2.1 (p.2.2 - p.1) - f p.2.1 (p.2.2 + p.1) else 0) *
      bubbleAxis β (2 * p.1 - 2) with hK
  have hfanti : ∀ z, Antitone (f z) := fun z i i' h ↦
    bubble_avg_twoPoint_update_le β hβ z 0 (Nat.cast_nonneg i) (by exact_mod_cast h)
  have hf0 : ∀ z i, 0 ≤ f z i := fun z i ↦ twoPoint_nonneg β hβ _
  have hg0 : ∀ m, 0 ≤ bubbleAxis β m := fun m ↦ twoPoint_nonneg β hβ _
  have hK0 : ∀ p, 0 ≤ K p := by
    intro p
    refine mul_nonneg ?_ (hg0 _)
    split_ifs
    · exact sub_nonneg.2 (hfanti _ (by omega))
    · exact le_rfl
  have hTcard : T.card ≤ (4 * N + 1) ^ 2 := by
    have hI : (Finset.Icc (-(2 * N : ℤ)) (2 * N)).card = 4 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [sq, ← hI, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun z ↦ (z 1, z 2)) ?_ ?_
    · intro z hz
      simp only [hT, Finset.coe_filter, mem_cube_iff_abs_le] at hz
      have h1 := abs_le.1 (hz.1 1)
      have h2 := abs_le.1 (hz.1 2)
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
      push_cast at h1 h2
      exact ⟨h1, h2⟩
    · intro z hz z' hz' h
      simp only [hT, Finset.coe_filter] at hz hz'
      simp only [Prod.mk.injEq] at h
      funext d
      fin_cases d
      · exact hz.2.trans hz'.2.symm
      · exact h.1
      · exact h.2
  have hinner : ∀ j z, ∑ n ∈ Finset.Icc N (2 * N), K (j, z, n) ≤
      2 * j * bubbleAxis β a * bubbleAxis β (2 * j - 2) := by
    intro j z
    have e : (Finset.Icc N (2 * N)).filter (fun n ↦ a + j ≤ n) =
        Finset.Icc (max N (a + j)) (2 * N) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hw := bubble_window_shift (f z) (hfanti z) (hf0 z) a j (max N (a + j)) (2 * N)
      (le_max_right _ _)
    have hfa : f z a ≤ bubbleAxis β a := by
      have := bubble_avg_twoPoint_le_axis β hβ (Function.update z 0 (a : ℤ)) (by simp)
      simpa [hf] using this
    simp only [hK]
    rw [← Finset.sum_mul, ← Finset.sum_filter, e]
    calc _ ≤ 2 * j * f z a * bubbleAxis β (2 * j - 2) :=
          mul_le_mul_of_nonneg_right hw (hg0 _)
      _ ≤ _ := by
        gcongr
        exact hg0 _
  rw [Finset.sum_sigma', ← Finset.sum_filter]
  calc _ ≤ ∑ p ∈ Finset.range (2 * N + 1) ×ˢ T ×ˢ Finset.Icc N (2 * N), K p := by
        refine Finset.sum_le_sum_of_injOn
          (fun p ↦ (p.1 - (p.2 0).toNat, Function.update p.2 0 0, p.1)) ?_ ?_ ?_
          fun q _ _ ↦ hK0 q
        · rintro ⟨n, x⟩ hp ⟨n', x'⟩ hp' h
          simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_Icc, mem_cube_iff_abs_le,
            Set.mem_ofPred_eq] at hp hp'
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2, rfl⟩ := h
          have hx0 := abs_le.1 (hp.1.2 0)
          have hx0' := abs_le.1 (hp'.1.2 0)
          have e0 : x 0 = x' 0 := by omega
          have h3 := congrArg (Function.update · 0 (x 0)) h2
          simp only [Function.update_idem, Function.update_eq_self] at h3
          rw [h3, e0, Function.update_eq_self]
        · intro q hq
          obtain ⟨⟨n, x⟩, hp, rfl⟩ := Finset.mem_image.1 hq
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc,
            mem_cube_iff_abs_le] at hp
          have hx0 := abs_le.1 (hp.1.2 0)
          simp only [Finset.mem_product, Finset.mem_range, hT, Finset.mem_filter,
            Finset.mem_Icc, mem_cube_iff_abs_le, Function.update_self]
          refine ⟨by omega, ⟨fun d ↦ ?_, trivial⟩, hp.1.1⟩
          by_cases hd : d = 0
          · subst hd
            simp
          · rw [Function.update_of_ne hd]
            exact (hp.1.2 d).trans (by exact_mod_cast (by omega : n - 1 ≤ 2 * N))
        · rintro ⟨n, x⟩ hp
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc,
            mem_cube_iff_abs_le] at hp
          obtain ⟨⟨⟨hn1, hn2⟩, hx⟩, hax⟩ := hp
          have hx0 := abs_le.1 (hx 0)
          have c1 : a + (n - (x 0).toNat) ≤ n := by omega
          have c2 : ((n - (n - (x 0).toNat) : ℕ) : ℤ) = x 0 := by omega
          have hs : bubbleSign true = 1 := by simp [bubbleSign]
          have c3 : ((n + (n - (x 0).toNat) : ℕ) : ℤ) = 2 * (bubbleSign true * n) - x 0 := by
            rw [hs]
            omega
          apply le_of_eq
          simp only [hK, hf, c1, ↓reduceIte, Function.update_idem, c2, c3,
            Function.update_eq_self]
          rfl
    _ = ∑ j ∈ Finset.range (2 * N + 1), ∑ z ∈ T, ∑ n ∈ Finset.Icc N (2 * N), K (j, z, n) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_product]
    _ ≤ ∑ j ∈ Finset.range (2 * N + 1), ∑ _z ∈ T,
          2 * j * bubbleAxis β a * bubbleAxis β (2 * j - 2) := by
        gcongr with j _ z _
        exact hinner j z
    _ ≤ ∑ j ∈ Finset.range (2 * N + 1),
          ((4 * N + 1) ^ 2 : ℕ) * (2 * j * bubbleAxis β a * bubbleAxis β (2 * j - 2)) := by
        gcongr with j _
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact mul_nonneg (mul_nonneg (by positivity) (hg0 _)) (hg0 _)
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring

/-- The direction term `(0, +)` at one site `x ∈ Λ_{n-1}`, for `N ≤ n` and the cut
`a = ⌈N/2⌉`: the six neighbour terms are at most `6 G(x) g(N - 1)` if `x₀ < a` (far part) and
`6 (G(x) - G(R_n x)) g(2(n - x₀) - 2)` if `x₀ ≥ a` (near part). -/
theorem bubble_avg_site_le (β : ℝ) (hβ : 0 ≤ β) (N n : ℕ) (hN : 1 ≤ N) (hNn : N ≤ n) (x : Site)
    (hx : x ∈ cube (n - 1)) :
    ∑ y ∈ bubbleNbrs x, (twoPoint β x - twoPoint β (bubbleRefl (0, true) n x)) *
        twoPoint β (bubbleRefl (0, true) n y - y) ≤
      6 * ((if x 0 < (((N + 1) / 2 : ℕ) : ℤ) then twoPoint β x * bubbleAxis β (N - 1) else 0) +
        (if (((N + 1) / 2 : ℕ) : ℤ) ≤ x 0 then
          (twoPoint β x - twoPoint β (bubbleRefl (0, true) n x)) *
            bubbleAxis β (2 * (n - (x 0).toNat) - 2) else 0)) := by
  have hG0 : ∀ z, 0 ≤ twoPoint β z := twoPoint_nonneg β hβ
  have hcard : ((bubbleNbrs x).card : ℝ) ≤ 6 := by exact_mod_cast bubble_avg_card_nbrs_le x
  have hx0 := abs_le.1 (mem_cube_iff_abs_le.1 hx 0)
  by_cases hxa : x 0 < (((N + 1) / 2 : ℕ) : ℤ)
  · have hxa' : ¬ (((N + 1) / 2 : ℕ) : ℤ) ≤ x 0 := not_le.2 hxa
    simp only [hxa, hxa', ↓reduceIte, add_zero]
    calc _ ≤ ∑ _y ∈ bubbleNbrs x, twoPoint β x * bubbleAxis β (N - 1) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hy0 := bubble_avg_nbrs_coord_le hy
          have h1 := bubble_avg_refl_sub_le β hβ n (N - 1) y (by omega)
          calc _ ≤ twoPoint β x * twoPoint β (bubbleRefl (0, true) n y - y) :=
                mul_le_mul_of_nonneg_right (sub_le_self _ (hG0 _)) (hG0 _)
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hG0 x)
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (hG0 x) (twoPoint_nonneg β hβ _))
  · have hxa' : (((N + 1) / 2 : ℕ) : ℤ) ≤ x 0 := not_lt.1 hxa
    simp only [hxa, hxa', ↓reduceIte, zero_add]
    have hR : bubbleRefl (0, true) n x = Function.update x 0 (2 * n - x 0) := by
      simp [bubbleRefl, bubbleSiteRefl, bubbleSign]
    have hdiff : 0 ≤ twoPoint β x - twoPoint β (bubbleRefl (0, true) n x) := by
      have h := bubble_avg_twoPoint_update_le β hβ x 0 (c := x 0) (c' := 2 * n - x 0)
        (by omega) (by omega)
      rw [Function.update_eq_self, ← hR] at h
      exact sub_nonneg.2 h
    calc _ ≤ ∑ _y ∈ bubbleNbrs x, (twoPoint β x - twoPoint β (bubbleRefl (0, true) n x)) *
            bubbleAxis β (2 * (n - (x 0).toNat) - 2) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hy0 := bubble_avg_nbrs_coord_le hy
          exact mul_le_mul_of_nonneg_left (bubble_avg_refl_sub_le β hβ n _ y (by omega)) hdiff
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hdiff (twoPoint_nonneg β hβ _))

/-- **The averaged inequality (*')** (referee L8): for `N ≥ 2`,
`Σ_{n = N}^{2N} a(n) ≤ 6 (N + 1) χ_{2N} g(N - 1)
    + 12 (4N + 1)² g(⌈N/2⌉) Σ_{j ≤ 2N} j g(2j - 2)`. -/
theorem bubble_window_sum_le (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc N (2 * N), bubbleDirTerm β (0, true) n ≤
      6 * ((N : ℝ) + 1) * bubbleChi β (2 * N) * bubbleAxis β (N - 1) +
        12 * (4 * (N : ℝ) + 1) ^ 2 * bubbleAxis β ((N + 1) / 2) *
          ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * bubbleAxis β (2 * j - 2) := by
  set a : ℕ := (N + 1) / 2
  set H : ℕ → ℝ := fun n ↦ ∑ x ∈ cube (n - 1),
    (if (a : ℤ) ≤ x 0 then (twoPoint β x - twoPoint β (bubbleRefl (0, true) n x)) *
      bubbleAxis β (2 * (n - (x 0).toNat) - 2) else 0)
  have hG0 : ∀ z, 0 ≤ twoPoint β z := twoPoint_nonneg β hβ
  have hpt : ∀ n ∈ Finset.Icc N (2 * N), bubbleDirTerm β (0, true) n ≤
      6 * (bubbleChi β (2 * N) * bubbleAxis β (N - 1)) + 6 * H n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hfar : ∑ x ∈ cube (n - 1),
        (if x 0 < (a : ℤ) then twoPoint β x * bubbleAxis β (N - 1) else 0) ≤
          bubbleChi β (2 * N) * bubbleAxis β (N - 1) := by
      calc _ ≤ ∑ x ∈ cube (n - 1), twoPoint β x * bubbleAxis β (N - 1) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hG0 x) (hG0 _)
        _ ≤ ∑ x ∈ cube (2 * N), twoPoint β x * bubbleAxis β (N - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (cube_subset_cube (by omega))
              fun x _ _ ↦ mul_nonneg (hG0 x) (hG0 _)
        _ = _ := by rw [bubbleChi, Finset.sum_mul]
    unfold bubbleDirTerm
    refine (Finset.sum_le_sum fun x hx ↦
      bubble_avg_site_le β hβ N n (by omega) hn.1 x hx).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    linarith
  have hnear := bubble_avg_near_le β hβ N a
  have hcard : ((Finset.Icc N (2 * N)).card : ℝ) = N + 1 := by
    rw [Nat.card_Icc, show 2 * N + 1 - N = N + 1 by omega]
    push_cast
    ring
  calc _ ≤ ∑ n ∈ Finset.Icc N (2 * N),
        (6 * (bubbleChi β (2 * N) * bubbleAxis β (N - 1)) + 6 * H n) := Finset.sum_le_sum hpt
    _ = ((Finset.Icc N (2 * N)).card : ℝ) * (6 * (bubbleChi β (2 * N) * bubbleAxis β (N - 1))) +
          6 * ∑ n ∈ Finset.Icc N (2 * N), H n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ _ := by
        rw [hcard]
        linarith [hnear]

end Ising3D
