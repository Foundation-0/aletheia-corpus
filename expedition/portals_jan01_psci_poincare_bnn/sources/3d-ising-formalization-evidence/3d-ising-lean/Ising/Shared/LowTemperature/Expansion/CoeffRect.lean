import Ising.Shared.LowTemperature.Expansion.GasLimit

/-!
# The low-temperature spin gas: the top coefficient (`LT-EXACT-DEGREE`)

For `m ≥ 2` the top coefficient `[q^{d(m)} u^m] f = Σ_{T₀} [q^{d(m)} u^m] w(T₀)` counts the
normalised clusters `T₀` with `(A(T₀), B(T₀)) = (d(m), m)` (`lowTM_coeff_w_top`). By the all-set
equality case (`lowT_allSet_eq_iff`) these are filled rectangles `{0} × [0, a) × [0, b)` with
`{a, b} = {⌊m/2⌋, ⌈m/2⌉}`; conversely such a rectangle has `|R| = ab = d(m)`, `B(R) ≤ a + b = m`
(each line of the rectangle has two boundary bonds) and `|R| ≤ d(B(R))`, so `B(R) = m` and
`A(R) = d(m)`. There is one such rectangle for even `m` and two for odd `m`.
-/

namespace Ising3D

/-! ### Rectangles in a plane `x = x₀` -/

/-- The first coordinate of `(x, y, z)`. -/
theorem lowTM_vec0 (x y z : ℤ) : (![x, y, z] : Site) 0 = x := rfl

/-- The second coordinate of `(x, y, z)`. -/
theorem lowTM_vec1 (x y z : ℤ) : (![x, y, z] : Site) 1 = y := rfl

/-- The third coordinate of `(x, y, z)`. -/
theorem lowTM_vec2 (x y z : ℤ) : (![x, y, z] : Site) 2 = z := rfl

/-- Membership in the planar rectangle `{x₀} × [y₀, y₀ + a) × [z₀, z₀ + b)`. -/
theorem lowTM_mem_prect {x₀ y₀ z₀ : ℤ} {a b : ℕ} {v : Site} :
    v ∈ lowT_prect x₀ y₀ z₀ a b ↔
      v 0 = x₀ ∧ (y₀ ≤ v 1 ∧ v 1 < y₀ + a) ∧ (z₀ ≤ v 2 ∧ v 2 < z₀ + b) := by
  simp only [lowT_prect, lowT_rect, Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
    Prod.exists]
  constructor
  · rintro ⟨p, r, ⟨hp, hr⟩, rfl⟩
    exact ⟨rfl, hp, hr⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨v 1, v 2, ⟨h1, h2⟩, ?_⟩
    funext j
    fin_cases j <;> simp [h0]

/-- The planar rectangle has `ab` sites. -/
theorem lowTM_card_prect (x₀ y₀ z₀ : ℤ) (a b : ℕ) : (lowT_prect x₀ y₀ z₀ a b).card = a * b := by
  rw [lowT_prect, Finset.card_image_of_injective, lowT_rect, Finset.card_product, Int.card_Ico,
    Int.card_Ico]
  · simp
  · intro p r h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    exact Prod.ext h1 h2

/-- The coordinates of `v + e_i`. -/
theorem lowTM_add_unitVec_apply (v : Site) (i j : Fin 3) :
    (v + unitVec i) j = v j + if j = i then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- The planar rectangle has at most `2b` boundary bonds in direction `y`. -/
theorem lowTM_bdry_one_prect_card_le (x₀ y₀ z₀ : ℤ) (a b : ℕ) :
    (lowT_bdry 1 (lowT_prect x₀ y₀ z₀ a b)).card ≤ 2 * b := by
  have hsub : lowT_bdry 1 (lowT_prect x₀ y₀ z₀ a b) ⊆
      (({y₀ - 1, y₀ + a - 1} : Finset ℤ) ×ˢ Finset.Ico z₀ (z₀ + b)).image
        fun p ↦ ![x₀, p.1, p.2] := by
    intro v hv
    rw [lowTM_mem_bdry, lowTM_mem_prect, lowTM_mem_prect, lowTM_add_unitVec_apply,
      lowTM_add_unitVec_apply, lowTM_add_unitVec_apply] at hv
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero] at hv
    have h0 : v 0 = x₀ := by
      by_contra h
      exact hv ⟨fun h' ↦ absurd h'.1 h, fun h' ↦ absurd h'.1 h⟩
    have h2 : z₀ ≤ v 2 ∧ v 2 < z₀ + b := by
      by_contra h
      exact hv ⟨fun h' ↦ absurd h'.2.2 h, fun h' ↦ absurd h'.2.2 h⟩
    have h1 : v 1 = y₀ - 1 ∨ v 1 = y₀ + a - 1 := by
      by_contra h
      apply hv
      constructor
      · rintro ⟨h0', h1', h2'⟩
        exact ⟨h0', ⟨by omega, by omega⟩, h2'⟩
      · rintro ⟨h0', h1', h2'⟩
        exact ⟨h0', ⟨by omega, by omega⟩, h2'⟩
    refine Finset.mem_image.2 ⟨(v 1, v 2), Finset.mem_product.2 ⟨?_, Finset.mem_Ico.2 h2⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h1
    · funext j
      fin_cases j <;> simp [h0]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
  exact Nat.mul_le_mul_right _ Finset.card_le_two

/-- The planar rectangle has at most `2a` boundary bonds in direction `z`. -/
theorem lowTM_bdry_two_prect_card_le (x₀ y₀ z₀ : ℤ) (a b : ℕ) :
    (lowT_bdry 2 (lowT_prect x₀ y₀ z₀ a b)).card ≤ 2 * a := by
  have hsub : lowT_bdry 2 (lowT_prect x₀ y₀ z₀ a b) ⊆
      (Finset.Ico y₀ (y₀ + a) ×ˢ ({z₀ - 1, z₀ + b - 1} : Finset ℤ)).image
        fun p ↦ ![x₀, p.1, p.2] := by
    intro v hv
    rw [lowTM_mem_bdry, lowTM_mem_prect, lowTM_mem_prect, lowTM_add_unitVec_apply,
      lowTM_add_unitVec_apply, lowTM_add_unitVec_apply] at hv
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero] at hv
    have h0 : v 0 = x₀ := by
      by_contra h
      exact hv ⟨fun h' ↦ absurd h'.1 h, fun h' ↦ absurd h'.1 h⟩
    have h1 : y₀ ≤ v 1 ∧ v 1 < y₀ + a := by
      by_contra h
      exact hv ⟨fun h' ↦ absurd h'.2.1 h, fun h' ↦ absurd h'.2.1 h⟩
    have h2 : v 2 = z₀ - 1 ∨ v 2 = z₀ + b - 1 := by
      by_contra h
      apply hv
      constructor
      · rintro ⟨h0', h1', h2'⟩
        exact ⟨h0', h1', ⟨by omega, by omega⟩⟩
      · rintro ⟨h0', h1', h2'⟩
        exact ⟨h0', h1', ⟨by omega, by omega⟩⟩
    refine Finset.mem_image.2 ⟨(v 1, v 2), Finset.mem_product.2 ⟨Finset.mem_Ico.2 h1, ?_⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h2
    · funext j
      fin_cases j <;> simp [h0]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ Finset.card_le_two

/-- `B(R) ≤ a + b` for the planar rectangle `R` with sides `a`, `b`. -/
theorem lowTM_B_prect_le (x₀ y₀ z₀ : ℤ) (a b : ℕ) : lowT_B (lowT_prect x₀ y₀ z₀ a b) ≤ a + b := by
  have h1 := lowTM_bdry_one_prect_card_le x₀ y₀ z₀ a b
  have h2 := lowTM_bdry_two_prect_card_le x₀ y₀ z₀ a b
  unfold lowT_B
  omega

/-! ### Arithmetic of the balanced sides -/

/-- `⌊m/2⌋ ⌈m/2⌉ = d(m)`. -/
theorem lowTM_d_balanced (m : ℕ) : m / 2 * (m - m / 2) = lowT_d m := by
  unfold lowT_d
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h2 : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [h2, show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      Nat.mul_div_cancel_left _ (by norm_num)]
  · have h2 : (2 * k + 1) ^ 2 = 1 + 4 * (k * k + k) := by ring
    rw [h2, show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      Nat.add_mul_div_left _ _ (by norm_num)]
    ring

/-- `d(m - 1) < d(m)` for `m ≥ 2`. -/
theorem lowTM_d_pred_lt {m : ℕ} (hm : 2 ≤ m) : lowT_d (m - 1) < lowT_d m := by
  rw [← lowTM_d_balanced m, ← lowTM_d_balanced (m - 1)]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [show (2 * k - 1) / 2 = k - 1 by omega, show 2 * k - 1 - (k - 1) = k by omega,
      show 2 * k / 2 = k by omega, show 2 * k - k = k by omega]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · rw [show (2 * k + 1 - 1) / 2 = k by omega, show 2 * k + 1 - 1 - k = k by omega,
      show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- Balanced sides with sum `m ≥ 2` are positive, add up to `m` and multiply to `d(m)`. -/
theorem lowTM_balanced_props {m a b : ℕ} (hm : 2 ≤ m) (h : lowT_Balanced m a b) :
    1 ≤ a ∧ 1 ≤ b ∧ a + b = m ∧ a * b = lowT_d m := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by omega, by omega, by omega, lowTM_d_balanced m⟩
  · exact ⟨by omega, by omega, by omega, by rw [mul_comm, lowTM_d_balanced m]⟩

/-! ### The extremal clusters -/

/-- A normalised planar rectangle with positive sides has its corner at the origin. -/
theorem lowTM_prect_norm {n : ℕ} {x₀ y₀ z₀ : ℤ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : lowT_prect x₀ y₀ z₀ a b ∈ normClusters n) : x₀ = 0 ∧ y₀ = 0 ∧ z₀ = 0 := by
  obtain ⟨hsub, hpl⟩ := Finset.mem_filter.1 h
  have hcorner : ![x₀, y₀, z₀] ∈ lowT_prect x₀ y₀ z₀ a b := by
    rw [lowTM_mem_prect]
    simp only [lowTM_vec0, lowTM_vec1, lowTM_vec2, true_and]
    omega
  have hc := mem_box.1 (Finset.mem_powerset.1 hsub hcorner)
  obtain ⟨v0, hv0, h0⟩ := hpl 0
  obtain ⟨v1, hv1, h1⟩ := hpl 1
  obtain ⟨v2, hv2, h2⟩ := hpl 2
  rw [lowTM_mem_prect] at hv0 hv1 hv2
  have c1 := hc 1
  have c2 := hc 2
  simp only [lowTM_vec1, lowTM_vec2] at c1 c2
  omega

/-- A balanced planar rectangle at the origin with `a + b = m ≥ 2` is a normalised cluster of
extent `d(m)`, nonempty, with weight exponent `(d(m), m)`. -/
theorem lowTM_prect_extremal {m a b : ℕ} (hm : 2 ≤ m) (hbal : lowT_Balanced m a b) :
    lowT_prect 0 0 0 a b ∈ normClusters (lowT_d m) ∧ (lowT_prect 0 0 0 a b).Nonempty ∧
      lowTM_expo (lowT_prect 0 0 0 a b) = lowT_mono (lowT_d m) m := by
  obtain ⟨ha, hb, hab, hprod⟩ := lowTM_balanced_props hm hbal
  have haM : a ≤ lowT_d m := hprod ▸ Nat.le_mul_of_pos_right a hb
  have hbM : b ≤ lowT_d m := hprod ▸ Nat.le_mul_of_pos_left b ha
  have hcorner : (![0, 0, 0] : Site) ∈ lowT_prect 0 0 0 a b := by
    rw [lowTM_mem_prect]
    simp only [lowTM_vec0, lowTM_vec1, lowTM_vec2, true_and]
    omega
  have hne : (lowT_prect 0 0 0 a b).Nonempty := ⟨_, hcorner⟩
  have hB : lowT_B (lowT_prect 0 0 0 a b) = m := by
    have hle := lowTM_B_prect_le 0 0 0 a b
    have hall := (lowT_allSet_bounds _ hne).2
    rw [lowTM_card_prect, hprod] at hall
    by_contra hlt
    have h1 : lowT_d (lowT_B (lowT_prect 0 0 0 a b)) ≤ lowT_d (m - 1) := lowTM_d_mono (by omega)
    have h2 := lowTM_d_pred_lt hm
    omega
  have hA : lowT_A (lowT_prect 0 0 0 a b) = lowT_d m := by
    rw [(lowT_allSet_eq_iff _ hne).2 ⟨0, 0, 0, a, b, hB ▸ hbal, rfl⟩, hB]
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun v hv ↦ ?_, fun d ↦ ⟨_, hcorner, ?_⟩⟩,
    hne, by rw [lowTM_expo, hA, hB]⟩
  · rw [lowTM_mem_prect] at hv
    rw [mem_box]
    intro d
    fin_cases d <;> simp <;> omega
  · fin_cases d <;> rfl

/-- **Top coefficient count.** For `m ≥ 2`, `lowTM_lim (q^{d(m)} u^m)` is `1` for even `m` and `2`
for odd `m`: the normalised clusters of exponent `(d(m), m)` are the balanced rectangles
`{0} × [0, ⌊m/2⌋) × [0, ⌈m/2⌉)` and `{0} × [0, ⌈m/2⌉) × [0, ⌊m/2⌋)`. -/
theorem lowTM_lim_top (m : ℕ) (hm : 2 ≤ m) :
    lowTM_lim (lowT_mono (lowT_d m) m) = if Even m then 1 else 2 := by
  have he0 : lowT_mono (lowT_d m) m 0 = lowT_d (lowT_mono (lowT_d m) m 1) := by simp
  have he1 : 2 ≤ lowT_mono (lowT_d m) m 1 := by simp [hm]
  rw [lowTM_lim, Finset.sum_congr rfl fun T₀ _ ↦ lowTM_coeff_w_top T₀ he1 he0, Finset.sum_boole,
    lowTM_mono_one]
  have hb1 : lowT_Balanced m (m / 2) (m - m / 2) := Or.inl ⟨rfl, rfl⟩
  have hb2 : lowT_Balanced m (m - m / 2) (m / 2) := Or.inr ⟨rfl, rfl⟩
  have hF : (normClusters (lowT_d m)).filter
      (fun T₀ ↦ T₀.Nonempty ∧ lowTM_expo T₀ = lowT_mono (lowT_d m) m) =
      {lowT_prect 0 0 0 (m / 2) (m - m / 2), lowT_prect 0 0 0 (m - m / 2) (m / 2)} := by
    ext T₀
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hT₀, hne, hexp⟩
      obtain ⟨hA, hB⟩ := lowTM_mono_inj.1 hexp
      obtain ⟨x₀, y₀, z₀, a, b, hbal, rfl⟩ :=
        (lowT_allSet_eq_iff T₀ hne).1 (by rw [hA, hB])
      rw [hB] at hbal
      obtain ⟨ha, hb, -, -⟩ := lowTM_balanced_props hm hbal
      obtain ⟨rfl, rfl, rfl⟩ := lowTM_prect_norm ha hb hT₀
      rcases hbal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact (lowTM_prect_extremal hm hb1)
      · exact (lowTM_prect_extremal hm hb2)
  rw [hF]
  split_ifs with hev
  · have h : m - m / 2 = m / 2 := by
      obtain ⟨k, rfl⟩ := hev
      omega
    rw [h]
    simp
  · have hne : lowT_prect 0 0 0 (m / 2) (m - m / 2) ≠ lowT_prect 0 0 0 (m - m / 2) (m / 2) := by
      intro h
      have hodd : m - m / 2 = m / 2 + 1 := by
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · exact absurd ⟨k, by ring⟩ hev
        · omega
      have hv : (![0, (m / 2 : ℕ), 0] : Site) ∈ lowT_prect 0 0 0 (m - m / 2) (m / 2) := by
        rw [lowTM_mem_prect]
        simp only [lowTM_vec0, lowTM_vec1, lowTM_vec2, true_and]
        omega
      rw [← h, lowTM_mem_prect] at hv
      simp only [lowTM_vec1] at hv
      omega
    rw [Finset.card_pair hne]
    norm_num

end Ising3D
