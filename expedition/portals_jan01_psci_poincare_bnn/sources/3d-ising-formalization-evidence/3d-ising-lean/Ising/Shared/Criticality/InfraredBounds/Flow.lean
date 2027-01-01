import Ising.Shared.Criticality.InfraredBounds.Torus

/-!
# Infrared bound, stage IR-G: the multiscale flow

The test function `w = 1_B / s³ - 1 / L³` on the torus `(ℤ/L)³`, `L = 2^k s`, `B` the block of
side `s`, is the divergence of the explicit flow `infraFlow L s k = Σ_{j<k} infraLevel L (2^j s)`
(Thomson direction: no Poisson equation is solved), and the energy of this flow is at most
`21 / (2 s)`, uniformly in `k`.

* `infraDiv_infraFlow`: the divergence of the flow is `1_B / s³ - 1 / L³`.
* `infraEnergy_infraFlow_le`: its energy is at most `21 / (2 s)`.

Auxiliary facts: the one-dimensional identity `infraGam_sub`
(`γ_l(t) - γ_l(t - 1) = u_l(t) - u_{2l}(t)`), the divergence `infraLevel_div` and the energy
bound `infraLevel_energy_le` of one scale.
-/

namespace Ising3D

noncomputable section

/-! ### The one-dimensional profiles -/

/-- In `ZMod L`, `(t - 1).val = t.val - 1` when `t.val > 0`. -/
theorem infraFlow_val_sub_one {L : ℕ} [NeZero L] (t : ZMod L) (ht : 0 < t.val) :
    (t - 1).val = t.val - 1 := by
  have hlt := ZMod.val_lt t
  have h1 : (1 : ZMod L).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_sub (by rw [h1]; omega), h1]

/-- In `ZMod L`, `(t - 1).val = L - 1` when `t.val = 0`. -/
theorem infraFlow_val_sub_one_of_zero {L : ℕ} [NeZero L] (t : ZMod L) (ht : t.val = 0) :
    (t - 1).val = L - 1 := by
  have h0 : t = 0 := (ZMod.val_eq_zero t).1 ht
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  rw [h0, zero_sub, ZMod.val_neg_one]
  omega

/-- The ramp `F_l` is `(t + 1)/l` for `t + 1 ≤ l`. -/
theorem infraRamp_of_le (L : ℕ) {l : ℕ} (t : ZMod L) (h : t.val + 1 ≤ l) :
    infraRamp L l t = ((t.val : ℝ) + 1) / l := by
  rw [infraRamp, min_eq_left h, Nat.cast_add, Nat.cast_one]

/-- The ramp `F_l` is `1` for `t + 1 ≥ l`. -/
theorem infraRamp_of_ge (L : ℕ) {l : ℕ} (hl : 0 < l) (t : ZMod L) (h : l ≤ t.val + 1) :
    infraRamp L l t = 1 := by
  rw [infraRamp, min_eq_right h]
  exact div_self (Nat.cast_ne_zero.2 hl.ne')

/-- `F_l(t) - F_l(t - 1) = u_l(t)` away from the seam `t = 0`. -/
theorem infraRamp_sub {L : ℕ} [NeZero L] {l : ℕ} (hl : 0 < l) (t : ZMod L) (ht : 0 < t.val) :
    infraRamp L l t - infraRamp L l (t - 1) = infraBox1 L l t := by
  have hv := infraFlow_val_sub_one t ht
  by_cases h : t.val < l
  · have hc : ((t.val - 1 : ℕ) : ℝ) = (t.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [infraRamp_of_le L t (by omega), infraRamp_of_le L (t - 1) (by rw [hv]; omega), hv, hc,
      infraBox1]
    simp only [h, ↓reduceIte]
    ring
  · rw [infraRamp_of_ge L hl t (by omega), infraRamp_of_ge L hl (t - 1) (by rw [hv]; omega),
      infraBox1]
    simp only [h, ↓reduceIte, sub_self]

/-- **The one-dimensional flow identity**: `γ_l(t) - γ_l(t - 1) = u_l(t) - u_{2l}(t)` on
`ZMod L`, for `0 < l` and `2l ≤ L` (at `t = 0` the wrap-around term `γ_l(L - 1)` vanishes). -/
theorem infraGam_sub {L : ℕ} [NeZero L] {l : ℕ} (hl : 0 < l) (h2l : 2 * l ≤ L) (t : ZMod L) :
    infraGam L l t - infraGam L l (t - 1) = infraBox1 L l t - infraBox1 L (2 * l) t := by
  have h2 : 0 < 2 * l := by omega
  rcases Nat.eq_zero_or_pos t.val with ht | ht
  · have hv := infraFlow_val_sub_one_of_zero t ht
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
    rw [infraGam, infraGam, infraRamp_of_ge L hl (t - 1) (by rw [hv]; omega),
      infraRamp_of_ge L h2 (t - 1) (by rw [hv]; omega),
      infraRamp_of_le L (l := l) t (by omega), infraRamp_of_le L (l := 2 * l) t (by omega),
      infraBox1, infraBox1]
    simp only [ht, hl, h2, ↓reduceIte, Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat,
      sub_self, sub_zero]
    field_simp
  · have e1 := infraRamp_sub hl t ht
    have e2 := infraRamp_sub h2 t ht
    rw [infraGam, infraGam]
    linear_combination e1 - e2

/-- `0 ≤ γ_l ≤ 1/2`, and `γ_l(t) = 0` for `t ≥ 2l`: in particular
`γ_l(t)² ≤ 1[t < 2l]/4`. -/
theorem infraGam_sq_le (L : ℕ) {l : ℕ} (hl : 0 < l) (t : ZMod L) :
    infraGam L l t ^ 2 ≤ if t.val < 2 * l then 1 / 4 else 0 := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have h2 : 0 < 2 * l := by omega
  rcases Nat.lt_or_ge t.val (2 * l) with h | h
  · simp only [h, ↓reduceIte]
    have hb : 0 ≤ infraGam L l t ∧ infraGam L l t ≤ 1 / 2 := by
      rw [infraGam, infraRamp_of_le L (l := 2 * l) t (by omega)]
      push_cast
      rcases Nat.lt_or_ge t.val l with h' | h'
      · rw [infraRamp_of_le L (l := l) t (by omega)]
        have hv : (t.val : ℝ) + 1 ≤ l := by exact_mod_cast (by omega : t.val + 1 ≤ l)
        have hv0 : (0 : ℝ) ≤ (t.val : ℝ) + 1 := by positivity
        have e : ((t.val : ℝ) + 1) / l - ((t.val : ℝ) + 1) / (2 * l) =
            ((t.val : ℝ) + 1) / (2 * l) := by
          field_simp
          ring
        rw [e]
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        linarith
      · rw [infraRamp_of_ge L hl t (by omega)]
        have hv : (t.val : ℝ) + 1 ≤ 2 * l := by
          exact_mod_cast (by omega : t.val + 1 ≤ 2 * l)
        have hv' : (l : ℝ) ≤ (t.val : ℝ) + 1 := by exact_mod_cast (by omega : l ≤ t.val + 1)
        constructor
        · rw [sub_nonneg, div_le_one (by positivity)]
          exact hv
        · have : (1 : ℝ) / 2 ≤ ((t.val : ℝ) + 1) / (2 * l) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          linarith
    nlinarith [hb.1, hb.2]
  · have h1 : ¬ t.val < 2 * l := by omega
    simp only [h1, ↓reduceIte]
    rw [infraGam, infraRamp_of_ge L hl t (by omega), infraRamp_of_ge L h2 t (by omega)]
    norm_num

/-- At most `l` elements of `ZMod L` have `val < l`. -/
theorem infraFlow_card_val_lt (L l : ℕ) [NeZero L] :
    (Finset.univ.filter fun t : ZMod L ↦ t.val < l).card ≤ l := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun t : ZMod L ↦ t.val < l)
    (t := Finset.range l) ZMod.val
    (fun t ht ↦ Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2))
    (ZMod.val_injective L).injOn
  rwa [Finset.card_range] at h

/-- `Σ_t u_l(t)² ≤ 1/l`. -/
theorem infraBox1_sum_sq_le (L : ℕ) [NeZero L] {l : ℕ} (hl : 0 < l) :
    ∑ t : ZMod L, infraBox1 L l t ^ 2 ≤ 1 / (l : ℝ) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have h1 : ∑ t : ZMod L, infraBox1 L l t ^ 2 =
      ((Finset.univ.filter fun t : ZMod L ↦ t.val < l).card : ℝ) * ((l : ℝ)⁻¹) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold infraBox1
    split_ifs <;> simp
  have h2 : ((Finset.univ.filter fun t : ZMod L ↦ t.val < l).card : ℝ) ≤ l := by
    exact_mod_cast infraFlow_card_val_lt L l
  rw [h1]
  calc ((Finset.univ.filter fun t : ZMod L ↦ t.val < l).card : ℝ) * ((l : ℝ)⁻¹) ^ 2
      ≤ (l : ℝ) * ((l : ℝ)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 1 / (l : ℝ) := by
      field_simp

/-- `Σ_t γ_l(t)² ≤ l/2`. -/
theorem infraGam_sum_sq_le (L : ℕ) [NeZero L] {l : ℕ} (hl : 0 < l) :
    ∑ t : ZMod L, infraGam L l t ^ 2 ≤ (l : ℝ) / 2 := by
  have h2 : ((Finset.univ.filter fun t : ZMod L ↦ t.val < 2 * l).card : ℝ) ≤ ((2 * l : ℕ) : ℝ) := by
    exact_mod_cast infraFlow_card_val_lt L (2 * l)
  calc ∑ t : ZMod L, infraGam L l t ^ 2
      ≤ ∑ t : ZMod L, if t.val < 2 * l then (1 / 4 : ℝ) else 0 :=
        Finset.sum_le_sum fun t _ ↦ infraGam_sq_le L hl t
    _ = ((Finset.univ.filter fun t : ZMod L ↦ t.val < 2 * l).card : ℝ) * (1 / 4) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> simp
    _ ≤ ((2 * l : ℕ) : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_right h2 (by norm_num)
    _ = (l : ℝ) / 2 := by
        push_cast
        ring

/-! ### One scale -/

/-- The first component of the product flow of scale `l`. -/
theorem infraLevel_zero (L l : ℕ) (x : InfraSite L) :
    infraLevel L l x 0 = infraGam L l (x 0) * infraBox1 L l (x 1) * infraBox1 L l (x 2) := rfl

/-- The second component of the product flow of scale `l`. -/
theorem infraLevel_one (L l : ℕ) (x : InfraSite L) :
    infraLevel L l x 1 =
      infraBox1 L (2 * l) (x 0) * infraGam L l (x 1) * infraBox1 L l (x 2) := rfl

/-- The third component of the product flow of scale `l`. -/
theorem infraLevel_two (L l : ℕ) (x : InfraSite L) :
    infraLevel L l x 2 =
      infraBox1 L (2 * l) (x 0) * infraBox1 L (2 * l) (x 1) * infraGam L l (x 2) := rfl

/-- **The divergence of one scale**: `div (infraLevel L l) = U_l - U_{2l}` with
`U_l(x) = u_l(x₀) u_l(x₁) u_l(x₂)`, for `0 < l` and `2l ≤ L`. -/
theorem infraLevel_div {L : ℕ} [NeZero L] {l : ℕ} (hl : 0 < l) (h2l : 2 * l ≤ L)
    (x : InfraSite L) :
    infraDiv (infraLevel L l) x =
      infraBox1 L l (x 0) * infraBox1 L l (x 1) * infraBox1 L l (x 2) -
        infraBox1 L (2 * l) (x 0) * infraBox1 L (2 * l) (x 1) * infraBox1 L (2 * l) (x 2) := by
  have h00 : (x - infraUnit L 0) 0 = x 0 - 1 := by simp [infraUnit]
  have h01 : (x - infraUnit L 0) 1 = x 1 := by simp [infraUnit]
  have h02 : (x - infraUnit L 0) 2 = x 2 := by simp [infraUnit]
  have h10 : (x - infraUnit L 1) 0 = x 0 := by simp [infraUnit]
  have h11 : (x - infraUnit L 1) 1 = x 1 - 1 := by simp [infraUnit]
  have h12 : (x - infraUnit L 1) 2 = x 2 := by simp [infraUnit]
  have h20 : (x - infraUnit L 2) 0 = x 0 := by simp [infraUnit]
  have h21 : (x - infraUnit L 2) 1 = x 1 := by simp [infraUnit]
  have h22 : (x - infraUnit L 2) 2 = x 2 - 1 := by simp [infraUnit]
  have g0 := infraGam_sub hl h2l (x 0)
  have g1 := infraGam_sub hl h2l (x 1)
  have g2 := infraGam_sub hl h2l (x 2)
  rw [infraDiv, Fin.sum_univ_three, infraLevel_zero, infraLevel_zero, infraLevel_one,
    infraLevel_one, infraLevel_two, infraLevel_two, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  linear_combination (infraBox1 L l (x 1) * infraBox1 L l (x 2)) * g0 +
    (infraBox1 L (2 * l) (x 0) * infraBox1 L l (x 2)) * g1 +
    (infraBox1 L (2 * l) (x 0) * infraBox1 L (2 * l) (x 1)) * g2

/-- The product `U_s` of the box profiles of scale `s` is `1_B / s³`, `B` the block of
side `s`. -/
theorem infraBox1_prod_eq (L s : ℕ) [NeZero L] (x : InfraSite L) :
    infraBox1 L s (x 0) * infraBox1 L s (x 1) * infraBox1 L s (x 2) =
      if x ∈ infraBlock L s then 1 / (s : ℝ) ^ 3 else 0 := by
  by_cases h : x ∈ infraBlock L s
  · have h' : ∀ i, (x i).val < s := by simpa [infraBlock] using h
    simp only [h, ↓reduceIte, infraBox1, h' 0, h' 1, h' 2]
    ring
  · simp only [h, ↓reduceIte]
    have h' : ¬ ∀ i, (x i).val < s := by simpa [infraBlock] using h
    rw [not_forall] at h'
    obtain ⟨i, hi⟩ := h'
    fin_cases i
    · have : infraBox1 L s (x 0) = 0 := by
        unfold infraBox1
        simpa using fun h0 ↦ absurd h0 hi
      rw [this, zero_mul, zero_mul]
    · have : infraBox1 L s (x 1) = 0 := by
        unfold infraBox1
        simpa using fun h0 ↦ absurd h0 hi
      rw [this, mul_zero, zero_mul]
    · have : infraBox1 L s (x 2) = 0 := by
        unfold infraBox1
        simpa using fun h0 ↦ absurd h0 hi
      rw [this, mul_zero]

/-- The product `U_L` of the box profiles of scale `L` is the constant `1 / L³`. -/
theorem infraBox1_prod_self (L : ℕ) [NeZero L] (x : InfraSite L) :
    infraBox1 L L (x 0) * infraBox1 L L (x 1) * infraBox1 L L (x 2) = 1 / (L : ℝ) ^ 3 := by
  simp only [infraBox1, ZMod.val_lt, ↓reduceIte]
  ring

/-- A sum over the torus of a product of functions of the three coordinates factorises. -/
theorem infraFlow_sum_prod3 {L : ℕ} [NeZero L] (a b c : ZMod L → ℝ) :
    ∑ x : InfraSite L, a (x 0) * b (x 1) * c (x 2) =
      (∑ t, a t) * (∑ t, b t) * ∑ t, c t := by
  have h := Finset.prod_univ_sum (fun _ : Fin 3 ↦ (Finset.univ : Finset (ZMod L)))
    (fun i t ↦ (![a, b, c] i) t)
  simp only [Fin.prod_univ_three, Fintype.piFinset_univ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h
  simpa using h.symm

/-- **The energy of one scale**: the product flow of scale `l` has energy at most
`(l/2)(1 + 1/2 + 1/4)/l² = 7/(8l)`. -/
theorem infraLevel_energy_le (L : ℕ) [NeZero L] {l : ℕ} (hl : 0 < l) :
    infraEnergy (infraLevel L l) ≤ 7 / (8 * (l : ℝ)) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hΓ := infraGam_sum_sq_le L hl
  have hA := infraBox1_sum_sq_le L hl
  have hA' : ∑ t : ZMod L, infraBox1 L (2 * l) t ^ 2 ≤ 1 / (2 * (l : ℝ)) := by
    have h := infraBox1_sum_sq_le L (show 0 < 2 * l by omega)
    push_cast at h
    exact h
  have hE : infraEnergy (infraLevel L l) =
      (∑ t : ZMod L, infraGam L l t ^ 2) * (∑ t : ZMod L, infraBox1 L l t ^ 2) *
          (∑ t : ZMod L, infraBox1 L l t ^ 2) +
        (∑ t : ZMod L, infraBox1 L (2 * l) t ^ 2) * (∑ t : ZMod L, infraGam L l t ^ 2) *
          (∑ t : ZMod L, infraBox1 L l t ^ 2) +
        (∑ t : ZMod L, infraBox1 L (2 * l) t ^ 2) * (∑ t : ZMod L, infraBox1 L (2 * l) t ^ 2) *
          (∑ t : ZMod L, infraGam L l t ^ 2) := by
    unfold infraEnergy
    simp only [Fin.sum_univ_three, infraLevel_zero, infraLevel_one, infraLevel_two, mul_pow]
    have e1 := infraFlow_sum_prod3 (L := L) (fun t ↦ infraGam L l t ^ 2)
      (fun t ↦ infraBox1 L l t ^ 2) (fun t ↦ infraBox1 L l t ^ 2)
    have e2 := infraFlow_sum_prod3 (L := L) (fun t ↦ infraBox1 L (2 * l) t ^ 2)
      (fun t ↦ infraGam L l t ^ 2) (fun t ↦ infraBox1 L l t ^ 2)
    have e3 := infraFlow_sum_prod3 (L := L) (fun t ↦ infraBox1 L (2 * l) t ^ 2)
      (fun t ↦ infraBox1 L (2 * l) t ^ 2) (fun t ↦ infraGam L l t ^ 2)
    beta_reduce at e1 e2 e3
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3]
  rw [hE]
  have e : (l : ℝ) / 2 * (1 / l) * (1 / l) + 1 / (2 * (l : ℝ)) * (l / 2) * (1 / l) +
      1 / (2 * (l : ℝ)) * (1 / (2 * l)) * (l / 2) = 7 / (8 * (l : ℝ)) := by
    field_simp
    ring
  rw [← e]
  gcongr

/-! ### The multiscale flow -/

/-- A finite geometric sum with ratio in `[0, 1)` is at most `1/(1 - r)`. -/
theorem infraFlow_geom_sum_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
  rw [geom_sum_eq h1.ne, ← neg_sub 1 (r ^ k), ← neg_sub 1 r, neg_div_neg_eq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 k]) (by linarith)

/-- **The divergence of the multiscale flow** (IR-G): for `L = 2^k s`, `s > 0`, the flow
`infraFlow L s k` has divergence `1_B / s³ - 1 / L³`, where `B = infraBlock L s` is the block of
side `s`.

Proof: `γ_l(t) - γ_l(t - 1) = u_l(t) - u_{2l}(t)` on `ZMod L` for `2l ≤ L` (at `t = 0` the
wrap-around term `γ_l(L - 1)` vanishes), so `div (infraLevel L l) = U_l - U_{2l}` with
`U_l(x) = Π_i u_l(x_i)`; the sum over the scales `l = 2^j s`, `j < k`, telescopes to
`U_s - U_L`. -/
theorem infraDiv_infraFlow (L s k : ℕ) [NeZero L] (hs : 0 < s) (hL : L = 2 ^ k * s)
    (x : InfraSite L) :
    infraDiv (infraFlow L s k) x =
      (if x ∈ infraBlock L s then 1 / (s : ℝ) ^ 3 else 0) - 1 / (L : ℝ) ^ 3 := by
  have h1 : infraDiv (infraFlow L s k) x =
      ∑ j ∈ Finset.range k, infraDiv (infraLevel L (2 ^ j * s)) x := by
    unfold infraDiv infraFlow
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_sub_distrib]
  have h2 : ∑ j ∈ Finset.range k, infraDiv (infraLevel L (2 ^ j * s)) x =
      ∑ j ∈ Finset.range k,
        ((fun j : ℕ ↦ infraBox1 L (2 ^ j * s) (x 0) * infraBox1 L (2 ^ j * s) (x 1) *
            infraBox1 L (2 ^ j * s) (x 2)) j -
          (fun j : ℕ ↦ infraBox1 L (2 ^ j * s) (x 0) * infraBox1 L (2 ^ j * s) (x 1) *
            infraBox1 L (2 ^ j * s) (x 2)) (j + 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hpos : 0 < 2 ^ j * s := by positivity
    have e : 2 ^ (j + 1) * s = 2 * (2 ^ j * s) := by ring
    have hle : 2 * (2 ^ j * s) ≤ L := by
      rw [hL, ← e]
      exact Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) hj)
    simp only [e]
    exact infraLevel_div hpos hle x
  rw [h1, h2, Finset.sum_range_sub']
  simp only [pow_zero, one_mul]
  rw [← hL, infraBox1_prod_eq, infraBox1_prod_self]

/-- **The energy of the multiscale flow** (IR-G): `Σ_{x,i} g(x,i)² ≤ 21 / (2 s)` for
`g = infraFlow L s k`, uniformly in `k` (and in `L`).

Proof: `0 ≤ γ_l ≤ 1/2`, `γ_l(t) = 0` for `t ≥ 2l`, `Σ_t u_l(t)² ≤ 1/l`, so the energy of
`infraLevel L l` is at most `(l/2)(1 + 1/2 + 1/4)/l² = 7/(8l)`; then the weighted
Cauchy–Schwarz inequality with weights `(3/4)^j` over the scales `l = 2^j s`:
`E ≤ (Σ_j (3/4)^j) (Σ_j (4/3)^j 7/(8 · 2^j s)) ≤ 4 · 3 · 7/(8s)`. -/
theorem infraEnergy_infraFlow_le (L s k : ℕ) [NeZero L] (hs : 0 < s) :
    infraEnergy (infraFlow L s k) ≤ 21 / (2 * s) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hwpos : ∀ j : ℕ, (0 : ℝ) < (3 / 4 : ℝ) ^ j := fun j ↦ by positivity
  -- pointwise weighted Cauchy–Schwarz
  have hcs : ∀ (x : InfraSite L) (i : Fin 3), infraFlow L s k x i ^ 2 ≤
      (∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j) *
        ∑ j ∈ Finset.range k, infraLevel L (2 ^ j * s) x i ^ 2 / (3 / 4 : ℝ) ^ j := by
    intro x i
    unfold infraFlow
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ ↦ (hwpos j).le)
      (fun j _ ↦ div_nonneg (sq_nonneg _) (hwpos j).le) fun j _ ↦ le_of_eq ?_
    have := (hwpos j).ne'
    field_simp
  -- the energy of the scales
  have hlev : ∀ j ∈ Finset.range k,
      infraEnergy (infraLevel L (2 ^ j * s)) / (3 / 4 : ℝ) ^ j ≤
        7 / (8 * (s : ℝ)) * (2 / 3 : ℝ) ^ j := by
    intro j _
    have h := infraLevel_energy_le L (show 0 < 2 ^ j * s by positivity)
    have h' := div_le_div_of_nonneg_right h (hwpos j).le
    refine h'.trans (le_of_eq ?_)
    have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by
      rw [← mul_pow]
      norm_num
    push_cast
    rw [div_pow, div_pow, h4]
    field_simp
  have hW : ∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j ≤ 4 := by
    have h := infraFlow_geom_sum_le (r := 3 / 4) (by norm_num) (by norm_num) k
    norm_num at h
    exact h
  have hG : ∑ j ∈ Finset.range k, (2 / 3 : ℝ) ^ j ≤ 3 := by
    have h := infraFlow_geom_sum_le (r := 2 / 3) (by norm_num) (by norm_num) k
    norm_num at h
    exact h
  have hS : ∑ j ∈ Finset.range k, infraEnergy (infraLevel L (2 ^ j * s)) / (3 / 4 : ℝ) ^ j ≤
      7 / (8 * (s : ℝ)) * 3 := by
    calc ∑ j ∈ Finset.range k, infraEnergy (infraLevel L (2 ^ j * s)) / (3 / 4 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range k, 7 / (8 * (s : ℝ)) * (2 / 3 : ℝ) ^ j := Finset.sum_le_sum hlev
      _ = 7 / (8 * (s : ℝ)) * ∑ j ∈ Finset.range k, (2 / 3 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ 7 / (8 * (s : ℝ)) * 3 := mul_le_mul_of_nonneg_left hG (by positivity)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range k,
      infraEnergy (infraLevel L (2 ^ j * s)) / (3 / 4 : ℝ) ^ j :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg
      (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (hwpos j).le
  -- summing the pointwise inequality
  have hsum : infraEnergy (infraFlow L s k) ≤ (∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j) *
      ∑ j ∈ Finset.range k, infraEnergy (infraLevel L (2 ^ j * s)) / (3 / 4 : ℝ) ^ j := by
    calc infraEnergy (infraFlow L s k)
        ≤ ∑ x : InfraSite L, ∑ i : Fin 3, (∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j) *
            ∑ j ∈ Finset.range k, infraLevel L (2 ^ j * s) x i ^ 2 / (3 / 4 : ℝ) ^ j :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i _ ↦ hcs x i
      _ = (∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j) * ∑ x : InfraSite L, ∑ i : Fin 3,
            ∑ j ∈ Finset.range k, infraLevel L (2 ^ j * s) x i ^ 2 / (3 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
      _ = _ := by
          congr 1
          rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          unfold infraEnergy
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_div]
  calc infraEnergy (infraFlow L s k)
      ≤ (∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j) *
          ∑ j ∈ Finset.range k, infraEnergy (infraLevel L (2 ^ j * s)) / (3 / 4 : ℝ) ^ j := hsum
    _ ≤ 4 * (7 / (8 * (s : ℝ)) * 3) := mul_le_mul hW hS hS0 (by norm_num)
    _ = 21 / (2 * s) := by
        field_simp
        ring

end

end Ising3D
