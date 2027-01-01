import Ising.Shared.Theta.Growth.Involution

/-!
# The Galois action on the theta coordinates

Proposition `prop:theta` of the combined manuscript ("Degree, Galois action and poles"), after
base change to the coordinate `z` of the library: for every odd integer `c` there is an
`F₂(z)`-automorphism `τ_c` of the theta field `L_n = thetaTowerField modTwoS n` acting on all
theta coordinates of levels `l ≤ n` by `u_{l,r} ↦ u_{l,cr}` (`combG_exists_aut`).

* `combG_theta_adj`, `combG_U_adj`: the adjacent-index identity (B.3) twisted by an odd `c`:
  `u_{cr} u_{c(r+2)} = Δ^{4^v} (u_{l,cb}^{8·4^v} u_c² + u_{l,cb+2^{l+1}}^{8·4^v} u_{2^{L+1}-c}²)`
  for `r + 1 = 2^{v+1} b`, `b` odd, at level `L = l + v + 1`. It is the library's product
  identity `artTower_T_mul` at `(a, b) = (c(r + 1), -c)`; for `c = 1` it is `artTower_U_adj`.
* `combG_lift`: an automorphism `σ` of `L_n` extends to `L_{n+1} = L_n ⊕ L_n w_n`
  (`w_n² + w_n = A_n`) by `a + b w_n ↦ σ(a) + σ(b) w'` as soon as `w' ∈ L_{n+1}` satisfies
  `w'² + w' = σ(A_n)`.
* `combG_act_top`: an automorphism of `L_{n+1}` acting by `c` on the levels `≤ n` and with
  `u_{n+1,1} ↦ u_{n+1,c}` acts by `c` on all of level `n + 1` (induction along the odd
  representatives with the twisted adjacent identity, as in `artTower_sigma_U`).
* `combG_exists_aut`: induction on `n`, extending `τ_c` with `w' = u_{n+1,c}/u_{n,c}`, which
  satisfies the required equation by the quadratic relation `thetaTowerField_U_quadratic` at
  the index `c`.
-/

open PowerSeries

namespace Ising3D

/-! ## The twisted adjacent-index identity -/

/-- **Twisted adjacent-index identity** at level `L = l + v + 1` (modulus `2^{L+2}`): for odd
`c`, odd `b` and `r + 1 = 2^{v+1} b`,
`θ_{cr} θ_{c(r+2)} = q^{4^v} (θ_{l,cb}^{8·4^v} θ_c² + θ_{l,cb+2^{l+1}}^{8·4^v} θ_{2^{L+1}-c}²)`.
It is `artTower_T_mul` with `(a, b) = (c(r + 1), -c)`. -/
theorem combG_theta_adj (l v : ℕ) {c r b : ℤ} (hc : Odd c) (hb : Odd b)
    (hr : r + 1 = 2 ^ (v + 1) * b) :
    thetaTowerLevelTheta (l + v + 1) (c * r) * thetaTowerLevelTheta (l + v + 1) (c * (r + 2)) =
      X ^ (4 ^ v) * (thetaTowerLevelTheta l (c * b) ^ (8 * 4 ^ v) *
          thetaTowerLevelTheta (l + v + 1) c ^ 2 +
        thetaTowerLevelTheta l (c * b + 2 ^ (l + 1)) ^ (8 * 4 ^ v) *
          thetaTowerLevelTheta (l + v + 1) (2 ^ (l + v + 2) - c) ^ 2) := by
  have hm : (2 ^ (l + v + 2) : ℕ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hG := artTower_T_mul hm (c * (r + 1)) (-c)
  have hM : 2 * 2 ^ (l + v + 2) = 2 ^ (l + v + 1 + 2) := by ring
  have hM' : 2 ^ (l + v + 1 + 2) = 2 ^ (v + 1) * 2 ^ (l + 2) := by ring
  rw [show c * (r + 1) + -c = c * r by ring, show c * (r + 1) - -c = c * (r + 2) by ring,
    hM] at hG
  have hro : Odd r := by
    have : r = 2 * (2 ^ v * b - 1) + 1 := by rw [← add_sub_cancel_right r 1, hr]; ring
    exact ⟨_, this⟩
  have hcr : Odd (c * r) := hc.mul hro
  have hcr2 : Odd (c * (r + 2)) := hc.mul (hro.add_even even_two)
  have hcb : Odd (c * b) := hc.mul hb
  have hcb2 : Odd (c * b + 2 ^ (l + 1)) := hcb.add_even (Even.pow_of_ne_zero even_two (by omega))
  have hm1 : Odd ((2 : ℤ) ^ (l + v + 2) - c) :=
    (Even.pow_of_ne_zero even_two (by omega)).sub_odd hc
  have hcpow : (2 ^ (v + 1) : ℕ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hE : (2 ^ (v + 1)) ^ 2 = 2 ^ (2 * v + 2) := by ring
  have h1 : artTower_T (2 ^ (l + v + 1 + 2)) (c * (r + 1)) =
      (X * thetaTowerLevelTheta l (c * b) ^ 8) ^ (4 * 4 ^ v) := by
    rw [hM', show c * (r + 1) = ((2 ^ (v + 1) : ℕ) : ℤ) * (c * b) by rw [hr]; push_cast; ring,
      artTower_T_scale hcpow, artTower_T_odd l hcb,
      artTower_expand_two_pow' (2 * v + 2) _ _ _ hE]
    congr 1
    rw [hE, pow_add, pow_mul, mul_comm]
    norm_num
  have h2 : artTower_T (2 ^ (l + v + 1 + 2)) (c * (r + 1) + ((2 ^ (l + v + 2) : ℕ) : ℤ)) =
      (X * thetaTowerLevelTheta l (c * b + 2 ^ (l + 1)) ^ 8) ^ (4 * 4 ^ v) := by
    rw [hM', show c * (r + 1) + ((2 ^ (l + v + 2) : ℕ) : ℤ) = ((2 ^ (v + 1) : ℕ) : ℤ) *
        (c * b + 2 ^ (l + 1)) by rw [hr]; push_cast; ring,
      artTower_T_scale hcpow, artTower_T_odd l hcb2,
      artTower_expand_two_pow' (2 * v + 2) _ _ _ hE]
    congr 1
    rw [hE, pow_add, pow_mul, mul_comm]
    norm_num
  have h3 : artTower_T (2 ^ (l + v + 1 + 2)) (-c) =
      X * thetaTowerLevelTheta (l + v + 1) c ^ 8 := by
    rw [artTower_T_congr_add (a' := c) (by simp), artTower_T_odd _ hc]
  have h4 : artTower_T (2 ^ (l + v + 1 + 2)) (-c + ((2 ^ (l + v + 2) : ℕ) : ℤ)) =
      X * thetaTowerLevelTheta (l + v + 1) (2 ^ (l + v + 2) - c) ^ 8 := by
    rw [show -c + ((2 ^ (l + v + 2) : ℕ) : ℤ) = 2 ^ (l + v + 2) - c by push_cast; ring,
      artTower_T_odd _ hm1]
  rw [artTower_T_odd _ hcr, artTower_T_odd _ hcr2, h1, h2, h3, h4] at hG
  -- take eighth roots
  have h8 : ∀ x y : (ZMod 2)⟦X⟧, x ^ 8 = y ^ 8 → x = y := fun x y h ↦ by
    have e : ∀ z : (ZMod 2)⟦X⟧, z ^ 8 = ((z ^ 2) ^ 2) ^ 2 := fun z ↦ by ring
    rw [e, e] at h
    exact bulkModTwo_sq_injective _ _ (bulkModTwo_sq_injective _ _
      (bulkModTwo_sq_injective _ _ h))
  refine h8 _ _ ((mul_right_injective₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod 2)))) ?_)
  simp only
  rw [artTower_add_sq] at hG
  calc X ^ 2 * (thetaTowerLevelTheta (l + v + 1) (c * r) *
        thetaTowerLevelTheta (l + v + 1) (c * (r + 2))) ^ 8
      = X * thetaTowerLevelTheta (l + v + 1) (c * r) ^ 8 *
          (X * thetaTowerLevelTheta (l + v + 1) (c * (r + 2)) ^ 8) := by ring
    _ = _ := hG
    _ = _ := by rw [mul_pow (X ^ 4 ^ v), artTower_add_pow_eight]; ring

/-- **Twisted adjacent-index identity for theta ratios** at a point `g` without constant term:
for odd `c`, odd `b`, `r + 1 = 2^{v+1} b`, at level `L = l + v + 1`,
`u_{cr} u_{c(r+2)} = Δ^{4^v} (u_{l,cb}^{8·4^v} u_c² + u_{l,cb+2^{l+1}}^{8·4^v} u_{2^{L+1}-c}²)`. -/
theorem combG_U_adj (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (l v : ℕ) {c r b : ℤ}
    (hc : Odd c) (hb : Odd b) (hr : r + 1 = 2 ^ (v + 1) * b) :
    thetaTowerU g (l + v + 1) (c * r) * thetaTowerU g (l + v + 1) (c * (r + 2)) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^ (4 ^ v) *
        (thetaTowerU g l (c * b) ^ (8 * 4 ^ v) * thetaTowerU g (l + v + 1) c ^ 2 +
          thetaTowerU g l (c * b + 2 ^ (l + 1)) ^ (8 * 4 ^ v) *
            thetaTowerU g (l + v + 1) (2 ^ (l + v + 2) - c) ^ 2) := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  have hY : φ thetaTowerJacobi ≠ 0 := by
    rw [hφ]
    exact thetaTowerField_comp_ne_zero g hg _ (by
      rw [thetaTowerField_jacobi_constantCoeff]
      exact one_ne_zero)
  have h := congrArg φ (combG_theta_adj l v hc hb hr)
  simp only [map_mul, map_add, map_pow] at h
  simp only [thetaTowerU, ← hφ, map_mul, map_pow]
  have hYk : φ thetaTowerJacobi ^ (8 * 4 ^ v) * (φ thetaTowerJacobi)⁻¹ ^ (8 * 4 ^ v) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hY, one_pow]
  field_simp
  linear_combination h - (φ X ^ 4 ^ v * (φ (thetaTowerLevelTheta l (c * b)) ^ (8 * 4 ^ v) *
    φ (thetaTowerLevelTheta (l + v + 1) c) ^ 2 +
      φ (thetaTowerLevelTheta l (c * b + 2 ^ (l + 1))) ^ (8 * 4 ^ v) *
        φ (thetaTowerLevelTheta (l + v + 1) (2 ^ (l + v + 2) - c)) ^ 2)) * hYk

/-! ## Automorphisms extended by the identity -/

section Ext

variable {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}

/-- The identity automorphism extends to the identity map. -/
theorem combG_ext_refl (x : LaurentSeries (ZMod 2)) :
    artTower_ext (AlgEquiv.refl : L ≃ₐ[RatFunc (ZMod 2)] L) x = x := by
  unfold artTower_ext
  split_ifs <;> rfl

/-- Extension commutes with composition: `(σ τ)(x) = σ(τ(x))` for `x ∈ L`. -/
theorem combG_ext_mul (σ τ : L ≃ₐ[RatFunc (ZMod 2)] L) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) : artTower_ext (σ * τ) x = artTower_ext σ (artTower_ext τ x) := by
  rw [artTower_ext_apply _ hx, artTower_ext_apply _ hx, artTower_ext_apply _ (τ ⟨x, hx⟩).2]
  rfl

/-- `σ(1) = 1`. -/
theorem combG_ext_one (σ : L ≃ₐ[RatFunc (ZMod 2)] L) : artTower_ext σ 1 = 1 := by
  have h := artTower_ext_algebraMap σ 1
  rwa [map_one] at h

/-- Extension commutes with differences of elements of `L`. -/
theorem combG_ext_sub (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {x y : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) (hy : y ∈ L) : artTower_ext σ (x - y) = artTower_ext σ x - artTower_ext σ y := by
  have h := artTower_ext_add σ (sub_mem hx hy) hy
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

end Ext

/-- Theta ratios of even index vanish. -/
theorem combG_U_even (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (l : ℕ) {r : ℤ}
    (hr : Even r) : thetaTowerU g l r = 0 := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  rw [thetaTowerU, ← hφ, artTower_theta_even _ hr, map_zero, zero_div]

/-- Every theta ratio of level `l` (any integer index) lies in `L_l`. -/
theorem combG_U_mem (l : ℕ) (r : ℤ) : thetaTowerU modTwoS l r ∈ thetaTowerField modTwoS l := by
  rcases Int.even_or_odd r with he | ho
  · rw [combG_U_even modTwoS modTwo_S_spec.2.1 l he]
    exact zero_mem _
  · exact artTower_U_mem l ho

/-- Two automorphisms of `L_n` that agree on the theta ratios of the odd representatives of all
levels `l ≤ n` are equal. -/
theorem combG_aut_ext (n : ℕ)
    {σ τ : thetaTowerField modTwoS n ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n}
    (h : ∀ l ≤ n, ∀ r ∈ thetaTowerOdd l,
      artTower_ext σ (thetaTowerU modTwoS l r) = artTower_ext τ (thetaTowerU modTwoS l r)) :
    σ = τ := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine IntermediateField.adjoin_algHom_ext (F := RatFunc (ZMod 2))
    (s := thetaTowerGens modTwoS n) ?_
  rintro _ ⟨l, hl, r, hr, rfl⟩
  have hx : thetaTowerU modTwoS l r ∈ thetaTowerField modTwoS n :=
    IntermediateField.subset_adjoin _ _ ⟨l, hl, r, hr, rfl⟩
  have e := h l hl r hr
  rw [artTower_ext_apply _ hx, artTower_ext_apply _ hx] at e
  exact Subtype.ext e

/-! ## Extending an automorphism through the last quadratic step -/

section Lift

variable (n : ℕ) (σ : thetaTowerField modTwoS n ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n)
  (w' : LaurentSeries (ZMod 2))

/-- The `L_n`-coordinate `a = x - b w_n` of `x = a + b w_n ∈ L_{n+1}` lies in `L_n`. -/
theorem combG_coeffA_mem {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) :
    x - artTower_coeffW n x * artTower_w n ∈ thetaTowerField modTwoS n := by
  obtain ⟨-, a, ha, ex⟩ := artTower_coeffW_spec n hx
  have e : x - artTower_coeffW n x * artTower_w n = a := by linear_combination ex
  rw [e]
  exact ha

/-- The candidate extension `a + b w_n ↦ σ(a) + σ(b) w'` of `σ` to `L_{n+1}`. -/
noncomputable def combG_liftFun (x : LaurentSeries (ZMod 2)) : LaurentSeries (ZMod 2) :=
  artTower_ext σ (x - artTower_coeffW n x * artTower_w n) +
    artTower_ext σ (artTower_coeffW n x) * w'

/-- The candidate extension maps `L_{n+1}` to itself when `w' ∈ L_{n+1}`. -/
theorem combG_liftFun_mem (hw'm : w' ∈ thetaTowerField modTwoS (n + 1))
    {x : LaurentSeries (ZMod 2)} (hx : x ∈ thetaTowerField modTwoS (n + 1)) :
    combG_liftFun n σ w' x ∈ thetaTowerField modTwoS (n + 1) :=
  add_mem (thetaTower_mono modTwoS (Nat.le_succ n) (artTower_ext_mem σ (combG_coeffA_mem n hx)))
    (mul_mem (thetaTower_mono modTwoS (Nat.le_succ n)
      (artTower_ext_mem σ (artTower_coeffW_spec n hx).1)) hw'm)

/-- On `L_n` the candidate extension is `σ`. -/
theorem combG_liftFun_of_mem {x : LaurentSeries (ZMod 2)} (hx : x ∈ thetaTowerField modTwoS n) :
    combG_liftFun n σ w' x = artTower_ext σ x := by
  rw [combG_liftFun, artTower_coeffW_of_mem n hx, zero_mul, sub_zero, artTower_ext_zero,
    zero_mul, add_zero]

/-- The coefficient of `w_n` in `w_n` is `1`. -/
theorem combG_coeffW_w : artTower_coeffW n (artTower_w n) = 1 :=
  artTower_coeffW_eq n (zero_mem _) (one_mem _) (by ring)

/-- The candidate extension sends `w_n` to `w'`. -/
theorem combG_liftFun_w : combG_liftFun n σ w' (artTower_w n) = w' := by
  rw [combG_liftFun, combG_coeffW_w, one_mul, sub_self, artTower_ext_zero, combG_ext_one,
    zero_add, one_mul]

/-- The candidate extension is additive on `L_{n+1}`. -/
theorem combG_liftFun_add {x y : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) (hy : y ∈ thetaTowerField modTwoS (n + 1)) :
    combG_liftFun n σ w' (x + y) = combG_liftFun n σ w' x + combG_liftFun n σ w' y := by
  have ha := combG_coeffA_mem n hx
  have ha' := combG_coeffA_mem n hy
  have hb := (artTower_coeffW_spec n hx).1
  have hb' := (artTower_coeffW_spec n hy).1
  rw [combG_liftFun, combG_liftFun, combG_liftFun, artTower_coeffW_add n hx hy,
    show x + y - (artTower_coeffW n x + artTower_coeffW n y) * artTower_w n =
      (x - artTower_coeffW n x * artTower_w n) + (y - artTower_coeffW n y * artTower_w n) by ring,
    artTower_ext_add σ ha ha', artTower_ext_add σ hb hb']
  ring

/-- The candidate extension is multiplicative on `L_{n+1}` when `w'² + w' = σ(A_n)`:
`(a + b w)(a' + b' w) = (a a' + b b' A) + (a b' + a' b + b b') w` and the same rule holds for
`w'` and `σ(A)`. -/
theorem combG_liftFun_mul (hw : w' ^ 2 + w' = artTower_ext σ (artTower_A n))
    {x y : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) (hy : y ∈ thetaTowerField modTwoS (n + 1)) :
    combG_liftFun n σ w' (x * y) = combG_liftFun n σ w' x * combG_liftFun n σ w' y := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have ha := combG_coeffA_mem n hx
  have ha' := combG_coeffA_mem n hy
  have hb := (artTower_coeffW_spec n hx).1
  have hb' := (artTower_coeffW_spec n hy).1
  have hAm := artTower_A_mem n
  have hw0 := artTower_w_sq n
  have hcoef := artTower_coeffW_mul n hx hy
  unfold combG_liftFun
  rw [hcoef]
  obtain ⟨b, hbd⟩ : ∃ b, artTower_coeffW n x = b := ⟨_, rfl⟩
  obtain ⟨b', hbd'⟩ : ∃ b', artTower_coeffW n y = b' := ⟨_, rfl⟩
  rw [hbd] at hb ha ⊢
  rw [hbd'] at hb' ha' ⊢
  obtain ⟨a, had⟩ : ∃ a, x - b * artTower_w n = a := ⟨_, rfl⟩
  obtain ⟨a', had'⟩ : ∃ a', y - b' * artTower_w n = a' := ⟨_, rfl⟩
  have hxy : x * y - (a * b' + a' * b + b * b') * artTower_w n =
      a * a' + b * b' * artTower_A n := by
    rw [← had, ← had']
    linear_combination (b * b') * hw0 - (b * b' * artTower_w n) * h2
  rw [had] at ha ⊢
  rw [had'] at ha' ⊢
  have e1 : artTower_ext σ (a * a' + b * b' * artTower_A n) =
      artTower_ext σ a * artTower_ext σ a' +
        artTower_ext σ b * artTower_ext σ b' * artTower_ext σ (artTower_A n) := by
    rw [artTower_ext_add σ (mul_mem ha ha') (mul_mem (mul_mem hb hb') hAm),
      artTower_ext_mul σ ha ha', artTower_ext_mul σ (mul_mem hb hb') hAm,
      artTower_ext_mul σ hb hb']
  have e2 : artTower_ext σ (a * b' + a' * b + b * b') =
      artTower_ext σ a * artTower_ext σ b' + artTower_ext σ a' * artTower_ext σ b +
        artTower_ext σ b * artTower_ext σ b' := by
    rw [artTower_ext_add σ (add_mem (mul_mem ha hb') (mul_mem ha' hb)) (mul_mem hb hb'),
      artTower_ext_add σ (mul_mem ha hb') (mul_mem ha' hb), artTower_ext_mul σ ha hb',
      artTower_ext_mul σ ha' hb, artTower_ext_mul σ hb hb']
  rw [hxy, e1, e2]
  linear_combination (-(artTower_ext σ b * artTower_ext σ b')) * hw +
    (artTower_ext σ b * artTower_ext σ b' * w') * h2

/-- The extension of `σ` to `L_{n+1}` with `w_n ↦ w'`, as an algebra endomorphism. -/
noncomputable def combG_liftHom (hw'm : w' ∈ thetaTowerField modTwoS (n + 1))
    (hw : w' ^ 2 + w' = artTower_ext σ (artTower_A n)) :
    thetaTowerField modTwoS (n + 1) →ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS (n + 1) where
  toFun x := ⟨combG_liftFun n σ w' x, combG_liftFun_mem n σ w' hw'm x.2⟩
  map_one' := Subtype.ext (by
    show combG_liftFun n σ w' 1 = 1
    rw [combG_liftFun_of_mem n σ w' (one_mem _), combG_ext_one])
  map_mul' x y := Subtype.ext (combG_liftFun_mul n σ w' hw x.2 y.2)
  map_zero' := Subtype.ext (by
    show combG_liftFun n σ w' 0 = 0
    rw [combG_liftFun_of_mem n σ w' (zero_mem _), artTower_ext_zero])
  map_add' x y := Subtype.ext (combG_liftFun_add n σ w' x.2 y.2)
  commutes' r := Subtype.ext (by
    show combG_liftFun n σ w' (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r
    rw [combG_liftFun_of_mem n σ w' (IntermediateField.algebraMap_mem _ r),
      artTower_ext_algebraMap])

/-- **The extension of `σ` to `L_{n+1}`** with `w_n ↦ w'` (an automorphism: an injective
endomorphism of the finite extension `L_{n+1}/F₂(z)`). -/
noncomputable def combG_lift (hw'm : w' ∈ thetaTowerField modTwoS (n + 1))
    (hw : w' ^ 2 + w' = artTower_ext σ (artTower_A n)) :
    thetaTowerField modTwoS (n + 1) ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS (n + 1) :=
  haveI := thetaTower_finiteDimensional (n + 1)
  AlgEquiv.ofBijective (combG_liftHom n σ w' hw'm hw) (AlgHom.bijective _)

/-- The extension acts on `L_{n+1}` by `a + b w_n ↦ σ(a) + σ(b) w'`. -/
theorem combG_lift_ext (hw'm : w' ∈ thetaTowerField modTwoS (n + 1))
    (hw : w' ^ 2 + w' = artTower_ext σ (artTower_A n)) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) :
    artTower_ext (combG_lift n σ w' hw'm hw) x = combG_liftFun n σ w' x := by
  rw [artTower_ext_apply _ hx]
  rfl

end Lift

/-! ## The action on the top level -/

/-- **Propagation of the action to the top level.** An automorphism of `L_{n+1}` acting by
`u_{l,r} ↦ u_{l,cr}` on the levels `l ≤ n` and sending `u_{n+1,1}` to `u_{n+1,c}` acts by
`u_{n+1,r} ↦ u_{n+1,cr}` on level `n + 1` (induction along the odd representatives with the
adjacent identity at `r` and its twist by `c`). -/
theorem combG_act_top (n : ℕ) {c : ℤ} (hc : Odd c)
    (τ : thetaTowerField modTwoS (n + 1) ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS (n + 1))
    (hlow : ∀ l ≤ n, ∀ r : ℤ,
      artTower_ext τ (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r))
    (hone : artTower_ext τ (thetaTowerU modTwoS (n + 1) 1) = thetaTowerU modTwoS (n + 1) c)
    (r : ℤ) :
    artTower_ext τ (thetaTowerU modTwoS (n + 1) r) = thetaTowerU modTwoS (n + 1) (c * r) := by
  have hS0 := modTwo_S_spec.2.1
  have hmono : ∀ l ≤ n, thetaTowerField modTwoS l ≤ thetaTowerField modTwoS (n + 1) :=
    fun l hl ↦ thetaTower_mono modTwoS (by omega)
  have hmem : ∀ l ≤ n + 1, ∀ r : ℤ, thetaTowerU modTwoS l r ∈ thetaTowerField modTwoS (n + 1) :=
    fun l hl r ↦ thetaTower_mono modTwoS hl (combG_U_mem l r)
  have hc1 : Even (c - 1) := hc.sub_odd odd_one
  -- the image of `u_{2^{n+2}-1} = u_{n,1} - u_{n+1,1}`
  have hlast : artTower_ext τ (thetaTowerU modTwoS (n + 1) (2 ^ (n + 2) - 1)) =
      thetaTowerU modTwoS (n + 1) (2 ^ (n + 2) - c) := by
    have e1 := artTower_U_sibling modTwoS hS0 n 1
    have e2 := artTower_U_sibling modTwoS hS0 n c
    rw [eq_sub_of_add_eq' e1, combG_ext_sub τ (hmem n (by omega) 1) (hmem (n + 1) le_rfl 1),
      hlow n le_rfl 1, hone, mul_one, ← eq_sub_of_add_eq' e2]
  have hlast' : artTower_ext τ (thetaTowerU modTwoS (n + 1) (2 ^ (n + 2) - 1)) =
      thetaTowerU modTwoS (n + 1) (c * (2 ^ (n + 2) - 1)) := by
    rw [hlast]
    refine artTower_U_congr modTwoS (n + 1) (Or.inl ?_)
    obtain ⟨k, hk⟩ := hc1
    exact ⟨-k, by rw [show c = k + k + 1 by linear_combination hk]; ring⟩
  -- induction along the representatives
  have key : ∀ i : ℕ, 2 * i + 1 < 2 ^ (n + 2) →
      artTower_ext τ (thetaTowerU modTwoS (n + 1) ((2 * i + 1 : ℕ) : ℤ)) =
        thetaTowerU modTwoS (n + 1) (c * ((2 * i + 1 : ℕ) : ℤ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [show ((2 * 0 + 1 : ℕ) : ℤ) = 1 by norm_num, hone, mul_one]
    | succ i ihi =>
      intro hi
      have hprev := ihi (by omega)
      obtain ⟨v, b, hb, hib⟩ := Nat.exists_eq_two_pow_mul_odd (n := i + 1) (by omega)
      have hv : v ≤ n := by
        have h2' : 2 ^ v ≤ i + 1 := hib ▸ Nat.le_mul_of_pos_right _ hb.pos
        have h3 : i + 1 < 2 ^ (n + 1) := by
          have : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
          omega
        by_contra hcon
        have : 2 ^ (n + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hbz : Odd (b : ℤ) := (Int.odd_natCast b).mpr hb
      have hr1 : ((2 * i + 1 : ℕ) : ℤ) + 1 = 2 ^ (v + 1) * (b : ℤ) := by
        have : ((i + 1 : ℕ) : ℤ) = 2 ^ v * b := by rw [hib]; push_cast; ring
        push_cast at this ⊢
        linear_combination 2 * this
      have hadj1 := artTower_U_adj modTwoS hS0 (n - v) v hbz hr1
      have hadj2 := combG_U_adj modTwoS hS0 (n - v) v hc hbz hr1
      rw [show n - v + v = n from Nat.sub_add_cancel hv, thetaTowerField_delta] at hadj1 hadj2
      have hβ := IntermediateField.algebraMap_mem (thetaTowerField modTwoS (n + 1)) modTwoBeta
      have hro : Odd ((2 * i + 1 : ℕ) : ℤ) := by push_cast; exact ⟨i, rfl⟩
      have hlv : n - v ≤ n := Nat.sub_le n v
      -- images of the lower-level factors
      have hP : artTower_ext τ (thetaTowerU modTwoS (n - v) b ^ (8 * 4 ^ v)) =
          thetaTowerU modTwoS (n - v) (c * b) ^ (8 * 4 ^ v) := by
        rw [artTower_ext_pow τ (hmem (n - v) (by omega) _), hlow (n - v) hlv]
      have hQ : artTower_ext τ (thetaTowerU modTwoS (n - v) ((b : ℤ) + 2 ^ (n - v + 1)) ^
          (8 * 4 ^ v)) = thetaTowerU modTwoS (n - v) (c * b + 2 ^ (n - v + 1)) ^ (8 * 4 ^ v) := by
        rw [artTower_ext_pow τ (hmem (n - v) (by omega) _), hlow (n - v) hlv]
        congr 1
        refine artTower_U_congr modTwoS (n - v) (Or.inl ?_)
        obtain ⟨k, hk⟩ := hc1
        exact ⟨k, by rw [show c = k + k + 1 by linear_combination hk]; ring⟩
      -- apply `τ` to the untwisted identity
      have hS := congrArg (artTower_ext τ) hadj1
      have hmP := pow_mem (hmem (n - v) (by omega) (b : ℤ)) (8 * 4 ^ v)
      have hmQ := pow_mem (hmem (n - v) (by omega) ((b : ℤ) + 2 ^ (n - v + 1))) (8 * 4 ^ v)
      have hm1 := hmem (n + 1) le_rfl 1
      have hml := hmem (n + 1) le_rfl (2 ^ (n + 2) - 1)
      rw [artTower_ext_mul τ (hmem (n + 1) le_rfl _) (hmem (n + 1) le_rfl _),
        artTower_ext_mul τ (pow_mem hβ _) (add_mem (mul_mem hmP (pow_mem hm1 2))
          (mul_mem hmQ (pow_mem hml 2))),
        artTower_ext_add τ (mul_mem hmP (pow_mem hm1 2)) (mul_mem hmQ (pow_mem hml 2)),
        artTower_ext_mul τ hmP (pow_mem hm1 2), artTower_ext_mul τ hmQ (pow_mem hml 2),
        artTower_ext_pow τ hm1, artTower_ext_pow τ hml, hone, hlast, hP, hQ,
        artTower_ext_pow τ hβ, artTower_ext_algebraMap, hprev] at hS
      have hne := artTower_U_ne_zero modTwoS hS0 thetaTowerField_S_ne_zero (n + 1) (hc.mul hro)
      rw [show ((2 * (i + 1) + 1 : ℕ) : ℤ) = ((2 * i + 1 : ℕ) : ℤ) + 2 by push_cast; ring]
      refine mul_left_cancel₀ hne ?_
      rw [hS, hadj2]
  -- reduction to the representatives
  rcases Int.even_or_odd r with he | ho
  · rw [combG_U_even modTwoS hS0 _ he, combG_U_even modTwoS hS0 _ (he.mul_left c),
      artTower_ext_zero]
  obtain ⟨ρ, hρ, hρlt, hdvd⟩ := thetaTowerSibling_rep ((2 : ℤ) ^ (n + 2)) r (by positivity)
    ⟨2 ^ (n + 1), by ring⟩ ho
  have hdvd' : (2 : ℤ) ^ (n + 1 + 2) ∣ r - ρ ∨ (2 : ℤ) ^ (n + 1 + 2) ∣ r + ρ := by
    rw [show (2 : ℤ) ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) by ring]
    exact hdvd
  obtain ⟨i, rfl⟩ := hρ
  rw [artTower_U_congr modTwoS (n + 1) hdvd', key i (by exact_mod_cast hρlt)]
  refine artTower_U_congr modTwoS (n + 1) ?_
  rcases hdvd' with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inl ⟨-(c * k), by push_cast at hk ⊢; linear_combination (-c) * hk⟩
  · exact Or.inr ⟨c * k, by push_cast at hk ⊢; linear_combination c * hk⟩

/-! ## The automorphisms `τ_c` -/

/-- **The Galois action on the theta coordinates (Proposition `prop:theta`).** For every odd
`c` there is an `F₂(z)`-automorphism of the level-`n` theta field acting on the theta ratios of
all levels `l ≤ n` by `u_{l,r} ↦ u_{l,cr}`. -/
theorem combG_exists_aut {c : ℤ} (hc : Odd c) (n : ℕ) :
    ∃ τ : thetaTowerField modTwoS n ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n,
      ∀ l ≤ n, ∀ r : ℤ,
        artTower_ext τ (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r) := by
  have hS0 := modTwo_S_spec.2.1
  induction n with
  | zero =>
    refine ⟨AlgEquiv.refl, fun l hl r ↦ ?_⟩
    rw [combG_ext_refl]
    obtain rfl : l = 0 := by omega
    refine artTower_U_congr modTwoS 0 ?_
    obtain ⟨k, rfl⟩ := hc
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨-(j * r), by ring⟩
    · exact Or.inr ⟨(j + 1) * r, by ring⟩
  | succ n ih =>
    have hchar := modTwo_laurent_charP
    have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
    obtain ⟨τ, hτ⟩ := ih
    have hun : thetaTowerU modTwoS n c ≠ 0 :=
      artTower_U_ne_zero modTwoS hS0 thetaTowerField_S_ne_zero n hc
    have hw'm : thetaTowerU modTwoS (n + 1) c / thetaTowerU modTwoS n c ∈
        thetaTowerField modTwoS (n + 1) :=
      div_mem (combG_U_mem (n + 1) c) (thetaTower_mono modTwoS (Nat.le_succ n) (combG_U_mem n c))
    have hw : (thetaTowerU modTwoS (n + 1) c / thetaTowerU modTwoS n c) ^ 2 +
        thetaTowerU modTwoS (n + 1) c / thetaTowerU modTwoS n c =
          artTower_ext τ (artTower_A n) := by
      have hA : artTower_A n = algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))
          modTwoBeta ^ (4 ^ n) *
            (thetaTowerU modTwoS n (2 ^ (n + 1) - 1) / thetaTowerU modTwoS n 1) ^ 2 := by
        rw [artTower_A, thetaTowerField_gen_sibling, thetaTowerField_gen_succ]
      have hβ := IntermediateField.algebraMap_mem (thetaTowerField modTwoS n) modTwoBeta
      rw [hA, artTower_ext_mul τ (pow_mem hβ _) (pow_mem (div_mem (combG_U_mem n _)
          (combG_U_mem n _)) 2), artTower_ext_pow τ hβ, artTower_ext_algebraMap,
        artTower_ext_pow τ (div_mem (combG_U_mem n _) (combG_U_mem n _)),
        artTower_ext_div τ (combG_U_mem n _) (combG_U_mem n _), hτ n le_rfl, hτ n le_rfl,
        mul_one]
      have hcong : thetaTowerU modTwoS n (c * (2 ^ (n + 1) - 1)) =
          thetaTowerU modTwoS n (2 ^ (n + 1) - c) := by
        refine artTower_U_congr modTwoS n (Or.inl ?_)
        obtain ⟨k, hk⟩ := hc.sub_odd odd_one
        exact ⟨k, by rw [show c = k + k + 1 by linear_combination hk]; ring⟩
      have hquad := thetaTowerField_U_quadratic modTwoS hS0 n c hc
      rw [thetaTowerField_delta] at hquad
      rw [hcong]
      field_simp
      linear_combination hquad - (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))
        modTwoBeta ^ (4 ^ n) * thetaTowerU modTwoS n (2 ^ (n + 1) - c) ^ 2) * h2
    refine ⟨combG_lift n τ _ hw'm hw, ?_⟩
    have hlow : ∀ l ≤ n, ∀ r : ℤ, artTower_ext (combG_lift n τ _ hw'm hw)
        (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r) := by
      intro l hl r
      have hm : thetaTowerU modTwoS l r ∈ thetaTowerField modTwoS n :=
        thetaTower_mono modTwoS hl (combG_U_mem l r)
      rw [combG_lift_ext _ _ _ _ _ (thetaTower_mono modTwoS (Nat.le_succ n) hm),
        combG_liftFun_of_mem n τ _ hm, hτ l hl r]
    have hone : artTower_ext (combG_lift n τ _ hw'm hw) (thetaTowerU modTwoS (n + 1) 1) =
        thetaTowerU modTwoS (n + 1) c := by
      rw [artTower_U_eq_w n, artTower_ext_mul _ (thetaTower_mono modTwoS (Nat.le_succ n)
          (combG_U_mem n 1)) (artTower_w_mem n), hlow n le_rfl 1, mul_one,
        combG_lift_ext _ _ _ _ _ (artTower_w_mem n), combG_liftFun_w]
      field_simp
    intro l hl r
    rcases Nat.lt_or_ge l (n + 1) with h | h
    · exact hlow l (by omega) r
    · obtain rfl : l = n + 1 := by omega
      exact combG_act_top n hc _ hlow hone r

end Ising3D
