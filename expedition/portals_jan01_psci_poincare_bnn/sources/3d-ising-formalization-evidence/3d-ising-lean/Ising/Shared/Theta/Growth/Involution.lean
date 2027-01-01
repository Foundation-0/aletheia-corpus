import Ising.Shared.Theta.Growth.Degree

/-!
# Stage C1': the last involution of the theta tower

The automorphism of `L_{n+1}/L_n` (Proposition 4.1 and Appendix B of the article on the cubic
Ising model, after base change to the coordinate `z`): it fixes `L_n` and sends
`u_{n+1,r}` to `u_{n+1,(1 + 2^{n+2}) r}` for every integer `r` (`artIndep_tower_involution`).

* `artTower_ext σ`: an automorphism `σ` of an intermediate field `L` of `F₂((z))/F₂(z)`, extended
  by the identity outside `L`; it is a ring homomorphism on `L` (`artTower_ext_add`,
  `artTower_ext_mul`, …). Used here and in `ArtTowerJets.lean`.
* `artTower_coeffW n x`: the coefficient `b` of `w_n` in the representation `x = a + b w_n`,
  `a, b ∈ L_n`, of `x ∈ L_{n+1}` (`ArtTowerDegree.lean`).
* `artTower_sigma n`: `x ↦ x + artTower_coeffW n x`, i.e. `a + b w ↦ a + b (w + 1)`, an
  involutive `F₂(z)`-automorphism of `L_{n+1}` fixing `L_n` with
  `σ(u_{n+1,1}) = u_{n+1,1} + u_{n,1}`.
* `artTower_sigma_U`: `σ(u_{n+1,r}) = u_{n+1,r+2^{n+2}}` for odd `r`, by induction along
  `r = 1, 3, …` with the adjacent identity `artTower_U_adj` at `r` and at `r + 2^{n+2}` (whose
  lower-level coefficients are exchanged).
-/

open PowerSeries

namespace Ising3D

/-! ## Automorphisms of intermediate fields as partial ring homomorphisms of `F₂((z))` -/

section Ext

variable {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}

open Classical in
/-- An automorphism `σ` of an intermediate field `L`, extended by the identity outside `L`. -/
noncomputable def artTower_ext (σ : L ≃ₐ[RatFunc (ZMod 2)] L) (x : LaurentSeries (ZMod 2)) :
    LaurentSeries (ZMod 2) :=
  if h : x ∈ L then (σ ⟨x, h⟩ : LaurentSeries (ZMod 2)) else x

/-- On elements of `L`, `artTower_ext σ` is `σ`. -/
theorem artTower_ext_apply (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) : artTower_ext σ x = (σ ⟨x, hx⟩ : LaurentSeries (ZMod 2)) := by
  simp only [artTower_ext, hx, ↓reduceDIte]

/-- `artTower_ext σ` maps `L` to `L`. -/
theorem artTower_ext_mem (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) : artTower_ext σ x ∈ L := by
  rw [artTower_ext_apply σ hx]
  exact (σ ⟨x, hx⟩).2

/-- `artTower_ext σ` is additive on `L`. -/
theorem artTower_ext_add (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {x y : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) (hy : y ∈ L) :
    artTower_ext σ (x + y) = artTower_ext σ x + artTower_ext σ y := by
  rw [artTower_ext_apply σ hx, artTower_ext_apply σ hy, artTower_ext_apply σ (add_mem hx hy)]
  rw [show (⟨x + y, add_mem hx hy⟩ : L) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
  rfl

/-- `artTower_ext σ` is multiplicative on `L`. -/
theorem artTower_ext_mul (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {x y : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) (hy : y ∈ L) :
    artTower_ext σ (x * y) = artTower_ext σ x * artTower_ext σ y := by
  rw [artTower_ext_apply σ hx, artTower_ext_apply σ hy, artTower_ext_apply σ (mul_mem hx hy)]
  rw [show (⟨x * y, mul_mem hx hy⟩ : L) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
  rfl

/-- `artTower_ext σ` commutes with powers on `L`. -/
theorem artTower_ext_pow (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) (k : ℕ) : artTower_ext σ (x ^ k) = artTower_ext σ x ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, artTower_ext_apply σ (one_mem L)]
    rw [show (⟨1, one_mem L⟩ : L) = 1 from rfl, map_one]
    rfl
  | succ k ih => rw [pow_succ, artTower_ext_mul σ (pow_mem hx k) hx, ih, pow_succ]

/-- `artTower_ext σ` fixes `F₂(z)`. -/
theorem artTower_ext_algebraMap (σ : L ≃ₐ[RatFunc (ZMod 2)] L) (c : RatFunc (ZMod 2)) :
    artTower_ext σ (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) c) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) c := by
  rw [artTower_ext_apply σ (IntermediateField.algebraMap_mem L c)]
  rw [show (⟨algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) c,
    IntermediateField.algebraMap_mem L c⟩ : L) = algebraMap (RatFunc (ZMod 2)) L c from rfl,
    AlgEquiv.commutes]
  rfl

/-- `artTower_ext σ` is `F₂(z)`-linear on `L`. -/
theorem artTower_ext_smul (σ : L ≃ₐ[RatFunc (ZMod 2)] L) (c : RatFunc (ZMod 2))
    {x : LaurentSeries (ZMod 2)} (hx : x ∈ L) :
    artTower_ext σ (c • x) = c • artTower_ext σ x := by
  rw [Algebra.smul_def, Algebra.smul_def,
    artTower_ext_mul σ (IntermediateField.algebraMap_mem L c) hx, artTower_ext_algebraMap]

/-- `artTower_ext σ` vanishes at `0`. -/
theorem artTower_ext_zero (σ : L ≃ₐ[RatFunc (ZMod 2)] L) : artTower_ext σ 0 = 0 := by
  have h := artTower_ext_algebraMap σ 0
  rwa [map_zero] at h

/-- `artTower_ext σ` commutes with finite sums of elements of `L`. -/
theorem artTower_ext_sum (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {ι : Type*} (s : Finset ι)
    (f : ι → LaurentSeries (ZMod 2)) (hf : ∀ i ∈ s, f i ∈ L) :
    artTower_ext σ (∑ i ∈ s, f i) = ∑ i ∈ s, artTower_ext σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, artTower_ext_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      artTower_ext_add σ (hf i (Finset.mem_insert_self i s))
        (sum_mem fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- `artTower_ext σ` commutes with quotients of elements of `L`. -/
theorem artTower_ext_div (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {x y : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) (hy : y ∈ L) :
    artTower_ext σ (x / y) = artTower_ext σ x / artTower_ext σ y := by
  rw [artTower_ext_apply σ hx, artTower_ext_apply σ hy, artTower_ext_apply σ (div_mem hx hy)]
  rw [show (⟨x / y, div_mem hx hy⟩ : L) = ⟨x, hx⟩ / ⟨y, hy⟩ from rfl, map_div₀]
  rfl

end Ext

/-! ## The coefficient of `w_n` -/

open Classical in
/-- The coefficient `b` in the representation `x = a + b w_n` (`a, b ∈ L_n`) of `x ∈ L_{n+1}`
(`0` outside `L_{n+1}`). -/
noncomputable def artTower_coeffW (n : ℕ) (x : LaurentSeries (ZMod 2)) : LaurentSeries (ZMod 2) :=
  if h : ∃ b ∈ thetaTowerField modTwoS n, ∃ a ∈ thetaTowerField modTwoS n,
    x = a + b * artTower_w n then h.choose else 0

/-- The defining property of `artTower_coeffW`. -/
theorem artTower_coeffW_spec (n : ℕ) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) :
    artTower_coeffW n x ∈ thetaTowerField modTwoS n ∧
      ∃ a ∈ thetaTowerField modTwoS n, x = a + artTower_coeffW n x * artTower_w n := by
  have h : ∃ b ∈ thetaTowerField modTwoS n, ∃ a ∈ thetaTowerField modTwoS n,
      x = a + b * artTower_w n := by
    obtain ⟨a, ha, b, hb, e⟩ := artTower_repr n x hx
    exact ⟨b, hb, a, ha, e⟩
  simp only [artTower_coeffW, h, ↓reduceDIte]
  exact h.choose_spec

/-- The coefficient of `w_n` is determined by any representation `x = a + b w_n`. -/
theorem artTower_coeffW_eq (n : ℕ) {x a b : LaurentSeries (ZMod 2)}
    (ha : a ∈ thetaTowerField modTwoS n) (hb : b ∈ thetaTowerField modTwoS n)
    (hx : x = a + b * artTower_w n) : artTower_coeffW n x = b := by
  have hmono := thetaTower_mono modTwoS (Nat.le_succ n)
  have hxL : x ∈ thetaTowerField modTwoS (n + 1) :=
    hx ▸ add_mem (hmono ha) (mul_mem (hmono hb) (artTower_w_mem n))
  obtain ⟨hb', a', ha', hx'⟩ := artTower_coeffW_spec n hxL
  have h0 := (artTower_repr_unique n (sub_mem ha' ha) (sub_mem hb' hb)
    (by linear_combination hx'.symm.trans hx)).2
  exact sub_eq_zero.mp h0

/-- Elements of `L_n` have coefficient `0`. -/
theorem artTower_coeffW_of_mem (n : ℕ) {c : LaurentSeries (ZMod 2)}
    (hc : c ∈ thetaTowerField modTwoS n) : artTower_coeffW n c = 0 :=
  artTower_coeffW_eq n hc (zero_mem _) (by ring)

/-- The coefficient of `w_n` is additive. -/
theorem artTower_coeffW_add (n : ℕ) {x y : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) (hy : y ∈ thetaTowerField modTwoS (n + 1)) :
    artTower_coeffW n (x + y) = artTower_coeffW n x + artTower_coeffW n y := by
  obtain ⟨hb, a, ha, ex⟩ := artTower_coeffW_spec n hx
  obtain ⟨hb', a', ha', ey⟩ := artTower_coeffW_spec n hy
  refine artTower_coeffW_eq n (add_mem ha ha') (add_mem hb hb') ?_
  calc x + y = (a + artTower_coeffW n x * artTower_w n) +
        (a' + artTower_coeffW n y * artTower_w n) := congrArg₂ (· + ·) ex ey
    _ = _ := by ring

/-- The coefficient of `w_n` in a product (characteristic two, `w² = w + A`):
`(a + b w)(a' + b' w) = (a a' + b b' A) + (a b' + a' b + b b') w`. -/
theorem artTower_coeffW_mul (n : ℕ) {x y : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) (hy : y ∈ thetaTowerField modTwoS (n + 1)) :
    artTower_coeffW n (x * y) =
      (x - artTower_coeffW n x * artTower_w n) * artTower_coeffW n y +
        (y - artTower_coeffW n y * artTower_w n) * artTower_coeffW n x +
          artTower_coeffW n x * artTower_coeffW n y := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  obtain ⟨hb, a, ha, ex⟩ := artTower_coeffW_spec n hx
  obtain ⟨hb', a', ha', ey⟩ := artTower_coeffW_spec n hy
  have hw := artTower_w_sq n
  have hA := artTower_A_mem n
  obtain ⟨b, hbdef⟩ : ∃ b, artTower_coeffW n x = b := ⟨_, rfl⟩
  obtain ⟨b', hbdef'⟩ : ∃ b', artTower_coeffW n y = b' := ⟨_, rfl⟩
  rw [hbdef] at hb ex ⊢
  rw [hbdef'] at hb' ey ⊢
  have e1 : x - b * artTower_w n = a := by rw [ex]; ring
  have e2 : y - b' * artTower_w n = a' := by rw [ey]; ring
  rw [e1, e2]
  refine artTower_coeffW_eq n (add_mem (mul_mem ha ha') (mul_mem (mul_mem hb hb') hA))
    (add_mem (add_mem (mul_mem ha hb') (mul_mem ha' hb)) (mul_mem hb hb')) ?_
  rw [ex, ey]
  linear_combination (b * b') * hw + (-(b * b' * artTower_w n)) * h2

/-- The coefficient of `w_n` is `F₂(z)`-linear. -/
theorem artTower_coeffW_smul (n : ℕ) (r : RatFunc (ZMod 2)) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) :
    artTower_coeffW n (r • x) = r • artTower_coeffW n x := by
  obtain ⟨hb, a, ha, ex⟩ := artTower_coeffW_spec n hx
  refine artTower_coeffW_eq n (IntermediateField.smul_mem _ ha (x := r))
    (IntermediateField.smul_mem _ hb (x := r)) ?_
  conv_lhs => rw [ex]
  rw [smul_add, smul_mul_assoc]

/-! ## The last involution -/

/-- The underlying map `x ↦ x + b(x)` (`a + b w ↦ a + b (w + 1)`) of the last involution. -/
noncomputable def artTower_sigmaFun (n : ℕ) (x : thetaTowerField modTwoS (n + 1)) :
    thetaTowerField modTwoS (n + 1) :=
  ⟨x + artTower_coeffW n x, add_mem x.2
    (thetaTower_mono modTwoS (Nat.le_succ n) (artTower_coeffW_spec n x.2).1)⟩

/-- The map `x ↦ x + b(x)` is an involution. -/
theorem artTower_sigmaFun_invol (n : ℕ) (x : thetaTowerField modTwoS (n + 1)) :
    artTower_sigmaFun n (artTower_sigmaFun n x) = x := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have hb := (artTower_coeffW_spec n x.2).1
  have hbL := thetaTower_mono modTwoS (Nat.le_succ n) hb
  apply Subtype.ext
  show (x : LaurentSeries (ZMod 2)) + artTower_coeffW n x +
    artTower_coeffW n ((x : LaurentSeries (ZMod 2)) + artTower_coeffW n x) = x
  rw [artTower_coeffW_add n x.2 hbL, artTower_coeffW_of_mem n hb]
  linear_combination artTower_coeffW n x * h2

/-- **The last involution** of `L_{n+1}/L_n`: the `F₂(z)`-automorphism `a + b w ↦ a + b (w + 1)`
(`a, b ∈ L_n`). -/
noncomputable def artTower_sigma (n : ℕ) :
    thetaTowerField modTwoS (n + 1) ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS (n + 1) where
  toFun := artTower_sigmaFun n
  invFun := artTower_sigmaFun n
  left_inv := artTower_sigmaFun_invol n
  right_inv := artTower_sigmaFun_invol n
  map_mul' x y := by
    have hchar := modTwo_laurent_charP
    have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
    apply Subtype.ext
    show (x : LaurentSeries (ZMod 2)) * y + artTower_coeffW n (x * y) =
      (x + artTower_coeffW n x) * (y + artTower_coeffW n y)
    rw [artTower_coeffW_mul n x.2 y.2]
    linear_combination (-(artTower_coeffW n x * artTower_coeffW n y * artTower_w n)) * h2
  map_add' x y := by
    apply Subtype.ext
    show (x : LaurentSeries (ZMod 2)) + y + artTower_coeffW n (x + y) =
      (x + artTower_coeffW n x) + (y + artTower_coeffW n y)
    rw [artTower_coeffW_add n x.2 y.2]
    ring
  map_smul' r x := by
    apply Subtype.ext
    show r • (x : LaurentSeries (ZMod 2)) + artTower_coeffW n (r • (x : LaurentSeries (ZMod 2))) =
      r • ((x : LaurentSeries (ZMod 2)) + artTower_coeffW n x)
    rw [artTower_coeffW_smul n r x.2, smul_add]

/-- The last involution on elements: `σ(x) = x + b(x)`. -/
theorem artTower_sigma_apply (n : ℕ) (x : thetaTowerField modTwoS (n + 1)) :
    (artTower_sigma n x : LaurentSeries (ZMod 2)) = x + artTower_coeffW n x := rfl

/-- The last involution fixes `L_n`. -/
theorem artTower_sigma_fix (n : ℕ) (x : thetaTowerField modTwoS (n + 1))
    (hx : (x : LaurentSeries (ZMod 2)) ∈ thetaTowerField modTwoS n) : artTower_sigma n x = x := by
  apply Subtype.ext
  rw [artTower_sigma_apply, artTower_coeffW_of_mem n hx, add_zero]

/-- The extended last involution fixes `L_n`. -/
theorem artTower_sigma_ext_fix (n : ℕ) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS n) : artTower_ext (artTower_sigma n) x = x := by
  have hx' := thetaTower_mono modTwoS (Nat.le_succ n) hx
  rw [artTower_ext_apply _ hx', artTower_sigma_fix n _ hx]

/-- `σ(u_{n+1,1}) = u_{n+1,1} + u_{n,1}` (`u_{n+1,1} = u_{n,1} w_n`). -/
theorem artTower_sigma_U_one (n : ℕ) :
    artTower_ext (artTower_sigma n) (thetaTowerU modTwoS (n + 1) 1) =
      thetaTowerU modTwoS (n + 1) 1 + thetaTowerU modTwoS n 1 := by
  have hu : thetaTowerU modTwoS n 1 ∈ thetaTowerField modTwoS n :=
    IntermediateField.subset_adjoin _ _ ⟨n, le_rfl, 1,
      (thetaTowerField_mem_odd n 1).mpr ⟨Nat.one_lt_two_pow (by omega), odd_one⟩, by simp⟩
  have hu' : thetaTowerU modTwoS (n + 1) 1 ∈ thetaTowerField modTwoS (n + 1) :=
    IntermediateField.subset_adjoin _ _ ⟨n + 1, le_rfl, 1,
      (thetaTowerField_mem_odd (n + 1) 1).mpr ⟨Nat.one_lt_two_pow (by omega), odd_one⟩, by simp⟩
  rw [artTower_ext_apply _ hu', artTower_sigma_apply]
  congr 1
  exact artTower_coeffW_eq n (zero_mem _) hu (by rw [zero_add]; exact artTower_U_eq_w n)

/-! ## Action on all theta ratios -/

/-- Theta ratios of odd index lie in the theta field of their level. -/
theorem artTower_U_mem (l : ℕ) {r : ℤ} (hr : Odd r) :
    thetaTowerU modTwoS l r ∈ thetaTowerField modTwoS l := by
  obtain ⟨ρ, hρ, e⟩ := artTower_U_rep modTwoS l hr
  rw [e]
  exact IntermediateField.subset_adjoin _ _ ⟨l, le_rfl, ρ, hρ, rfl⟩

/-- The sibling sum for theta ratios: `u_{n+1,r} + u_{n+1,2^{n+2}-r} = u_{n,r}`. -/
theorem artTower_U_sibling (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) (r : ℤ) :
    thetaTowerU g (n + 1) r + thetaTowerU g (n + 1) (2 ^ (n + 2) - r) = thetaTowerU g n r := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  simp only [thetaTowerU, ← hφ]
  rw [← add_div, ← map_add, thetaTower_sibling_add]

/-- The twisted index: `u_{n+1,r+2^{n+2}} = u_{n+1,r} + u_{n,r}`. -/
theorem artTower_U_twist (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) (r : ℤ) :
    thetaTowerU g (n + 1) (r + 2 ^ (n + 2)) = thetaTowerU g (n + 1) r + thetaTowerU g n r := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  rw [← artTower_U_sibling g hg n r, artTower_U_congr g (n + 1) (r := r + 2 ^ (n + 2))
    (r' := 2 ^ (n + 2) - r) (Or.inr ⟨1, by ring⟩)]
  linear_combination (-thetaTowerU g (n + 1) r) * h2

/-- Theta series of even index vanish (only odd `m` occur). -/
theorem artTower_theta_even (l : ℕ) {r : ℤ} (hr : Even r) : thetaTowerLevelTheta l r = 0 := by
  ext e
  rw [thetaTowerLevelTheta, thetaTowerLattice_theta_coeff, map_zero]
  split_ifs with h
  · exfalso
    obtain ⟨m, hm, hdiv⟩ := h
    have hmo : Odd m := thetaTowerLattice_odd_of_sq hm
    obtain ⟨k, rfl⟩ := hmo
    obtain ⟨s, rfl⟩ := hr
    rcases hdiv with ⟨c, hc⟩ | ⟨c, hc⟩
    · have : (2 * k + 1 : ℤ) - (s + s) = 2 * (2 ^ (l + 1) * c) := by
        push_cast at hc
        linear_combination hc
      omega
    · have : (2 * k + 1 : ℤ) + (s + s) = 2 * (2 ^ (l + 1) * c) := by
        push_cast at hc
        linear_combination hc
      omega
  · rfl

/-- **The last involution on the theta ratios**: `σ(u_{n+1,r}) = u_{n+1,r+2^{n+2}}`
(`= u_{n+1,r} + u_{n,r}`) for every odd `r`. -/
theorem artTower_sigma_U (n : ℕ) {r : ℤ} (hr : Odd r) :
    artTower_ext (artTower_sigma n) (thetaTowerU modTwoS (n + 1) r) =
      thetaTowerU modTwoS (n + 1) (r + 2 ^ (n + 2)) := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have hS0 := modTwo_S_spec.2.1
  have hmono : ∀ l ≤ n, thetaTowerField modTwoS l ≤ thetaTowerField modTwoS (n + 1) :=
    fun l hl ↦ thetaTower_mono modTwoS (by omega)
  have hmem : ∀ {r : ℤ}, Odd r → thetaTowerU modTwoS (n + 1) r ∈ thetaTowerField modTwoS (n + 1) :=
    fun hr ↦ artTower_U_mem (n + 1) hr
  have hfix : ∀ {x : LaurentSeries (ZMod 2)}, x ∈ thetaTowerField modTwoS n →
      artTower_ext (artTower_sigma n) x = x :=
    fun hx ↦ artTower_sigma_ext_fix n hx
  have hlast_odd : Odd ((2 : ℤ) ^ (n + 2) - 1) := ⟨2 ^ (n + 1) - 1, by ring⟩
  -- the base case and the image of `u_{2^{n+2}-1}`
  have hone : artTower_ext (artTower_sigma n) (thetaTowerU modTwoS (n + 1) 1) =
      thetaTowerU modTwoS (n + 1) (2 ^ (n + 2) - 1) := by
    rw [artTower_sigma_U_one, ← artTower_U_twist _ hS0, artTower_U_congr _ _
      (r := 1 + 2 ^ (n + 2)) (r' := 2 ^ (n + 2) - 1) (Or.inr ⟨1, by ring⟩)]
  have hlast : artTower_ext (artTower_sigma n) (thetaTowerU modTwoS (n + 1) (2 ^ (n + 2) - 1)) =
      thetaTowerU modTwoS (n + 1) 1 := by
    have e : thetaTowerU modTwoS (n + 1) (2 ^ (n + 2) - 1) =
        thetaTowerU modTwoS (n + 1) 1 + thetaTowerU modTwoS n 1 := by
      rw [← artTower_U_twist _ hS0, artTower_U_congr _ _ (r := 2 ^ (n + 2) - 1)
        (r' := 1 + 2 ^ (n + 2)) (Or.inr ⟨1, by ring⟩)]
    have hu1 := artTower_U_mem n (r := 1) odd_one
    rw [e, artTower_ext_add _ (hmem odd_one) (hmono n le_rfl hu1), hfix hu1, artTower_sigma_U_one]
    linear_combination thetaTowerU modTwoS n 1 * h2
  -- induction along the representatives
  have key : ∀ i : ℕ, 2 * i + 1 < 2 ^ (n + 2) →
      artTower_ext (artTower_sigma n) (thetaTowerU modTwoS (n + 1) ((2 * i + 1 : ℕ) : ℤ)) =
        thetaTowerU modTwoS (n + 1) ((2 * i + 1 : ℕ) + 2 ^ (n + 2)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [show ((2 * 0 + 1 : ℕ) : ℤ) = 1 by norm_num, hone, artTower_U_congr _ _
        (r := 2 ^ (n + 2) - 1) (r' := 1 + 2 ^ (n + 2)) (Or.inr ⟨1, by ring⟩)]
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
      have hb2 : Odd ((b : ℤ) + 2 ^ (n - v + 1)) :=
        hbz.add_even (Even.pow_of_ne_zero even_two (by omega))
      have hpow : (2 : ℤ) ^ (n + 2) = 2 ^ (v + 1) * 2 ^ (n - v + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hr1 : ((2 * i + 1 : ℕ) : ℤ) + 1 = 2 ^ (v + 1) * (b : ℤ) := by
        have : ((i + 1 : ℕ) : ℤ) = 2 ^ v * b := by rw [hib]; push_cast; ring
        push_cast at this ⊢
        linear_combination 2 * this
      have hr2 : ((2 * i + 1 : ℕ) : ℤ) + 2 ^ (n + 2) + 1 =
          2 ^ (v + 1) * ((b : ℤ) + 2 ^ (n - v + 1)) := by
        rw [hpow]
        linear_combination hr1
      have hadj1 := artTower_U_adj modTwoS hS0 (n - v) v hbz hr1
      have hadj2 := artTower_U_adj modTwoS hS0 (n - v) v hb2 hr2
      rw [show n - v + v = n from Nat.sub_add_cancel hv, thetaTowerField_delta] at hadj1 hadj2
      rw [artTower_U_congr modTwoS (n - v) (r := (b : ℤ) + 2 ^ (n - v + 1) + 2 ^ (n - v + 1))
        (r' := b) (Or.inl ⟨1, by ring⟩)] at hadj2
      -- notation
      obtain ⟨P, hP⟩ : ∃ P, P = thetaTowerU modTwoS (n - v) b ^ (8 * 4 ^ v) := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = thetaTowerU modTwoS (n - v) ((b : ℤ) + 2 ^ (n - v + 1)) ^
        (8 * 4 ^ v) := ⟨_, rfl⟩
      rw [← hP, ← hQ] at hadj1
      rw [← hP, ← hQ] at hadj2
      have hPL : P ∈ thetaTowerField modTwoS n :=
        hP ▸ pow_mem (thetaTower_mono modTwoS (by omega) (artTower_U_mem _ hbz)) _
      have hQL : Q ∈ thetaTowerField modTwoS n :=
        hQ ▸ pow_mem (thetaTower_mono modTwoS (by omega) (artTower_U_mem _ hb2)) _
      have hβ := IntermediateField.algebraMap_mem (thetaTowerField modTwoS n) modTwoBeta
      have hro : Odd ((2 * i + 1 : ℕ) : ℤ) := by push_cast; exact ⟨i, rfl⟩
      have hro2 : Odd (((2 * i + 1 : ℕ) : ℤ) + 2) := hro.add_even even_two
      have hu1 := hmem odd_one
      have hul := hmem hlast_odd
      -- apply `S` to the first identity
      have hS := congrArg (artTower_ext (artTower_sigma n)) hadj1
      rw [artTower_ext_mul _ (hmem hro) (hmem hro2), artTower_ext_mul _ (hmono n le_rfl
          (pow_mem hβ _)) (add_mem (mul_mem (hmono n le_rfl hPL) (pow_mem hu1 2))
            (mul_mem (hmono n le_rfl hQL) (pow_mem hul 2))),
        artTower_ext_add _ (mul_mem (hmono n le_rfl hPL) (pow_mem hu1 2))
          (mul_mem (hmono n le_rfl hQL) (pow_mem hul 2)),
        artTower_ext_mul _ (hmono n le_rfl hPL) (pow_mem hu1 2),
        artTower_ext_mul _ (hmono n le_rfl hQL) (pow_mem hul 2),
        artTower_ext_pow _ hu1, artTower_ext_pow _ hul, hone, hlast, hfix hPL, hfix hQL,
        hfix (pow_mem hβ _), hprev] at hS
      have hne := artTower_U_ne_zero modTwoS hS0 thetaTowerField_S_ne_zero (n + 1)
        (hro.add_even (Even.pow_of_ne_zero even_two (by omega) : Even ((2 : ℤ) ^ (n + 2))))
      rw [show ((2 * (i + 1) + 1 : ℕ) : ℤ) = ((2 * i + 1 : ℕ) : ℤ) + 2 by push_cast; ring,
        show ((2 * i + 1 : ℕ) : ℤ) + 2 + 2 ^ (n + 2) = ((2 * i + 1 : ℕ) : ℤ) + 2 ^ (n + 2) + 2 by
          ring]
      refine mul_left_cancel₀ hne ?_
      rw [hS, hadj2]
      ring
  -- reduction to the representatives
  obtain ⟨ρ, hρ, hρlt, hdvd⟩ := thetaTowerSibling_rep ((2 : ℤ) ^ (n + 2)) r (by positivity)
    ⟨2 ^ (n + 1), by ring⟩ hr
  have hdvd' : (2 : ℤ) ^ (n + 1 + 2) ∣ r - ρ ∨ (2 : ℤ) ^ (n + 1 + 2) ∣ r + ρ := by
    rw [show (2 : ℤ) ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) by ring]
    exact hdvd
  obtain ⟨i, rfl⟩ := hρ
  rw [artTower_U_congr modTwoS (n + 1) hdvd', key i (by exact_mod_cast hρlt)]
  refine artTower_U_congr modTwoS (n + 1) ?_
  rcases hdvd' with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨-c, by push_cast at hc ⊢; linear_combination -hc⟩
  · exact Or.inr ⟨c + 1, by push_cast at hc ⊢; linear_combination hc⟩

/-- **The last involution (Proposition 4.1).** There is an `F₂(z)`-automorphism of the
level-`n+1` theta field fixing the level-`n` field and sending `u_{n+1,r}` to
`u_{n+1,(1 + 2^{n+2}) r}`. -/
theorem artIndep_tower_involution (n : ℕ) :
    ∃ σ : thetaTowerField modTwoS (n + 1) ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS (n + 1),
      (∀ x : thetaTowerField modTwoS (n + 1),
        (x : LaurentSeries (ZMod 2)) ∈ thetaTowerField modTwoS n → σ x = x) ∧
      ∀ (r : ℤ) (hr : thetaTowerU modTwoS (n + 1) r ∈ thetaTowerField modTwoS (n + 1))
        (hr' : thetaTowerU modTwoS (n + 1) ((1 + 2 ^ (n + 2)) * r) ∈
          thetaTowerField modTwoS (n + 1)),
        σ ⟨_, hr⟩ = ⟨_, hr'⟩ := by
  refine ⟨artTower_sigma n, artTower_sigma_fix n, fun r hr hr' ↦ Subtype.ext ?_⟩
  rw [← artTower_ext_apply (artTower_sigma n) hr]
  show artTower_ext (artTower_sigma n) (thetaTowerU modTwoS (n + 1) r) =
    thetaTowerU modTwoS (n + 1) ((1 + 2 ^ (n + 2)) * r)
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom modTwoS modTwo_S_spec.2.1
  rcases Int.even_or_odd r with he | ho
  · have h1 : thetaTowerU modTwoS (n + 1) r = 0 := by
      rw [thetaTowerU, ← hφ, artTower_theta_even _ he, map_zero, zero_div]
    have h2 : thetaTowerU modTwoS (n + 1) ((1 + 2 ^ (n + 2)) * r) = 0 := by
      rw [thetaTowerU, ← hφ, artTower_theta_even _ (he.mul_left _), map_zero, zero_div]
    rw [h1, h2, artTower_ext_zero]
  · rw [artTower_sigma_U n ho]
    refine artTower_U_congr modTwoS (n + 1) (Or.inl ?_)
    obtain ⟨t, rfl⟩ := ho
    exact ⟨-t, by ring⟩

end Ising3D
