import Ising.Shared.Theta.CharacteristicTwo.Field

/-!
# Stage D (generic part): square-root closure, Hasse closure and integrality of quadratic roots

Generic tools for stages D4-D6 of the characteristic-two field theorem (see
`ThetaTowerDefs.lean`), for intermediate fields `L` of `Ω = F₂((z))` over `k = F₂(z)`. Each of
the three closure properties is expressed by a subfield of `Ω` (or an integrality statement)
that contains `k` and is stable under taking roots `u ∈ L` of quadratics `u² + g u + c = 0`,
`g ≠ 0`; they are applied to the theta fields in `ThetaTowerField.lean`.

* `modTwo_algebraMap_mem_subfield`: a subfield of `Ω` containing `z` contains `k`.
* Square roots: `modTwoSqSubfield L = L² + z L²` is a subfield
  (`modTwo_root_mem_sqSubfield`, `modTwo_sqrt_closed_of_gens`); since `z` is not a square in
  `Ω` (`modTwo_single_not_sq`), `L ⊆ L² + z L²` implies that `L` is closed under square roots
  (`modTwo_sqrt_mem`).
* Hasse derivatives: the Taylor shift extends to a ring homomorphism
  `modTwoLaurentTaylor : Ω → Ω[[t]]`, whose coefficients on power series are the Hasse
  derivatives (`modTwoLaurentTaylor_coeff_coe`); `modTwoHasseSubfield L` is the subfield of the
  elements whose Taylor coefficients all lie in `L` (`modTwo_root_mem_hasseSubfield`,
  `modTwo_hasse_closed_of_gens`).
* Integrality: a root of `u² + g u + c = 0` with `g`, `c` integral over `k` is integral
  (`modTwo_root_isIntegral`).
-/

open PowerSeries

namespace Ising3D

/-! ## Subfields containing `z` -/

/-- The image of `z ∈ F₂(z)` in `F₂((z))` is the Laurent series `z`. -/
theorem modTwo_algebraMap_X :
    algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) RatFunc.X =
      HahnSeries.single (1 : ℤ) (1 : ZMod 2) :=
  RatFunc.coe_X

/-- A subfield of `F₂((z))` containing `z` contains the image of `F₂(z)`. -/
theorem modTwo_algebraMap_mem_subfield (F : Subfield (LaurentSeries (ZMod 2)))
    (hT : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈ F) (r : RatFunc (ZMod 2)) :
    algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r ∈ F := by
  have hpoly : ∀ p : Polynomial (ZMod 2),
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))
        (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p) ∈ F := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_X, modTwo_algebraMap_X, RatFunc.algebraMap_C]
      refine mul_mem ?_ (pow_mem hT n)
      have ha : a = 0 ∨ a = 1 := by
        revert a
        decide
      rcases ha with rfl | rfl
      · rw [map_zero, map_zero]
        exact zero_mem _
      · rw [map_one, map_one]
        exact one_mem _
  induction r using RatFunc.induction_on with
  | f p q hq =>
    rw [map_div₀]
    exact div_mem (hpoly p) (hpoly q)

/-- The Laurent series `z` is not a square in `F₂((z))` (its order is odd). -/
theorem modTwo_single_not_sq (a : LaurentSeries (ZMod 2)) :
    a ^ 2 ≠ HahnSeries.single (1 : ℤ) (1 : ZMod 2) := by
  intro h
  have h1 := congrArg HahnSeries.order h
  rw [HahnSeries.order_pow, HahnSeries.order_single one_ne_zero] at h1
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1
  omega

/-! ## Square-root closure -/

/-- The set `L² + z L²` of an intermediate field `L` of `F₂((z))/F₂(z)`, as a subfield of
`F₂((z))`. -/
def modTwoSqSubfield (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) :
    Subfield (LaurentSeries (ZMod 2)) where
  carrier := {x | ∃ e ∈ L, ∃ f ∈ L, x = e ^ 2 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * f ^ 2}
  mul_mem' := by
    rintro _ _ ⟨e, he, f, hf, rfl⟩ ⟨e', he', f', hf', rfl⟩
    have hchar := modTwo_laurent_charP
    have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
    have hT : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈ L :=
      modTwo_algebraMap_X ▸ L.algebraMap_mem _
    refine ⟨e * e' + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (f * f'),
      L.add_mem (L.mul_mem he he') (L.mul_mem hT (L.mul_mem hf hf')),
      e * f' + e' * f, L.add_mem (L.mul_mem he hf') (L.mul_mem he' hf), ?_⟩
    linear_combination (-(2 * e * e' * f * f' * HahnSeries.single (1 : ℤ) (1 : ZMod 2))) * h2
  one_mem' := ⟨1, one_mem _, 0, zero_mem _, by ring⟩
  add_mem' := by
    rintro _ _ ⟨e, he, f, hf, rfl⟩ ⟨e', he', f', hf', rfl⟩
    have hchar := modTwo_laurent_charP
    have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
    refine ⟨e + e', L.add_mem he he', f + f', L.add_mem hf hf', ?_⟩
    linear_combination (-(e * e' + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (f * f'))) * h2
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by ring⟩
  neg_mem' := by
    rintro _ ⟨e, he, f, hf, rfl⟩
    have hchar := modTwo_laurent_charP
    exact ⟨e, he, f, hf, CharTwo.neg_eq _⟩
  inv_mem' := by
    rintro _ ⟨e, he, f, hf, rfl⟩
    have hT : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈ L :=
      modTwo_algebraMap_X ▸ L.algebraMap_mem _
    have hx : e ^ 2 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * f ^ 2 ∈ L :=
      L.add_mem (pow_mem he 2) (L.mul_mem hT (pow_mem hf 2))
    refine ⟨e / (e ^ 2 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * f ^ 2), L.div_mem he hx,
      f / (e ^ 2 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * f ^ 2), L.div_mem hf hx, ?_⟩
    rcases eq_or_ne (e ^ 2 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * f ^ 2) 0 with h0 | h0
    · rw [h0]
      simp
    · field_simp

/-- Membership in `L² + z L²`. -/
theorem modTwo_mem_sqSubfield (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
    (x : LaurentSeries (ZMod 2)) :
    x ∈ modTwoSqSubfield L ↔
      ∃ e ∈ L, ∃ f ∈ L, x = e ^ 2 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * f ^ 2 :=
  Iff.rfl

/-- `L² + z L²` contains the image of `F₂(z)`. -/
theorem modTwo_algebraMap_mem_sqSubfield
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) (r : RatFunc (ZMod 2)) :
    algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r ∈ modTwoSqSubfield L :=
  modTwo_algebraMap_mem_subfield _
    ((modTwo_mem_sqSubfield L _).mpr ⟨0, zero_mem _, 1, one_mem _, by ring⟩) r

/-- Squares of elements of `L` lie in `L² + z L²`. -/
theorem modTwo_sq_mem_sqSubfield
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
    {u : LaurentSeries (ZMod 2)} (hu : u ∈ L) : u ^ 2 ∈ modTwoSqSubfield L :=
  (modTwo_mem_sqSubfield L _).mpr ⟨u, hu, 0, zero_mem _, by ring⟩

/-- A root `u ∈ L` of `u² + g u + c = 0` with `g ≠ 0` and `g, c ∈ L² + z L²` lies in
`L² + z L²`: `u = (u² + c)/g`. -/
theorem modTwo_root_mem_sqSubfield
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
    {u g c : LaurentSeries (ZMod 2)} (hu : u ∈ L) (hg : g ∈ modTwoSqSubfield L)
    (hc : c ∈ modTwoSqSubfield L) (hg0 : g ≠ 0) (h : u ^ 2 + g * u + c = 0) :
    u ∈ modTwoSqSubfield L := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have hu' : u = (u ^ 2 + c) / g := by
    field_simp
    linear_combination (-1 : LaurentSeries (ZMod 2)) * h + (g * u) * h2
  rw [hu']
  exact div_mem (add_mem (modTwo_sq_mem_sqSubfield L hu) hc) hg

/-- **Square-root closure**: if `L ⊆ L² + z L²` then `a² ∈ L` implies `a ∈ L`, because `z` is
not a square in `F₂((z))`. -/
theorem modTwo_sqrt_mem (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
    (hL : ∀ x ∈ L, x ∈ modTwoSqSubfield L) (a : LaurentSeries (ZMod 2)) (ha : a ^ 2 ∈ L) :
    a ∈ L := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  obtain ⟨e, he, f, hf, h⟩ := hL _ ha
  have hf0 : f = 0 := by
    by_contra hf0
    refine modTwo_single_not_sq ((a + e) / f) ?_
    field_simp
    linear_combination h + (a * e + e ^ 2) * h2
  rw [hf0] at h
  have hae : (a + e) ^ 2 = 0 := by
    linear_combination h + (a * e + e ^ 2) * h2
  have hae' : a = e := by
    have h3 : a + e = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hae
    linear_combination h3 - e * h2
  rw [hae']
  exact he

/-- **Square-root closure**, generic form: if `L = F₂(z)(S)` and every generator lies in
`L² + z L²`, then `a² ∈ L` implies `a ∈ L`. -/
theorem modTwo_sqrt_closed_of_gens (S : Set (LaurentSeries (ZMod 2)))
    (hS : ∀ u ∈ S, u ∈ modTwoSqSubfield (IntermediateField.adjoin (RatFunc (ZMod 2)) S))
    (a : LaurentSeries (ZMod 2))
    (ha : a ^ 2 ∈ IntermediateField.adjoin (RatFunc (ZMod 2)) S) :
    a ∈ IntermediateField.adjoin (RatFunc (ZMod 2)) S := by
  refine modTwo_sqrt_mem _ (fun x hx ↦ ?_) a ha
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact modTwo_algebraMap_mem_sqSubfield _ r
  | add x y _ _ hx hy => exact add_mem hx hy
  | inv x _ hx => exact inv_mem hx
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-! ## The Taylor shift on Laurent series and Hasse closure -/

/-- The Taylor shift on power series over `F₂`, with values in `F₂((z))[[t]]`, sends the powers
of `z` to units. -/
theorem modTwo_taylor_isUnit (y : Submonoid.powers (PowerSeries.X : (ZMod 2)⟦X⟧)) :
    IsUnit (((PowerSeries.map (HahnSeries.ofPowerSeries ℤ (ZMod 2))).comp hasseObsTaylor)
      (y : (ZMod 2)⟦X⟧)) := by
  obtain ⟨_, n, rfl⟩ := y
  rw [map_pow]
  refine IsUnit.pow n ?_
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.comp_apply, hasseObsTaylor_X, map_add,
    map_add, PowerSeries.map_C, PowerSeries.map_X, constantCoeff_C, constantCoeff_X, add_zero,
    HahnSeries.ofPowerSeries_X]
  exact (HahnSeries.single_ne_zero one_ne_zero).isUnit

/-- The Taylor shift `x(z) ↦ x(z + t)` on Laurent series over `F₂`, a ring homomorphism
`F₂((z)) → F₂((z))[[t]]` extending `hasseObsTaylor` on power series (`F₂((z))` is the
localisation of `F₂[[z]]` at the powers of `z`, and `z + t` is a unit of `F₂((z))[[t]]`). Its
coefficients are the Hasse derivatives of Laurent series; being a ring homomorphism encodes the
Leibniz rule. -/
noncomputable def modTwoLaurentTaylor :
    LaurentSeries (ZMod 2) →+* PowerSeries (LaurentSeries (ZMod 2)) :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : (ZMod 2)⟦X⟧))
    (g := (PowerSeries.map (HahnSeries.ofPowerSeries ℤ (ZMod 2))).comp hasseObsTaylor)
    modTwo_taylor_isUnit

/-- On power series the Laurent Taylor shift is the Taylor shift `hasseObsTaylor`. -/
theorem modTwoLaurentTaylor_coe (f : (ZMod 2)⟦X⟧) :
    modTwoLaurentTaylor (HahnSeries.ofPowerSeries ℤ (ZMod 2) f) =
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ (ZMod 2)) (hasseObsTaylor f) := by
  rw [← LaurentSeries.coe_algebraMap, modTwoLaurentTaylor, IsLocalization.lift_eq,
    RingHom.comp_apply]

/-- The coefficients of the Laurent Taylor shift of a power series are its Hasse
derivatives. -/
theorem modTwoLaurentTaylor_coeff_coe (f : (ZMod 2)⟦X⟧) (j : ℕ) :
    coeff j (modTwoLaurentTaylor (HahnSeries.ofPowerSeries ℤ (ZMod 2) f)) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (hasseObsDeriv j f) := by
  rw [modTwoLaurentTaylor_coe, coeff_map, hasseObs_coeff_taylor]

/-- The constant coefficient of the Laurent Taylor shift `x(z + t)` is `x(z)`. -/
theorem modTwoLaurentTaylor_constantCoeff (x : LaurentSeries (ZMod 2)) :
    constantCoeff (modTwoLaurentTaylor x) = x := by
  have h : (constantCoeff (R := LaurentSeries (ZMod 2))).comp modTwoLaurentTaylor =
      RingHom.id (LaurentSeries (ZMod 2)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : (ZMod 2)⟦X⟧)) ?_
    ext f : 1
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      LaurentSeries.coe_algebraMap, ← coeff_zero_eq_constantCoeff_apply,
      modTwoLaurentTaylor_coeff_coe, hasseObsDeriv_zero]
  exact RingHom.congr_fun h x

/-- Division of power series over `F₂((z))` with coefficients in a subfield, one coefficient at
a time: if the coefficients of `A` lie in `L`, `A(0) ≠ 0`, the coefficients of `F` of index
`< j` lie in `L` and so does the `j`-th coefficient of `A F`, then the `j`-th coefficient of
`F` lies in `L`. -/
theorem modTwo_coeff_mem_of_mul
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
    (A F : PowerSeries (LaurentSeries (ZMod 2))) (hA : ∀ i, coeff i A ∈ L)
    (hA0 : constantCoeff A ≠ 0) (j : ℕ) (hF : ∀ i < j, coeff i F ∈ L)
    (hAF : coeff j (A * F) ∈ L) : coeff j F ∈ L := by
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a A * coeff b F),
    Finset.sum_range_succ'] at hAF
  have hsum : ∑ k ∈ Finset.range j, coeff (k + 1) A * coeff (j - (k + 1)) F ∈ L :=
    sum_mem fun k hk ↦ L.mul_mem (hA _) (hF _ (by have := Finset.mem_range.mp hk; omega))
  have h0 : coeff 0 A * coeff j F ∈ L := by
    have h1 := L.sub_mem hAF hsum
    rwa [add_sub_cancel_left, Nat.sub_zero] at h1
  have h1 : coeff j F = (coeff 0 A)⁻¹ * (coeff 0 A * coeff j F) := by
    rw [← mul_assoc, inv_mul_cancel₀ (by rwa [coeff_zero_eq_constantCoeff_apply]), one_mul]
  rw [h1]
  exact L.mul_mem (L.inv_mem (hA 0)) h0

/-- The elements of `F₂((z))` all of whose Hasse derivatives (the coefficients of the Laurent
Taylor shift) lie in a given intermediate field `L`, as a subfield of `F₂((z))`: closed under
products by the Leibniz rule and under inverses by `modTwo_coeff_mem_of_mul`. -/
def modTwoHasseSubfield (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) :
    Subfield (LaurentSeries (ZMod 2)) where
  carrier := {x | ∀ j, coeff j (modTwoLaurentTaylor x) ∈ L}
  mul_mem' := by
    intro x y hx hy j
    rw [map_mul, coeff_mul]
    exact sum_mem fun p _ ↦ L.mul_mem (hx _) (hy _)
  one_mem' := by
    intro j
    rw [map_one, coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := by
    intro x y hx hy j
    rw [map_add, map_add]
    exact L.add_mem (hx j) (hy j)
  zero_mem' := by
    intro j
    rw [map_zero, map_zero]
    exact zero_mem _
  neg_mem' := by
    intro x hx j
    rw [map_neg, map_neg]
    exact L.neg_mem (hx j)
  inv_mem' := by
    intro x hx j
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero, map_zero, map_zero]
      exact zero_mem _
    · induction j using Nat.strong_induction_on with
      | _ j ih =>
        refine modTwo_coeff_mem_of_mul L (modTwoLaurentTaylor x) _ hx
          (by rw [modTwoLaurentTaylor_constantCoeff]; exact hx0) j ih ?_
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one, coeff_one]
        split_ifs
        · exact one_mem _
        · exact zero_mem _

/-- Membership in the Hasse-closed subfield of `L`. -/
theorem modTwo_mem_hasseSubfield
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
    (x : LaurentSeries (ZMod 2)) :
    x ∈ modTwoHasseSubfield L ↔ ∀ j, coeff j (modTwoLaurentTaylor x) ∈ L :=
  Iff.rfl

/-- The Hasse-closed subfield of `L` contains the image of `F₂(z)`: the Taylor shift of `z` is
`z + t`. -/
theorem modTwo_algebraMap_mem_hasseSubfield
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) (r : RatFunc (ZMod 2)) :
    algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r ∈ modTwoHasseSubfield L := by
  refine modTwo_algebraMap_mem_subfield _ ((modTwo_mem_hasseSubfield L _).mpr fun j ↦ ?_) r
  have hT : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈ L :=
    modTwo_algebraMap_X ▸ L.algebraMap_mem _
  rw [← HahnSeries.ofPowerSeries_X, modTwoLaurentTaylor_coe, hasseObsTaylor_X, map_add,
    PowerSeries.map_C, PowerSeries.map_X, map_add, coeff_C, coeff_X,
    HahnSeries.ofPowerSeries_X]
  split_ifs
  · exact L.add_mem hT (one_mem _)
  · exact L.add_mem hT (zero_mem _)
  · exact L.add_mem (zero_mem _) (one_mem _)
  · exact L.add_mem (zero_mem _) (zero_mem _)

/-- A root `u ∈ L` of `u² + g u + c = 0` with `g ≠ 0` and `g`, `c` in the Hasse-closed subfield
of `L` lies in the Hasse-closed subfield: in characteristic two the `j`-th coefficient of the
square of the Taylor shift of `u` involves only its coefficients of index `≤ j/2`, so the
relation determines the Hasse derivatives of `u` recursively. -/
theorem modTwo_root_mem_hasseSubfield
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
    {u g c : LaurentSeries (ZMod 2)} (hu : u ∈ L) (hg : g ∈ modTwoHasseSubfield L)
    (hc : c ∈ modTwoHasseSubfield L) (hg0 : g ≠ 0) (h : u ^ 2 + g * u + c = 0) :
    u ∈ modTwoHasseSubfield L := by
  have hchar := modTwo_laurent_charP
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [coeff_zero_eq_constantCoeff_apply, modTwoLaurentTaylor_constantCoeff]
      exact hu
    · refine modTwo_coeff_mem_of_mul L (modTwoLaurentTaylor g) _ hg
        (by rw [modTwoLaurentTaylor_constantCoeff]; exact hg0) j ih ?_
      have hEq : modTwoLaurentTaylor g * modTwoLaurentTaylor u =
          -(modTwoLaurentTaylor u ^ 2 + modTwoLaurentTaylor c) := by
        have h1 := congrArg modTwoLaurentTaylor h
        rw [map_add, map_add, map_mul, map_pow, map_zero] at h1
        linear_combination h1
      rw [hEq, map_neg, map_add]
      refine L.neg_mem (L.add_mem ?_ (hc j))
      rw [← PowerSeries.map_frobenius_expand 2 two_ne_zero, coeff_map, coeff_expand]
      split_ifs with hd
      · rw [frobenius_def]
        exact pow_mem (ih _ (Nat.div_lt_self hj (by norm_num))) 2
      · rw [map_zero]
        exact zero_mem _

/-- **Hasse closure**, generic form: if `L = F₂(z)(S)` and every generator lies in the
Hasse-closed subfield of `L`, then every power series lying in `L` has all its Hasse derivatives
in `L`. -/
theorem modTwo_hasse_closed_of_gens (S : Set (LaurentSeries (ZMod 2)))
    (hS : ∀ u ∈ S, u ∈ modTwoHasseSubfield (IntermediateField.adjoin (RatFunc (ZMod 2)) S))
    (f : (ZMod 2)⟦X⟧)
    (hf : HahnSeries.ofPowerSeries ℤ (ZMod 2) f ∈ IntermediateField.adjoin (RatFunc (ZMod 2)) S)
    (j : ℕ) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (hasseObsDeriv j f) ∈
      IntermediateField.adjoin (RatFunc (ZMod 2)) S := by
  have hall : ∀ x ∈ IntermediateField.adjoin (RatFunc (ZMod 2)) S,
      x ∈ modTwoHasseSubfield (IntermediateField.adjoin (RatFunc (ZMod 2)) S) := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap r => exact modTwo_algebraMap_mem_hasseSubfield _ r
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [← modTwoLaurentTaylor_coeff_coe]
  exact hall _ hf j

/-! ## Integrality of roots of quadratics -/

/-- A root of `u² + g u + c = 0` whose coefficients `g`, `c` are integral over `F₂(z)` is
integral over `F₂(z)`. -/
theorem modTwo_root_isIntegral {u g c : LaurentSeries (ZMod 2)}
    (hg : IsIntegral (RatFunc (ZMod 2)) g) (hc : IsIntegral (RatFunc (ZMod 2)) c)
    (h : u ^ 2 + g * u + c = 0) : IsIntegral (RatFunc (ZMod 2)) u := by
  have hu : IsIntegral (integralClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) u := by
    refine ⟨Polynomial.X ^ 2 + (Polynomial.C (⟨g, hg⟩ :
      integralClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) * Polynomial.X +
      Polynomial.C (⟨c, hc⟩ : integralClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))),
      Polynomial.monic_X_pow_add ((Polynomial.degree_linear_le).trans_lt (by norm_num)), ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, ← add_assoc]
    exact h
  exact isIntegral_trans u hu

end Ising3D
