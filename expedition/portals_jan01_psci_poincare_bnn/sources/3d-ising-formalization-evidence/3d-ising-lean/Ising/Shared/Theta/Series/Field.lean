import Ising.Shared.Theta.Series.Theta
import Ising.Shared.Theta.CharacteristicTwo.Bridge
import Ising.Shared.Theta.CharacteristicTwo.Closure

/-!
# Stages D3-D6: the theta fields

Stages D3-D6 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`), for the theta
fields `L_n = F₂(z)(u_{l,r} : l ≤ n)`, `u_{l,r} = θ_{l,r}(s(z))/Θ(s(z))`. Everything here is
derived from the following statements of other stages: the sibling identities
`thetaTower_sibling_add`, `thetaTower_sibling_mul`, the order `thetaTower_order` and the
partition `thetaTower_sum` (stage A5), and `modTwo_S_spec`, `modTwo_delta_Z` (stage B).

* The quadratic relation `u_{l+1,r}² + u_{l,r} u_{l+1,r} + β^{4^l} u_{l,2d-r}² = 0`
  (`thetaTowerField_U_quadratic`, `thetaTowerField_delta`), with indices reduced to the odd
  representatives of the previous level (`thetaTowerField_level_reduce`), and the resulting
  induction principle `thetaTowerField_gens_mem`: a subfield of `F₂((z))` containing `F₂(z)`
  and stable under roots of such quadratics contains all theta ratios.
* D3: `thetaTower_gen_rec` (the Artin–Schreier recursion of `b_{n+1} = u_{n,1}`) and
  `thetaTower_finrank_ge4` (degree `≥ 2ⁿ` of the twisted theta field, from
  `thetaTower_artinSchreier` and `modTwo_beta4_not_wp`).
* D4: `thetaTower_finiteDimensional`.
* D5: `thetaTower_hasse_closed`.
* D6: `thetaTower_sqrt_closed`.
-/

open PowerSeries

namespace Ising3D

/-! ## Indices and the quadratic relation between consecutive levels -/

/-- `θ_{M,r}` depends only on the class of `±r` modulo `M`. -/
theorem thetaTowerField_theta_congr (M : ℕ) {r r' : ℤ}
    (h : (r : ZMod M) = r' ∨ (r : ZMod M) = -r') :
    thetaTowerTheta M r = thetaTowerTheta M r' := by
  have key : ∀ n : ℕ, ((n : ZMod M) = r ∨ (n : ZMod M) = -r) ↔
      ((n : ZMod M) = r' ∨ (n : ZMod M) = -r') := by
    intro n
    rcases h with h | h
    · rw [h]
    · rw [h, neg_neg]
      exact or_comm
  ext e
  rw [thetaTowerTheta, thetaTowerTheta, coeff_mk, coeff_mk]
  classical
  exact if_congr (exists_congr fun n ↦ and_congr_right fun _ ↦ key n) rfl rfl

/-- Membership in the set of odd representatives `1, 3, …, 2d - 1`. -/
theorem thetaTowerField_mem_odd (n r : ℕ) : r ∈ thetaTowerOdd n ↔ r < 2 ^ (n + 1) ∧ Odd r := by
  rw [thetaTowerOdd, Finset.mem_filter, Finset.mem_range]

/-- Reduction of indices to the previous level: for an odd representative `r` of level `l + 1`,
the thetas `θ_{l,r}` and `θ_{l,2d-r}` (`d = 2^l`) of level `l` are thetas of odd
representatives of level `l`. -/
theorem thetaTowerField_level_reduce (l r : ℕ) (hr : r ∈ thetaTowerOdd (l + 1)) :
    (∃ r1 ∈ thetaTowerOdd l, thetaTowerLevelTheta l (r : ℤ) = thetaTowerLevelTheta l (r1 : ℤ)) ∧
      (∃ r2 ∈ thetaTowerOdd l, thetaTowerLevelTheta l (2 ^ (l + 1) - (r : ℤ)) =
        thetaTowerLevelTheta l (r2 : ℤ)) := by
  rw [thetaTowerField_mem_odd] at hr
  obtain ⟨hlt, hodd⟩ := hr
  have hA : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by ring
  have hlt' : r < 2 * 2 ^ (l + 1) := by
    rw [← hA]
    exact hlt
  have hrpos : 0 < r := hodd.pos
  have heven : Even (2 ^ (l + 1)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have heven2 : Even (2 ^ (l + 2)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hne : r ≠ 2 ^ (l + 1) := fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (h ▸ heven)
  have hz : ((2 : ZMod (2 ^ (l + 2))) ^ (l + 2)) = 0 := by
    have h := ZMod.natCast_self (2 ^ (l + 2))
    push_cast at h
    exact h
  rcases Nat.lt_or_ge r (2 ^ (l + 1)) with h1 | h1
  · refine ⟨⟨r, (thetaTowerField_mem_odd l r).mpr ⟨h1, hodd⟩, rfl⟩, ⟨2 ^ (l + 1) - r,
      (thetaTowerField_mem_odd _ _).mpr ⟨by omega, Nat.Even.sub_odd h1.le heven hodd⟩, ?_⟩⟩
    rw [Nat.cast_sub h1.le]
    push_cast
    rfl
  · have h2 : 2 ^ (l + 1) < r := lt_of_le_of_ne h1 (Ne.symm hne)
    have h3 : r ≤ 2 ^ (l + 2) := by
      rw [hA]
      exact hlt'.le
    have h4 : 2 ^ (l + 2) - r < 2 ^ (l + 1) := by
      rw [hA]
      omega
    refine ⟨⟨2 ^ (l + 2) - r, (thetaTowerField_mem_odd _ _).mpr
      ⟨h4, Nat.Even.sub_odd h3 heven2 hodd⟩, ?_⟩, ⟨r - 2 ^ (l + 1),
      (thetaTowerField_mem_odd _ _).mpr ⟨by omega, Nat.Odd.sub_even h1 hodd heven⟩, ?_⟩⟩
    · refine thetaTowerField_theta_congr _ (Or.inr ?_)
      rw [Nat.cast_sub h3]
      push_cast
      rw [hz]
      ring
    · refine thetaTowerField_theta_congr _ (Or.inr ?_)
      rw [Nat.cast_sub h1]
      push_cast
      ring

/-- The quadratic relation between consecutive levels, as an identity of `q`-series (sibling
sum and product): for odd `r`,
`θ_{l+1,r}² + θ_{l,r} θ_{l+1,r} + Δ^{4^l} θ_{l,2d-r}² = 0`, `Δ = q Θ⁸`, `d = 2^l`. -/
theorem thetaTowerField_quadratic (l : ℕ) (r : ℤ) (hr : Odd r) :
    thetaTowerLevelTheta (l + 1) r ^ 2 +
        thetaTowerLevelTheta l r * thetaTowerLevelTheta (l + 1) r +
      (X * thetaTowerJacobi ^ 8) ^ (4 ^ l) * thetaTowerLevelTheta l (2 ^ (l + 1) - r) ^ 2 = 0 := by
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := CharTwo.two_eq_zero
  have ha := thetaTower_sibling_add l r
  have hm := thetaTower_sibling_mul l r hr
  have e : (X * thetaTowerJacobi ^ 8 : (ZMod 2)⟦X⟧) ^ (4 ^ l) =
      X ^ (4 ^ l) * thetaTowerJacobi ^ (2 * 4 ^ (l + 1)) := by
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  rw [e]
  linear_combination (thetaTowerLevelTheta (l + 1) r ^ 2 +
    thetaTowerLevelTheta (l + 1) r * thetaTowerLevelTheta (l + 1) (2 ^ (l + 2) - r)) * h2 -
    thetaTowerLevelTheta (l + 1) r * ha - hm

/-- `Θ` has constant coefficient `1`. -/
theorem thetaTowerField_jacobi_constantCoeff : constantCoeff thetaTowerJacobi = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, thetaTowerJacobi, coeff_mk]
  have h : ∃ n : ℕ, n ^ 2 = 8 * 0 + 1 := ⟨1, by norm_num⟩
  simp only [h, ↓reduceIte]

/-- Evaluation of `q`-series at a point `q = g(z)` without constant term, as a ring
homomorphism `F₂[[q]] → F₂((z))`. -/
theorem thetaTowerField_exists_hom (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) :
    ∃ φ : (ZMod 2)⟦X⟧ →+* LaurentSeries (ZMod 2),
      ∀ f, φ f = HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp f g) :=
  ⟨(HahnSeries.ofPowerSeries ℤ (ZMod 2)).comp
    (PowerSeries.substAlgHom (HasSubst.of_constantCoeff_zero' hg)).toRingHom, fun f ↦ by
      rw [RingHom.comp_apply, modTwoComp, ← PowerSeries.coe_substAlgHom
        (HasSubst.of_constantCoeff_zero' hg)]
      rfl⟩

/-- A `q`-series with nonzero constant coefficient does not vanish at `q = g(z)`. -/
theorem thetaTowerField_comp_ne_zero (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (f : (ZMod 2)⟦X⟧) (hf : constantCoeff f ≠ 0) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp f g) ≠ 0 := by
  intro h0
  have h1 : modTwoComp f g = 0 :=
    HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
  have h2 := bulkModTwo_constantCoeff_subst g f hg
  rw [show f.subst g = modTwoComp f g from rfl, h1, map_zero] at h2
  exact hf h2.symm

/-- The theta ratios at a point `g` satisfy the quadratic relation between consecutive levels:
`u_{l+1,r}² + u_{l,r} u_{l+1,r} + Δ(g)^{4^l} u_{l,2d-r}² = 0` for odd `r`. -/
theorem thetaTowerField_U_quadratic (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (l : ℕ) (r : ℤ)
    (hr : Odd r) :
    thetaTowerU g (l + 1) r ^ 2 + thetaTowerU g l r * thetaTowerU g (l + 1) r +
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^ (4 ^ l) *
        thetaTowerU g l (2 ^ (l + 1) - r) ^ 2 = 0 := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  have hY : φ thetaTowerJacobi ≠ 0 := by
    rw [hφ]
    exact thetaTowerField_comp_ne_zero g hg _ (by
      rw [thetaTowerField_jacobi_constantCoeff]
      exact one_ne_zero)
  have h := congrArg φ (thetaTowerField_quadratic l r hr)
  rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_zero] at h
  simp only [thetaTowerU, ← hφ]
  field_simp
  linear_combination h

/-- `Δ(s(z)) = β` in `F₂((z))`: the transport of `modTwo_delta_Z`. -/
theorem thetaTowerField_delta :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) modTwoS) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) modTwoBeta := by
  obtain ⟨hZ0, hS0, hZS, hSZ⟩ := modTwo_S_spec
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom modTwoS hS0
  have h := congrArg φ modTwo_delta_Z.1
  rw [map_mul, map_pow, map_add, map_one, hφ modTwoZ, hZS, HahnSeries.ofPowerSeries_X] at h
  have h1T : (1 : LaurentSeries (ZMod 2)) + HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 :=
    (modTwo_order_add_eq_left one_ne_zero (Or.inr (by
      rw [HahnSeries.order_one, HahnSeries.order_single one_ne_zero]
      exact zero_lt_one))).1
  rw [← hφ, modTwoBeta, map_div₀, map_pow, map_add, map_one, modTwo_algebraMap_X,
    eq_div_iff (pow_ne_zero 4 h1T)]
  exact h

/-- The level-zero theta ratio is `u_{0,1} = 1`. -/
theorem thetaTowerField_U_zero (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) :
    thetaTowerU g 0 ((1 : ℕ) : ℤ) = 1 := by
  have h := thetaTower_sum 0
  have hodd : thetaTowerOdd 0 = {1} := by decide
  rw [hodd, Finset.sum_singleton] at h
  rw [thetaTowerU, h]
  exact div_self (thetaTowerField_comp_ne_zero g hg _ (by
    rw [thetaTowerField_jacobi_constantCoeff]
    exact one_ne_zero))

/-- The theta ratios of odd representatives do not vanish (at a point `g ≠ 0`). -/
theorem thetaTowerField_U_ne_zero (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (l r : ℕ) (hr : r ∈ thetaTowerOdd l) : thetaTowerU g l (r : ℤ) ≠ 0 := by
  obtain ⟨hlt, hodd⟩ := (thetaTowerField_mem_odd l r).mp hr
  obtain ⟨w, hw1, hw⟩ := thetaTower_order l r hodd hlt
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  have hX : φ X ≠ 0 := by
    rw [hφ, modTwoComp, PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' hg)]
    exact fun h0 ↦ hg0 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  have hw' : φ w ≠ 0 := by
    rw [hφ]
    exact thetaTowerField_comp_ne_zero g hg _ (by rw [hw1]; exact one_ne_zero)
  rw [thetaTowerU, ← hφ, ← hφ, hw, map_mul, map_pow]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) hw') ?_
  rw [hφ]
  exact thetaTowerField_comp_ne_zero g hg _ (by
    rw [thetaTowerField_jacobi_constantCoeff]
    exact one_ne_zero)

/-- **Induction along the theta tower.** Let `Δ(g) = g Θ(g)⁸` be a rational function of `z`.
A subfield `F` of `F₂((z))` that contains `F₂(z)` and every root `u ∈ L_n` of a quadratic
`u² + g' u + c' = 0` with `g' ≠ 0`, `g', c' ∈ F`, contains all theta ratios of levels `≤ n`. -/
theorem thetaTowerField_gens_mem (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (c : RatFunc (ZMod 2))
    (hc : HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) c)
    (n : ℕ) (F : Subfield (LaurentSeries (ZMod 2)))
    (hk : ∀ r : RatFunc (ZMod 2), algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r ∈ F)
    (hq : ∀ u g' c' : LaurentSeries (ZMod 2), u ∈ thetaTowerField g n → g' ∈ F → c' ∈ F →
      g' ≠ 0 → u ^ 2 + g' * u + c' = 0 → u ∈ F) :
    ∀ u ∈ thetaTowerGens g n, u ∈ F := by
  have key : ∀ l, l ≤ n → ∀ r ∈ thetaTowerOdd l, thetaTowerU g l (r : ℤ) ∈ F := by
    intro l
    induction l with
    | zero =>
      intro _ r hr
      have hodd : thetaTowerOdd 0 = {1} := by decide
      rw [hodd, Finset.mem_singleton] at hr
      rw [hr, thetaTowerField_U_zero g hg]
      exact one_mem _
    | succ l ih =>
      intro hl r hr
      obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := thetaTowerField_level_reduce l r hr
      have hodd : Odd (r : ℤ) := by
        exact_mod_cast ((thetaTowerField_mem_odd _ _).mp hr).2
      have hquad := thetaTowerField_U_quadratic g hg l (r : ℤ) hodd
      have eU1 : thetaTowerU g l (r : ℤ) = thetaTowerU g l (r1 : ℤ) := by
        rw [thetaTowerU, thetaTowerU, e1]
      have eU2 : thetaTowerU g l (2 ^ (l + 1) - (r : ℤ)) = thetaTowerU g l (r2 : ℤ) := by
        rw [thetaTowerU, thetaTowerU, e2]
      rw [eU1, eU2, hc] at hquad
      exact hq _ _ _ (IntermediateField.subset_adjoin _ _ ⟨l + 1, hl, r, hr, rfl⟩)
        (ih (by omega) r1 hr1)
        (mul_mem (pow_mem (hk c) _) (pow_mem (ih (by omega) r2 hr2) 2))
        (thetaTowerField_U_ne_zero g hg hg0 l r1 hr1) hquad
  rintro u ⟨l, hl, r, hr, rfl⟩
  exact key l hl r hr

/-! ## The theta fields at the point `s(z)` -/

/-- The compositional inverse `s(z)` is not the zero series. -/
theorem thetaTowerField_S_ne_zero : modTwoS ≠ 0 := by
  obtain ⟨hZ0, hS0, hZS, hSZ⟩ := modTwo_S_spec
  intro h0
  rw [h0, modTwoComp, ← PowerSeries.coe_substAlgHom (HasSubst.of_constantCoeff_zero' hZ0),
    map_zero] at hSZ
  exact X_ne_zero hSZ.symm

/-- The theta ratios of levels `≤ n` at the point `s(z)` lie in any subfield of `F₂((z))` that
contains `z` and is stable under roots in `L_n` of quadratics with nonzero linear coefficient. -/
theorem thetaTowerField_gens_mem_S (n : ℕ) (F : Subfield (LaurentSeries (ZMod 2)))
    (hk : ∀ r : RatFunc (ZMod 2), algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r ∈ F)
    (hq : ∀ u g' c' : LaurentSeries (ZMod 2), u ∈ thetaTowerField modTwoS n → g' ∈ F → c' ∈ F →
      g' ≠ 0 → u ^ 2 + g' * u + c' = 0 → u ∈ F) :
    ∀ u ∈ thetaTowerGens modTwoS n, u ∈ F :=
  thetaTowerField_gens_mem modTwoS modTwo_S_spec.2.1 thetaTowerField_S_ne_zero modTwoBeta
    thetaTowerField_delta n F hk hq

/-- The generator `b_{n+1} = u_{n,1}`. -/
theorem thetaTowerField_gen_succ (n : ℕ) : thetaTowerGen (n + 1) = thetaTowerU modTwoS n 1 := by
  simp [thetaTowerGen]

/-- The sibling of the generator: `u_{n,2d-1} = b_{n+1} + b_n` (`d = 2ⁿ`). -/
theorem thetaTowerField_gen_sibling (n : ℕ) :
    thetaTowerU modTwoS n (2 ^ (n + 1) - 1) = thetaTowerGen (n + 1) + thetaTowerGen n := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  rcases n with _ | m
  · rw [thetaTowerField_gen_succ, show thetaTowerGen 0 = 0 from rfl, add_zero]
    norm_num
  · have hS0 := modTwo_S_spec.2.1
    obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom modTwoS hS0
    have ha := congrArg φ (thetaTower_sibling_add m 1)
    rw [map_add] at ha
    rw [thetaTowerField_gen_succ, thetaTowerField_gen_succ]
    simp only [thetaTowerU, ← hφ]
    rw [← add_div]
    congr 1
    linear_combination ha - φ (thetaTowerLevelTheta (m + 1) 1) * h2

/-- The generators satisfy the Artin–Schreier recursion with `c = β` (sibling identities
transported by `q ↦ s(z)`, and `Δ(s) = β`). -/
theorem thetaTower_gen_rec (n : ℕ) :
    thetaTowerGen (n + 2) ^ 2 + thetaTowerGen (n + 1) * thetaTowerGen (n + 2) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) modTwoBeta ^ (4 ^ n) *
        (thetaTowerGen (n + 1) + thetaTowerGen n) ^ 2 := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have hquad := thetaTowerField_U_quadratic modTwoS modTwo_S_spec.2.1 n 1 odd_one
  rw [thetaTowerField_delta, thetaTowerField_gen_sibling, ← thetaTowerField_gen_succ,
    ← thetaTowerField_gen_succ] at hquad
  linear_combination hquad - (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) modTwoBeta ^
    (4 ^ n) * (thetaTowerGen (n + 1) + thetaTowerGen n) ^ 2) * h2

/-- The set of theta ratios of levels `≤ n` is finite. -/
theorem thetaTowerField_gens_finite (g : (ZMod 2)⟦X⟧) (n : ℕ) : (thetaTowerGens g n).Finite := by
  refine Set.Finite.subset ((Finset.range (n + 1) ×ˢ Finset.range (2 ^ (n + 1))).finite_toSet.image
    (fun p : ℕ × ℕ ↦ thetaTowerU g p.1 (p.2 : ℤ))) ?_
  rintro u ⟨l, hl, r, hr, rfl⟩
  refine ⟨(l, r), ?_, rfl⟩
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, Finset.mem_range,
    Finset.mem_range]
  exact ⟨by omega, lt_of_lt_of_le ((thetaTowerField_mem_odd l r).mp hr).1
    (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- Every theta field is a finite extension of `F₂(z)` (each `u` is a root of a quadratic over
the previous level, by the sibling identities). -/
theorem thetaTower_finiteDimensional (n : ℕ) :
    FiniteDimensional (RatFunc (ZMod 2)) (thetaTowerField modTwoS n) := by
  have hint : ∀ u ∈ thetaTowerGens modTwoS n, IsIntegral (RatFunc (ZMod 2)) u := by
    intro u hu
    have h := thetaTowerField_gens_mem_S n
      (algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).toSubfield
      (fun r ↦ IntermediateField.algebraMap_mem _ r)
      (fun u g' c' _ hg' hc' _ h ↦ mem_algebraicClosure_iff'.mpr
        (modTwo_root_isIntegral (mem_algebraicClosure_iff'.mp hg')
          (mem_algebraicClosure_iff'.mp hc') h)) u hu
    exact mem_algebraicClosure_iff'.mp h
  have : Finite (thetaTowerGens modTwoS n) := (thetaTowerField_gens_finite modTwoS n).to_subtype
  exact IntermediateField.finiteDimensional_adjoin hint

/-- **Degree lower bound** for the twisted tower (`thetaTower_artinSchreier` with `c = β⁴` and the
fourth powers of the generators). -/
theorem thetaTower_finrank_ge4 (n : ℕ) :
    2 ^ n ≤ Module.finrank (RatFunc (ZMod 2)) (thetaTowerField4 modTwoS n) := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have h4 : ∀ x y : LaurentSeries (ZMod 2), (x + y) ^ 4 = x ^ 4 + y ^ 4 := fun x y ↦ by
    linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) * h2
  have hS0 := modTwo_S_spec.2.1
  have hone : ∀ m : ℕ, (1 : ℕ) ∈ thetaTowerOdd m := fun m ↦
    (thetaTowerField_mem_odd m 1).mpr ⟨Nat.one_lt_two_pow (by omega), odd_one⟩
  have hrec : ∀ m, (thetaTowerGen (m + 2) ^ 4) ^ 2 + thetaTowerGen (m + 1) ^ 4 *
      thetaTowerGen (m + 2) ^ 4 = algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))
        (modTwoBeta ^ 4) ^ (4 ^ m) * (thetaTowerGen (m + 1) ^ 4 + thetaTowerGen m ^ 4) ^ 2 := by
    intro m
    calc (thetaTowerGen (m + 2) ^ 4) ^ 2 + thetaTowerGen (m + 1) ^ 4 * thetaTowerGen (m + 2) ^ 4
        = (thetaTowerGen (m + 2) ^ 2 + thetaTowerGen (m + 1) * thetaTowerGen (m + 2)) ^ 4 := by
          rw [h4]
          ring
      _ = (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) modTwoBeta ^ (4 ^ m) *
            (thetaTowerGen (m + 1) + thetaTowerGen m) ^ 2) ^ 4 := by rw [thetaTower_gen_rec m]
      _ = _ := by
          rw [← h4, map_pow]
          ring
  have hb : ∀ m, thetaTowerGen (m + 1) ^ 4 ≠ 0 := by
    intro m
    rw [thetaTowerField_gen_succ]
    have h := thetaTowerField_U_ne_zero modTwoS hS0 thetaTowerField_S_ne_zero m 1 (hone m)
    rw [Nat.cast_one] at h
    exact pow_ne_zero 4 h
  have h1 : thetaTowerGen 1 ^ 4 = 1 := by
    have h := thetaTowerField_U_zero modTwoS hS0
    rw [Nat.cast_one] at h
    rw [thetaTowerField_gen_succ, h, one_pow]
  have has := thetaTower_artinSchreier (K := RatFunc (ZMod 2)) (Ω := LaurentSeries (ZMod 2))
    (modTwoBeta ^ 4) modTwo_beta4_not_wp (fun i ↦ thetaTowerGen i ^ 4)
    (by rw [show thetaTowerGen 0 = 0 from rfl]; exact zero_pow (by norm_num)) h1 hrec hb n
  have hle : IntermediateField.adjoin (RatFunc (ZMod 2))
      ((fun i ↦ thetaTowerGen i ^ 4) '' Set.Iic (n + 1)) ≤ thetaTowerField4 modTwoS n := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    rcases i with _ | i
    · show thetaTowerGen 0 ^ 4 ∈ thetaTowerField4 modTwoS n
      rw [show thetaTowerGen 0 = 0 from rfl, zero_pow (by norm_num)]
      exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ ⟨thetaTowerU modTwoS i 1,
        ⟨i, by have := Set.mem_Iic.mp hi; omega, 1, hone i, by rw [Nat.cast_one]⟩, ?_⟩
      show thetaTowerU modTwoS i 1 ^ 4 = thetaTowerGen (i + 1) ^ 4
      rw [thetaTowerField_gen_succ]
  have hfd := thetaTower_finiteDimensional n
  have hfd4 : FiniteDimensional (RatFunc (ZMod 2)) (thetaTowerField4 modTwoS n) :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (thetaTower_field4_le modTwoS n)).toLinearMap
      (IntermediateField.inclusion (thetaTower_field4_le modTwoS n)).injective
  have h5 := IntermediateField.finrank_le_of_le_right hle
  rw [has] at h5
  exact h5

/-- **Hasse closure**: power series in a theta field have all their Hasse derivatives in it
(`{f : all ∂^{[j]} f ∈ L}` is closed under ring operations and quotients, contains `z`, and
contains every root `T` of `T² + gT + c = 0`, `g ≠ 0`, whose coefficients it contains). -/
theorem thetaTower_hasse_closed (n : ℕ) (f : (ZMod 2)⟦X⟧)
    (hf : (f : LaurentSeries (ZMod 2)) ∈ thetaTowerField modTwoS n) (j : ℕ) :
    ((hasseObsDeriv j f : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∈ thetaTowerField modTwoS n :=
  modTwo_hasse_closed_of_gens (thetaTowerGens modTwoS n)
    (thetaTowerField_gens_mem_S n _ (modTwo_algebraMap_mem_hasseSubfield _)
      (fun _ _ _ hu hg' hc' hg0 h ↦ modTwo_root_mem_hasseSubfield _ hu hg' hc' hg0 h)) f hf j

/-- **Square-root closure**: `a² ∈ L ⟹ a ∈ L` for `a ∈ Ω` (`L = L² + zL²` propagates through the
quadratic tower; `z` is not a square in `Ω`). -/
theorem thetaTower_sqrt_closed (n : ℕ) (a : LaurentSeries (ZMod 2))
    (ha : a ^ 2 ∈ thetaTowerField modTwoS n) : a ∈ thetaTowerField modTwoS n :=
  modTwo_sqrt_closed_of_gens (thetaTowerGens modTwoS n)
    (thetaTowerField_gens_mem_S n _ (modTwo_algebraMap_mem_sqSubfield _)
      (fun _ _ _ hu hg' hc' hg0 h ↦ modTwo_root_mem_sqSubfield _ hu hg' hc' hg0 h)) a ha

end Ising3D
