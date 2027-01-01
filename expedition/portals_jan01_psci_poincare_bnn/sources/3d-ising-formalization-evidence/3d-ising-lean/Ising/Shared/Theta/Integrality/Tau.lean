import Ising.Shared.Theta.Integrality.Galois

/-!
# Stage C4 (integrality, part 4): the twist `y ↦ 1 + y`

The substitution `y ↦ 1 + y` exchanges `b(y) = y(1+y)³ = Δ(s̃)` and `a(y) = y³(1+y) = Δ(s̃³)`
(the `b`- and the `a`-point of the article). It extends to a ring homomorphism
`τ = artTowerC4I_tau n : L_N → F₂((y))` (`N = 2ⁿ`) sending the generators `ũ_{k,1}` of the
`b`-point to the theta ratios `û_{k,1}` of the `a`-point: both solve the generator recursion,
with `b` replaced by `a` (`artTowerC4I_seq_a`). The places of `L_N` above `y = 1` are seen
through `τ`.

* `artTowerC4I_alpha`: the automorphism `r(y) ↦ r(1 + y)` of `F₂(y)`;
* `artTowerC4I_alpha_comm`: it commutes with the Hasse derivatives (both sides are ring
  homomorphisms `F₂(y) → F₂((y))[[t]]` agreeing on `y`);
* `artTowerC4I_tau_homOn`, `artTowerC4I_tau_comm`: `τ` is a ring homomorphism on `L_N`
  commuting with the Hasse derivatives, and `τ = α` on `F₂(y)`.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## The automorphism `y ↦ 1 + y` of `F₂(y)` -/

/-- `(p ∘ (X + 1)) ∘ (X + 1) = p` in characteristic two. -/
theorem artTowerC4I_comp_comp (p : Polynomial (ZMod 2)) :
    (p.comp (Polynomial.X + 1)).comp (Polynomial.X + 1) = p := by
  have h : (Polynomial.X + 1 : Polynomial (ZMod 2)).comp (Polynomial.X + 1) = Polynomial.X := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, add_assoc]
    have h2 : (1 + 1 : Polynomial (ZMod 2)) = 0 := by
      rw [← Polynomial.C_1, ← Polynomial.C_add]
      rw [show (1 + 1 : ZMod 2) = 0 from rfl, Polynomial.C_0]
    rw [h2, add_zero]
  rw [Polynomial.comp_assoc, h, Polynomial.comp_X]

/-- `p ↦ p(X + 1)` followed by `F₂[y] → F₂(y)` is injective. -/
theorem artTowerC4I_alpha_inj :
    Function.Injective ((algebraMap (Polynomial (ZMod 2)) 𝔽).comp
      (Polynomial.compRingHom (Polynomial.X + 1))) := by
  intro p q h
  have h1 := (IsFractionRing.injective (Polynomial (ZMod 2)) 𝔽) h
  simp only [Polynomial.coe_compRingHom_apply] at h1
  rw [← artTowerC4I_comp_comp p, ← artTowerC4I_comp_comp q, h1]

/-- The automorphism `α : r(y) ↦ r(1 + y)` of `F₂(y)`. -/
noncomputable def artTowerC4I_alpha : 𝔽 →+* 𝔽 :=
  IsFractionRing.lift artTowerC4I_alpha_inj

/-- `α` on polynomials. -/
theorem artTowerC4I_alpha_poly (p : Polynomial (ZMod 2)) :
    artTowerC4I_alpha (algebraMap (Polynomial (ZMod 2)) 𝔽 p) =
      algebraMap (Polynomial (ZMod 2)) 𝔽 (p.comp (Polynomial.X + 1)) :=
  IsFractionRing.lift_algebraMap artTowerC4I_alpha_inj p

/-- `α(y) = 1 + y`. -/
theorem artTowerC4I_alpha_X : artTowerC4I_alpha RatFunc.X = 1 + RatFunc.X := by
  rw [← RatFunc.algebraMap_X, artTowerC4I_alpha_poly, Polynomial.X_comp, map_add, map_one,
    add_comm]

/-! ## The base map on `F₂(y) ⊆ F₂((y))` -/

open Classical in
/-- The map `α` on the copy of `F₂(y)` in `F₂((y))` (`0` elsewhere). -/
noncomputable def artTowerC4I_alphaL (x : Ω) : Ω :=
  if h : x ∈ (⊥ : IntermediateField 𝔽 Ω) then
    algebraMap 𝔽 Ω (artTowerC4I_alpha (IntermediateField.botEquiv 𝔽 Ω ⟨x, h⟩))
  else 0

/-- `α` on rational functions. -/
theorem artTowerC4I_alphaL_apply (r : 𝔽) :
    artTowerC4I_alphaL (algebraMap 𝔽 Ω r) = algebraMap 𝔽 Ω (artTowerC4I_alpha r) := by
  have h : algebraMap 𝔽 Ω r ∈ (⊥ : IntermediateField 𝔽 Ω) :=
    IntermediateField.algebraMap_mem _ r
  rw [artTowerC4I_alphaL]
  simp only [h, ↓reduceDIte]
  congr 2
  exact IntermediateField.botEquiv_def r

/-- `α` is a ring homomorphism on `F₂(y)`. -/
theorem artTowerC4I_alphaL_homOn : artTowerC4I_HomOn ⊥ artTowerC4I_alphaL := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← (algebraMap 𝔽 Ω).map_one, artTowerC4I_alphaL_apply, map_one, map_one]
  · intro x hx y hy
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨s, rfl⟩ := IntermediateField.mem_bot.mp hy
    rw [← map_add, artTowerC4I_alphaL_apply, artTowerC4I_alphaL_apply, artTowerC4I_alphaL_apply,
      map_add, map_add]
  · intro x hx y hy
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨s, rfl⟩ := IntermediateField.mem_bot.mp hy
    rw [← map_mul, artTowerC4I_alphaL_apply, artTowerC4I_alphaL_apply, artTowerC4I_alphaL_apply,
      map_mul, map_mul]

/-- The Taylor shift of `y`: `y(y + t) = y + t`. -/
theorem artTowerC4I_taylor_y :
    modTwoLaurentTaylor (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) =
      C (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) + X := by
  rw [← HahnSeries.ofPowerSeries_X, modTwoLaurentTaylor_coe, hasseObsTaylor_X, map_add,
    PowerSeries.map_C, PowerSeries.map_X]

/-- The ring homomorphism `r ↦ Σ_j α(D^{[j]} r) t^j` from `F₂(y)` to `F₂((y))[[t]]`. -/
noncomputable def artTowerC4I_alphaT : 𝔽 →+* PowerSeries Ω where
  toFun r := PowerSeries.mk fun j ↦ artTowerC4I_alphaL (artTowerC4I_D j (algebraMap 𝔽 Ω r))
  map_one' := by
    refine PowerSeries.ext fun j ↦ ?_
    rw [coeff_mk, map_one, artTowerC4I_D, map_one, coeff_one]
    split_ifs
    · exact artTowerC4I_alphaL_homOn.1
    · exact artTowerC4I_HomOn_zero artTowerC4I_alphaL_homOn
  map_mul' r s := by
    refine PowerSeries.ext fun j ↦ ?_
    have hb : ∀ i, artTowerC4I_D i (algebraMap 𝔽 Ω r) ∈ (⊥ : IntermediateField 𝔽 Ω) :=
      artTowerC4I_hasse_bot (IntermediateField.algebraMap_mem _ r)
    have hb' : ∀ i, artTowerC4I_D i (algebraMap 𝔽 Ω s) ∈ (⊥ : IntermediateField 𝔽 Ω) :=
      artTowerC4I_hasse_bot (IntermediateField.algebraMap_mem _ s)
    rw [coeff_mk, map_mul, artTowerC4I_D_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        coeff a (PowerSeries.mk fun j ↦ artTowerC4I_alphaL (artTowerC4I_D j (algebraMap 𝔽 Ω r))) *
        coeff b (PowerSeries.mk fun j ↦ artTowerC4I_alphaL (artTowerC4I_D j (algebraMap 𝔽 Ω s)))),
      artTowerC4I_HomOn_sum artTowerC4I_alphaL_homOn _ _ fun i _ ↦ mul_mem (hb i) (hb' _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_mk, coeff_mk, artTowerC4I_alphaL_homOn.2.2 _ (hb i) _ (hb' _)]
  map_zero' := by
    refine PowerSeries.ext fun j ↦ ?_
    rw [coeff_mk, map_zero, artTowerC4I_D]
    simp only [map_zero]
    exact artTowerC4I_HomOn_zero artTowerC4I_alphaL_homOn
  map_add' r s := by
    refine PowerSeries.ext fun j ↦ ?_
    rw [coeff_mk, map_add, map_add, artTowerC4I_D_add, artTowerC4I_alphaL_homOn.2.1 _
      (artTowerC4I_hasse_bot (IntermediateField.algebraMap_mem _ r) j) _
      (artTowerC4I_hasse_bot (IntermediateField.algebraMap_mem _ s) j), coeff_mk, coeff_mk]

/-- The coefficients of `artTowerC4I_alphaT`. -/
theorem artTowerC4I_alphaT_coeff (r : 𝔽) (j : ℕ) :
    coeff j (artTowerC4I_alphaT r) =
      artTowerC4I_alphaL (artTowerC4I_D j (algebraMap 𝔽 Ω r)) := by
  show coeff j (PowerSeries.mk fun j ↦ artTowerC4I_alphaL (artTowerC4I_D j (algebraMap 𝔽 Ω r))) = _
  rw [coeff_mk]

/-- **`α` commutes with the Hasse derivatives**: `D^{[j]}(r(1 + y)) = (D^{[j]} r)(1 + y)`. -/
theorem artTowerC4I_alpha_comm : artTowerC4I_Comm ⊥ artTowerC4I_alphaL := by
  have hext : modTwoLaurentTaylor.comp ((algebraMap 𝔽 Ω).comp artTowerC4I_alpha) =
      artTowerC4I_alphaT := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (ZMod 2))) ?_
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · rw [← ZMod.natCast_zmod_val a,
        map_natCast (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2)) a.val, map_natCast,
        map_natCast]
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        RatFunc.algebraMap_X, artTowerC4I_alpha_X, map_add, map_one, map_add, map_one,
        modTwo_algebraMap_X, artTowerC4I_taylor_y]
      refine PowerSeries.ext fun j ↦ ?_
      rw [artTowerC4I_alphaT_coeff, modTwo_algebraMap_X, artTowerC4I_D, artTowerC4I_taylor_y]
      rcases j with _ | _ | j
      · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_add,
          map_add, constantCoeff_C, constantCoeff_X, constantCoeff_one, add_zero,
          ← modTwo_algebraMap_X, artTowerC4I_alphaL_apply, artTowerC4I_alpha_X, map_add,
          map_one]
      · rw [map_add, map_add, coeff_C, coeff_X, coeff_one]
        simp only [show (0 + 1 : ℕ) ≠ 0 by omega, ↓reduceIte, zero_add]
        exact artTowerC4I_alphaL_homOn.1.symm
      · rw [map_add, map_add, coeff_C, coeff_X, coeff_one]
        simp only [show j + 1 + 1 ≠ 0 by omega, show j + 1 + 1 ≠ 1 by omega, ↓reduceIte,
          add_zero]
        exact (artTowerC4I_HomOn_zero artTowerC4I_alphaL_homOn).symm
  intro x hx j
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hx
  have h := congrArg (fun F ↦ coeff j (F r)) hext
  simp only [RingHom.comp_apply] at h
  rw [artTowerC4I_alphaL_apply, artTowerC4I_D, artTowerC4I_D, h, artTowerC4I_alphaT_coeff]
  rfl

/-! ## The `a`-point and the map `τ` -/

/-- `s̃³` has no constant term. -/
theorem artTowerC4I_s3_constantCoeff : constantCoeff (artTowerC4_s ^ 3) = 0 := by
  rw [map_pow, artTowerC4_s_constantCoeff, zero_pow (by norm_num)]

/-- `s̃³ ≠ 0`. -/
theorem artTowerC4I_s3_ne_zero : artTowerC4_s ^ 3 ≠ 0 := pow_ne_zero 3 artTowerC4_s_ne_zero

/-- `a(y) = y³(1 + y) = α(b(y))`. -/
noncomputable def artTowerC4I_a : Ω := algebraMap 𝔽 Ω (RatFunc.X ^ 3 * (1 + RatFunc.X))

/-- `α(b) = a`. -/
theorem artTowerC4I_alpha_b : artTowerC4I_alphaL artTowerC4I_b = artTowerC4I_a := by
  rw [artTowerC4I_b, artTowerC4I_alphaL_apply, artTowerC4I_a, map_mul, map_pow, map_add,
    map_one, artTowerC4I_alpha_X]
  congr 1
  have h2 : (1 + 1 : 𝔽) = 0 := by
    rw [← map_one (algebraMap (ZMod 2) 𝔽), ← map_add, show (1 + 1 : ZMod 2) = 0 from rfl,
      map_zero]
  linear_combination (4 + 10 * RatFunc.X + 9 * RatFunc.X ^ 2 + 3 * RatFunc.X ^ 3) * h2

/-- `Δ(s̃³) = a(y)`: the transport of `Δ(s³)(1+z)⁴ = z³` by `z = y/(1+y)`. -/
theorem artTowerC4I_delta_a :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8)
      (artTowerC4_s ^ 3)) = artTowerC4I_a := by
  have h := congrArg artTower_PhiL modTwoGauge_delta_cube
  have hs3 : modTwoComp (modTwoS ^ 3) artTower_Phi = artTowerC4_s ^ 3 := by
    rw [artTowerC4_s, modTwoComp, modTwoComp, ← PowerSeries.coe_substAlgHom
      (HasSubst.of_constantCoeff_zero' artTower_Phi_constantCoeff), map_pow]
  rw [map_mul, map_pow, map_add, map_one, map_pow, artTower_PhiL_X, artTower_PhiL_coe,
    artTowerC4_comp_assoc _ _ _ modTwoGauge_S_cube_constantCoeff artTower_Phi_constantCoeff,
    hs3] at h
  set D := HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8)
    (artTowerC4_s ^ 3))
  have hX : (RatFunc.X : 𝔽) ≠ 0 := RatFunc.X_ne_zero
  have h1 : (1 + RatFunc.X : 𝔽) ≠ 0 := by
    intro h1
    have := congrArg (algebraMap 𝔽 Ω) h1
    rw [map_add, map_one, modTwo_algebraMap_X, map_zero] at this
    exact modTwoJets_one_add_ne_zero this
  have h2 : (1 + 1 : 𝔽) = 0 := by
    rw [← map_one (algebraMap (ZMod 2) 𝔽), ← map_add, show (1 + 1 : ZMod 2) = 0 from rfl,
      map_zero]
  have e1 : (1 : 𝔽) + RatFunc.X * (1 + RatFunc.X)⁻¹ = (1 + RatFunc.X)⁻¹ := by
    field_simp
    linear_combination RatFunc.X * h2
  have e2 : (1 + algebraMap 𝔽 Ω (RatFunc.X * (1 + RatFunc.X)⁻¹)) =
      algebraMap 𝔽 Ω ((1 + RatFunc.X)⁻¹) := by
    rw [← map_one (algebraMap 𝔽 Ω), ← map_add, e1]
  rw [e2] at h
  have h' : D * algebraMap 𝔽 Ω ((1 + RatFunc.X)⁻¹ ^ 4) =
      algebraMap 𝔽 Ω ((RatFunc.X * (1 + RatFunc.X)⁻¹) ^ 3) := by
    rw [map_pow, map_pow]
    exact h
  have hu : algebraMap 𝔽 Ω ((1 + RatFunc.X)⁻¹ ^ 4) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 4 (inv_ne_zero h1))
  rw [artTowerC4I_a]
  calc D = D * algebraMap 𝔽 Ω ((1 + RatFunc.X)⁻¹ ^ 4) /
        algebraMap 𝔽 Ω ((1 + RatFunc.X)⁻¹ ^ 4) := (mul_div_cancel_right₀ D hu).symm
    _ = algebraMap 𝔽 Ω ((RatFunc.X * (1 + RatFunc.X)⁻¹) ^ 3 / (1 + RatFunc.X)⁻¹ ^ 4) := by
      rw [h', map_div₀]
    _ = _ := by
      congr 1
      field_simp

/-- The sequence of the `a`-point generators `û_{k,1}` is admissible over `α`. -/
theorem artTowerC4I_seq_a :
    artTowerC4I_Seq artTowerC4I_alphaL (artTowerC4I_seq (artTowerC4_s ^ 3) 1) where
  base := artTowerC4I_alphaL_homOn
  zero := rfl
  one := artTowerC4I_U_zero _ artTowerC4I_s3_constantCoeff odd_one
  ne k := artTower_U_ne_zero _ artTowerC4I_s3_constantCoeff artTowerC4I_s3_ne_zero k odd_one
  recur k := by
    have h := artTowerC4I_seq_recur _ artTowerC4I_s3_constantCoeff odd_one k
    rwa [artTowerC4I_delta_a, ← artTowerC4I_alpha_b] at h

/-- The map `τ : L_N → F₂((y))` extending `α`, with `τ(ũ_{k,1}) = û_{k,1}`. -/
noncomputable def artTowerC4I_tau (n : ℕ) : Ω → Ω :=
  artTowerC4I_emb artTowerC4I_alphaL (artTowerC4I_seq (artTowerC4_s ^ 3) 1) n

/-- `τ` is a ring homomorphism on `L_N`. -/
theorem artTowerC4I_tau_homOn (n : ℕ) : artTowerC4I_HomOn (artTower_Ly n) (artTowerC4I_tau n) :=
  (artTowerC4I_emb_spec artTowerC4I_seq_a n).1

/-- `τ = α` on `F₂(y)`. -/
theorem artTowerC4I_tau_bot (n : ℕ) (r : 𝔽) :
    artTowerC4I_tau n (algebraMap 𝔽 Ω r) = algebraMap 𝔽 Ω (artTowerC4I_alpha r) := by
  rw [artTowerC4I_tau, (artTowerC4I_emb_spec artTowerC4I_seq_a n).2.1 _
    (IntermediateField.algebraMap_mem _ r), artTowerC4I_alphaL_apply]

/-- `τ` commutes with the Hasse derivatives on `L_N`. -/
theorem artTowerC4I_tau_comm (n : ℕ) : artTowerC4I_Comm (artTower_Ly n) (artTowerC4I_tau n) :=
  artTowerC4I_emb_comm artTowerC4I_seq_a artTowerC4I_alpha_comm n

end Ising3D
