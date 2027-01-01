import Ising.PaperI.Arithmetic.Ramification.Theta
import Ising.PaperI.Arithmetic.Ramification.RelBaseEis
import Ising.PaperI.Arithmetic.Ramification.RelBaseRoot

/-!
# `L_d/K_d` at infinity and the transitivity of the different (proof of `lem:diff`)

The proof of Lemma `lem:diff` (tex l.1928-1949) compares `K_d/𝔽₂(x)`, `𝔽₂(y)/𝔽₂(x)`
(`x = b(y) = y(1+y)³`) and `L_d = 𝔽₂(y)K_d`. All four fields are realised inside
`Ω = 𝔽₂((x))` as `IntermediateField 𝔽 Ω` (`𝔽 = 𝔽₂(x)`): `y = combRD_yx` is the compositional
inverse of `b` (a power series in `x`), `𝔽₂(y) = combRD_Fyx = 𝔽₂(x)(y)`, and
`L_d = combRD_Ldx n = K_d(y)` ("using the formal branches", l.1727). The place `y = ∞` of
`𝔽₂(y)` is the unique place above `x = ∞`, so every object is "integral closure of `O_∞`".
The library's model of `L_d` over `𝔽₂(y)` is `artTower_Ly n ≤ 𝔽₂((y))`; the bridge
`combRD_deltaTilde_bridge` identifies the two different exponents `δ̃_d`.

Displayed facts of the proof (global form of the local statements at `t = 1/y`, `w = 1/x`):
* `combRD_Fyx_infty`, `combRD_Fyx_delta` (l.1934): `e(𝔽₂(y)/𝔽₂(x)) = 4` at infinity (one
  place) and `δ = v_t(Q_T(t)) = 4`, `Q(T) = T⁴ - w(1+T)³`; `combRD_Fyx_intBasis` (l.1932): the
  ring at infinity is `O_∞ ⊕ O_∞ t ⊕ O_∞ t² ⊕ O_∞ t³` (Eisenstein);
* `combRD_Ldx_infty` (l.1936): one place of `L_d` above `x = ∞`, `e = 4d` (`v_{L_d}(w) = 4d`);
* `combRD_rel_e` (l.1936): `e(L_d/K_d) = 4`;
* `combRD_rel_delta_le` (l.1937): `δ(L_d/K_d) ≤ v_{L_d}(Q_T(t)) = 4d`;
* `combRD_deltaInf_trans` (l.1939-1943, Stichtenoth Cor. 3.4.12): transitivity;
* `combRD_deltaTilde_le` (l.1943-1947): `δ̃_d ≤ 4δ_d ≤ 2d² + 2d - 4` — complete glue;
* `combRD_slope` (l.1948): `(δ̃_d + 1 - d)/d ≤ 2d + 1 - 3/d ≤ 2d + 1` — complete glue.

Routes. `Fyx_*`: `t = 1/y` satisfies the Eisenstein polynomial `Q` over `O_∞`
(`Polynomial.IsEisensteinAt`; Mathlib's
`mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt` gives `B_∞ = O_∞[t]`), so
`conductor = ⊤` and `𝔇 = (Q'(t)) = (w(1+t)²)` with `v_t = 4`
(`conductor_mul_differentIdeal`). `Ldx_infty`: `combRD_Kx_infty` and `combRD_Fyx_infty` with
`e(L/𝔽₂(x)) = e(L/𝔽₂(y)) e(𝔽₂(y)/𝔽₂(x)) = d·4` (`Ideal.ramificationIdx_tower`) and
`[L_d : 𝔽₂(x)] = 4d` (`combR_Kd_inter_y`, Galois base change). `rel_e`: tower formula.
`rel_delta_le`: `t` is integral over `B_∞(K_d)` with minimal polynomial `Q` (degree
`[L_d : K_d] = 4`) and `L_d = K_d(t)`, so `Q'(t) ∈ 𝔇` (`aeval_derivative_mem_differentIdeal`)
and `v(Q'(t)) = v(w) = 4d`. `trans`: `differentIdeal_eq_differentIdeal_mul_differentIdeal`
with the identification of `B_∞(L)` with `combRD_BinfRel K L` (both integral closures of `O_∞`
in `L`). Bridge: substitution `x ↦ b(y)` is a field isomorphism `𝔽₂((x)) ≅ 𝔽₂((y))` carrying
`combRD_yx ↦ y`, `combRD_Ldx n` onto `artTower_Ly n` (`combR_Kd_y`, `artTowerC4I_mem_Ly`),
and differents are invariant under isomorphisms of the data.
Size: L (900-1400 lines; the bridge and the instances dominate). Risk: medium-high (bridge).

Proofs in this file (first half of the stage). `combRD_yx_spec` from Mathlib's
`PowerSeries.subst_substInvOfIsUnit_right`. The statements about `𝔽₂(y)` are instances of the
generic results of `CombRDRelBaseEis.lean` for `F = 𝔽₂(y)` and `t = 1/y`
(`t⁴ = w(1+t)³`, `[F : 𝔽] ≤ 4`): `Q` Eisenstein at `w`, `B_∞ = O_∞[t]` (discriminant and
`mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt`), `(t)` maximal and the only place,
`𝔪_∞ B_∞ = (t)⁴`, `𝔇 = (Q'(t)) = (t)⁴` (`conductor_mul_differentIdeal`). `[L_d : K_d] = 4` comes
from `CombRDRelBaseRoot.lean`: in `𝔽₂((x))` the quartic `T⁴ + T³ + T² + T + x` has the single
root `y`, so it stays irreducible over every normal `K ⊆ 𝔽₂((x))` (here `K_d`, Galois).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

open IsDedekindDomain PowerSeries

/-- `y` as a power series in `x`: the compositional inverse of `b(y) = y(1+y)³`. -/
def combRD_yser : PowerSeries (ZMod 2) :=
  if h : IsUnit (coeff 1 (X * (1 + X) ^ 3 : PowerSeries (ZMod 2))) then
    (X * (1 + X) ^ 3 : PowerSeries (ZMod 2)).substInvOfIsUnit h else X

/-- `y ∈ 𝔽₂((x))`, the formal branch of `y` with `y(1+y)³ = x` and `y = x + O(x²)`. -/
def combRD_yx : Ω := HahnSeries.ofPowerSeries ℤ (ZMod 2) combRD_yser

/-- `𝔽₂(y) = 𝔽₂(x)(y)` inside `𝔽₂((x))`. -/
def combRD_Fyx : IntermediateField 𝔽 Ω := IntermediateField.adjoin 𝔽 {combRD_yx}

/-- `L_d = 𝔽₂(y) K_d` inside `𝔽₂((x))` (l.1727), `d = 2ⁿ`. -/
def combRD_Ldx (n : ℕ) : IntermediateField 𝔽 Ω :=
  IntermediateField.adjoin 𝔽 (insert combRD_yx (thetaTowerGens combI2_q0 n))

/-- `x = b(y) = y(1+y)³` for the branch `combRD_yx`. -/
theorem combRD_yx_spec : combRD_yx * (1 + combRD_yx) ^ 3 = algebraMap 𝔽 Ω RatFunc.X := by
  have hc : constantCoeff (X * (1 + X) ^ 3 : PowerSeries (ZMod 2)) = 0 := by simp
  have hu : IsUnit (coeff 1 (X * (1 + X) ^ 3 : PowerSeries (ZMod 2))) := by
    rw [coeff_succ_X_mul]
    simp
  have hs := HasSubst.substInvOfIsUnit (X * (1 + X) ^ 3 : PowerSeries (ZMod 2)) hu
  have h := subst_substInvOfIsUnit_right (X * (1 + X) ^ 3 : PowerSeries (ZMod 2)) hc hu
  rw [← coe_substAlgHom hs] at h
  simp only [map_mul, map_pow, map_add, map_one, substAlgHom_X] at h
  have hser : combRD_yser * (1 + combRD_yser) ^ 3 = X := by
    unfold combRD_yser
    simp only [hu, ↓reduceDIte]
    exact h
  have e := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod 2)) hser
  rw [map_mul, map_pow, map_add, map_one, HahnSeries.ofPowerSeries_X] at e
  rw [combRD_yx, e, RatFunc.coe_X]

/-- `y ≠ 0` and `1 + y ≠ 0` (because `y(1+y)³ = x ≠ 0`). -/
theorem combRD_relBase_yx_ne_zero : combRD_yx ≠ 0 ∧ 1 + combRD_yx ≠ 0 := by
  have h := combRD_yx_spec
  have hx := combRD_relBase_x_ne_zero
  constructor
  · intro h0
    rw [h0, zero_mul] at h
    exact hx h.symm
  · intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at h
    exact hx h.symm

/-- `y ∈ 𝔽₂(y)`. -/
theorem combRD_relBase_yx_mem : combRD_yx ∈ combRD_Fyx :=
  IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)

/-- The uniformiser `t = 1/y` of `𝔽₂(y)` at `y = ∞`. -/
def combRD_relBase_t : ↥combRD_Fyx := ⟨combRD_yx⁻¹, inv_mem combRD_relBase_yx_mem⟩

/-- `t⁴ = w(1+t)³` with `w = 1/x` (from `y(1+y)³ = x`). -/
theorem combRD_relBase_t_spec : combRD_relBase_t ^ 4 =
    algebraMap 𝔽 ↥combRD_Fyx RatFunc.X⁻¹ * (1 + combRD_relBase_t) ^ 3 := by
  apply Subtype.ext
  obtain ⟨hy0, hy1⟩ := combRD_relBase_yx_ne_zero
  change combRD_yx⁻¹ ^ 4 = algebraMap 𝔽 Ω RatFunc.X⁻¹ * (1 + combRD_yx⁻¹) ^ 3
  rw [map_inv₀, ← combRD_yx_spec]
  field_simp
  ring

/-- `[𝔽₂(y) : 𝔽₂(x)] ≤ 4`: `y` is a root of `T⁴ + T³ + T² + T + x`. -/
theorem combRD_relBase_Fyx_finrank_le : Module.finrank 𝔽 ↥combRD_Fyx ≤ 4 := by
  have hint := combRD_relBase_isIntegral_y combRD_yx_spec
  unfold combRD_Fyx
  rw [IntermediateField.adjoin.finrank hint, ← combRD_relBase_quartic_natDegree]
  exact Polynomial.natDegree_le_of_dvd
    (minpoly.dvd 𝔽 _ (combRD_relBase_aeval_quartic combRD_yx_spec))
    combRD_relBase_quartic_monic.ne_zero

/-- `𝔽₂(y)` is finite over `𝔽₂(x)`. -/
theorem combRD_relBase_Fyx_fd : FiniteDimensional 𝔽 ↥combRD_Fyx :=
  IntermediateField.adjoin.finiteDimensional (combRD_relBase_isIntegral_y combRD_yx_spec)

/-- `K_d ≤ L_d`. -/
theorem combRD_Kx_le_Ldx (n : ℕ) : thetaTowerField combI2_q0 n ≤ combRD_Ldx n :=
  IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)

/-- `𝔽₂(y) ≤ L_d`. -/
theorem combRD_Fyx_le_Ldx (n : ℕ) : combRD_Fyx ≤ combRD_Ldx n :=
  IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

/-- `[𝔽₂(y) : 𝔽₂(x)] = 4`. -/
theorem combRD_Fyx_finrank : Module.finrank 𝔽 ↥combRD_Fyx = 4 := by
  have := combRD_relBase_Fyx_fd
  exact combRD_relBase_finrank combRD_relBase_t_spec combRD_relBase_Fyx_finrank_le

/-- `[𝔽₂(x)(y) : 𝔽₂(x)] = 4`, as the degree of the minimal polynomial of `y`. -/
theorem combRD_relBase_minpoly_y_natDegree : (minpoly 𝔽 combRD_yx).natDegree = 4 := by
  rw [← IntermediateField.adjoin.finrank (combRD_relBase_isIntegral_y combRD_yx_spec)]
  exact combRD_Fyx_finrank

/-- `L_d = K(y, u_{l,r})` as an extension of any intermediate field `K ≤ L_d`. -/
theorem combRD_relBase_ext_eq {n : ℕ} {K : IntermediateField 𝔽 Ω} (h : K ≤ combRD_Ldx n) :
    IntermediateField.extendScalars h =
      IntermediateField.adjoin K (insert combRD_yx (thetaTowerGens combI2_q0 n)) :=
  IntermediateField.extendScalars_adjoin h

/-- `L_d = K_d(y)` as an extension of `K_d`. -/
theorem combRD_relBase_LK_eq (n : ℕ) : IntermediateField.extendScalars (combRD_Kx_le_Ldx n) =
    IntermediateField.adjoin ↥(thetaTowerField combI2_q0 n) {combRD_yx} := by
  rw [combRD_relBase_ext_eq]
  refine le_antisymm ?_ (IntermediateField.adjoin.mono _ _ _
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
  rw [IntermediateField.adjoin_le_iff]
  intro g hg
  rcases hg with rfl | hg
  · exact IntermediateField.subset_adjoin _ _ rfl
  · exact (IntermediateField.adjoin _ {combRD_yx}).algebraMap_mem
      (⟨g, IntermediateField.subset_adjoin _ _ hg⟩ : ↥(thetaTowerField combI2_q0 n))

/-- `[L_d : K_d] = 4`: the quartic stays irreducible over the Galois field `K_d ⊆ 𝔽₂((x))`. -/
theorem combRD_relBase_LK_finrank (n : ℕ) : Module.finrank ↥(thetaTowerField combI2_q0 n)
    ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)) = 4 := by
  have : Normal 𝔽 ↥(thetaTowerField combI2_q0 n) := (combR_Kx_galois n).1.to_normal
  rw [combRD_relBase_LK_eq, IntermediateField.adjoin.finrank
    (combRD_relBase_isIntegral_y combRD_yx_spec).tower_top]
  exact combRD_relBase_minpoly_normal combRD_yx_spec combRD_relBase_minpoly_y_natDegree _

/-- `𝔽₂(y)/𝔽₂(x)` is separable (`t = 1/y` has the separable minimal polynomial `Q`). -/
theorem combRD_relBase_Fyx_isSeparable : Algebra.IsSeparable 𝔽 ↥combRD_Fyx := by
  have := combRD_relBase_Fyx_fd
  exact combRD_relBase_isSeparable combRD_relBase_t_spec combRD_relBase_Fyx_finrank_le

/-- The generators `y` and `u_{l,r}` of `L_d` are separable over `𝔽₂(x)`. -/
theorem combRD_relBase_gens_isSeparable (n : ℕ) :
    ∀ z ∈ insert combRD_yx (thetaTowerGens combI2_q0 n), IsSeparable 𝔽 z := by
  have := combRD_relBase_Fyx_isSeparable
  intro z hz
  rcases hz with rfl | hz
  · exact IntermediateField.isSeparable_of_mem_isSeparable 𝔽 Ω combRD_relBase_yx_mem
  · exact IntermediateField.isSeparable_of_mem_isSeparable 𝔽 Ω
      (L := thetaTowerField combI2_q0 n) (IntermediateField.subset_adjoin _ _ hz)

/-- `[L_d : 𝔽₂(x)] = 4d` (l.1740: `[L_d : 𝔽₂(y)] = d`). -/
theorem combRD_Ldx_finrank (n : ℕ) : Module.finrank 𝔽 ↥(combRD_Ldx n) = 4 * 2 ^ n := by
  have e : Module.finrank 𝔽 ↥(combRD_Ldx n) =
      Module.finrank 𝔽 ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)) := rfl
  rw [e, ← Module.finrank_mul_finrank 𝔽 ↥(thetaTowerField combI2_q0 n)
    ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)), combR_Kx_finrank,
    combRD_relBase_LK_finrank, mul_comm]

/-- `L_d/𝔽₂(x)` is separable. -/
theorem combRD_Ldx_isSeparable (n : ℕ) : Algebra.IsSeparable 𝔽 ↥(combRD_Ldx n) :=
  (IntermediateField.isSeparable_adjoin_iff_isSeparable 𝔽 Ω).mpr
    (combRD_relBase_gens_isSeparable n)

/-- `𝔽₂(y)/𝔽₂(x)` is separable. -/
theorem combRD_Fyx_isSeparable : Algebra.IsSeparable 𝔽 ↥combRD_Fyx :=
  combRD_relBase_Fyx_isSeparable

/-- Instance form of `combRD_Fyx_finrank`. -/
instance combRD_Fyx_fd : FiniteDimensional 𝔽 ↥combRD_Fyx :=
  FiniteDimensional.of_finrank_pos (by rw [combRD_Fyx_finrank]; norm_num)

/-- Instance form of `combRD_Fyx_isSeparable`. -/
instance combRD_Fyx_sep : Algebra.IsSeparable 𝔽 ↥combRD_Fyx := combRD_Fyx_isSeparable

/-- Instance form of `combRD_Ldx_finrank`. -/
instance combRD_Ldx_fd (n : ℕ) : FiniteDimensional 𝔽 ↥(combRD_Ldx n) :=
  FiniteDimensional.of_finrank_pos (by rw [combRD_Ldx_finrank]; positivity)

/-- Instance form of `combRD_Ldx_isSeparable`. -/
instance combRD_Ldx_sep (n : ℕ) : Algebra.IsSeparable 𝔽 ↥(combRD_Ldx n) :=
  combRD_Ldx_isSeparable n

/-- `L_d/K_d` is finite. -/
instance combRD_LK_fd (n : ℕ) : FiniteDimensional ↥(thetaTowerField combI2_q0 n)
    ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)) :=
  FiniteDimensional.of_finrank_pos (by rw [combRD_relBase_LK_finrank]; norm_num)

/-- `L_d/K_d` is separable. -/
instance combRD_LK_sep (n : ℕ) : Algebra.IsSeparable ↥(thetaTowerField combI2_q0 n)
    ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)) := by
  rw [combRD_relBase_ext_eq]
  exact (IntermediateField.isSeparable_adjoin_iff_isSeparable _ Ω).mpr fun z hz ↦
    IsSeparable.tower_top (L := ↥(thetaTowerField combI2_q0 n))
      (combRD_relBase_gens_isSeparable n z hz)

/-- `[L_d : 𝔽₂(y)] = d` (l.1740). -/
theorem combRD_relBase_LY_finrank (n : ℕ) :
    Module.finrank ↥combRD_Fyx ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)) =
      2 ^ n := by
  have e : Module.finrank 𝔽 ↥(combRD_Ldx n) =
      Module.finrank 𝔽 ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)) := rfl
  have h := Module.finrank_mul_finrank 𝔽 ↥combRD_Fyx
    ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n))
  rw [← e, combRD_Fyx_finrank, combRD_Ldx_finrank] at h
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h

/-- `L_d/𝔽₂(y)` is finite. -/
instance combRD_LY_fd (n : ℕ) :
    FiniteDimensional ↥combRD_Fyx ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)) :=
  FiniteDimensional.of_finrank_pos (by rw [combRD_relBase_LY_finrank]; positivity)

/-- `L_d/𝔽₂(y)` is separable. -/
instance combRD_LY_sep (n : ℕ) :
    Algebra.IsSeparable ↥combRD_Fyx ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)) := by
  rw [combRD_relBase_ext_eq]
  exact (IntermediateField.isSeparable_adjoin_iff_isSeparable _ Ω).mpr fun z hz ↦
    IsSeparable.tower_top (L := ↥combRD_Fyx) (combRD_relBase_gens_isSeparable n z hz)

/-- **`𝔽₂(y)/𝔽₂(x)` at infinity** (l.1934): one place above `x = ∞`, with `e = 4`. -/
theorem combRD_Fyx_infty : combRD_InftyUniqTotal ↥combRD_Fyx :=
  combRD_relBase_inftyUniqTotal combRD_relBase_t_spec combRD_relBase_Fyx_finrank_le
    (T := ⟨combRD_relBase_t, combRD_relBase_isIntegral combRD_relBase_t_spec⟩) rfl

/-- **The integral basis at infinity** (l.1932): every element of `𝔽₂(y)` integral at the place
above `x = ∞` is `a₀ + a₁ t + a₂ t² + a₃ t³` with `a_i ∈ O_∞`, `t = 1/y`. -/
theorem combRD_Fyx_intBasis (z : ↥(combRD_Binf ↥combRD_Fyx)) :
    ∃ a : Fin 4 → ↥combRD_Oinf, ((z : ↥combRD_Fyx) : Ω) =
      ∑ i : Fin 4, algebraMap 𝔽 Ω (a i) * combRD_yx⁻¹ ^ (i : ℕ) := by
  obtain ⟨a, ha⟩ :=
    combRD_relBase_intBasis combRD_relBase_t_spec combRD_relBase_Fyx_finrank_le z.2
  refine ⟨a, ?_⟩
  rw [ha]
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow]
  rfl

/-- **`δ(𝔽₂(y)/𝔽₂(x)) = v_t(Q_T(t)) = 4`** at infinity (l.1935). -/
theorem combRD_Fyx_delta : combRD_deltaInf ↥combRD_Fyx = 4 :=
  combRD_relBase_deltaInf combRD_relBase_t_spec combRD_relBase_Fyx_finrank_le
    (T := ⟨combRD_relBase_t, combRD_relBase_isIntegral combRD_relBase_t_spec⟩) rfl

end

end Ising3D
