import Ising.PaperI.Isotropic.Independence.Phi

/-!
# The last involution of the tower `L_N` in the coordinate `y`

Proof of the basis assertion of the proposition on the derivative fields of the reduced Ising
unit (combined manuscript `ising_obstructions_combined.tex`, the displays before and at
`eq:invol`), in `Ω = F₂⸨y⸩` over `𝔽 = F₂(y)`, with `U(y) = 𝔍(y/(1+y))⁷` (`artTower_Uy`),
`L_N = F₂(y)(a_j(U) : j < N)` (`artTower_Ly n`, `N = 2ⁿ`) and `S_j = [y(1+y)]^j a_j(U)`
(`artTower_S`).

* `combQI_sigmaY m` is the last involution `σ_N` of `L_N/L_{N/2}`, `N = 2^{m+1}`, obtained by
  transporting the last involution `artTower_sigma m` of the theta tower in the coordinate `z`
  along the substitution automorphism `Φ(f) = f(y/(1+y))` (`artTower_PhiL`; recall
  `x ∈ L_N ⟺ Φ(x) ∈ thetaTowerField modTwoS n`, `artTowerC3_mem_Ly`). It maps `L_N` to itself,
  is additive and multiplicative there, is an involution, and fixes `L_{N/2}` pointwise
  (`combQI_sigmaY_mem`, `_add`, `_mul`, `_invol`, `_fix`); `combQI_sigmaYEquiv m` is the
  corresponding `F₂(y)`-algebra automorphism of `L_N`, and `combQI_sigmaY_ne` shows that it is
  not the identity (so it is the generator of `Gal(L_N/L_{N/2})`, a group of order two).
* `combQI_sigmaY_cleared_jet`: for `j < N`, with `A = (1+y)^{-N/2}`,
  `σ_N(y^j a_j(U)) = y^j a_j(U) + 1_{j ≥ N/2} A y^{j-N/2} a_{j-N/2}(U)`;
  `combQI_sigmaY_series` is the same statement for the generating series
  `ℛ_U(v) = U(y(1+v))/U(y) = Σ_j y^j a_j(U) v^j`: `σ_N ℛ_U ≡ (1 + A v^{N/2}) ℛ_U (mod v^N)`.
* `combQI_sigmaY_S` (`eq:invol`): `σ_N S_j = S_j` for `j < N/2` and `σ_N S_j = S_j + S_{j-N/2}`
  for `N/2 ≤ j < N`.

The manuscript derives the formula for `y^j a_j(U)` from the gauge relation in `y`; here it is
obtained from the `z`-coordinate formula `artTower_sigma_jet`
(`σ a_j(𝔍⁷) = a_j(𝔍⁷) + [M ≤ j] z^{-M} a_{j-M}(𝔍⁷)`, `M = N/2`) and the binomial chain rule
`combQI_PhiL_jet_comp_phi_binomial`, by Lucas' congruences
`binom(j-1, l+M-1) ≡ binom(j-M-1, l-1)` and `binom(j-1, M-1) ≡ 0 (mod 2)` for `M < j < 2M`.
This transport is stated for an arbitrary unit `f` whose jets satisfy the `z`-coordinate formula
(`combQI_sigma_PhiL_jet_comp`, `combQI_sigmaY_jet_comp`, `combQI_sigmaY_cleared_jet_comp`,
`combQI_sigmaY_series_comp`); `CombQIInvolB.lean` applies it to `Y = Θ(s)`.
-/

open PowerSeries

set_option autoImplicit false

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝐲" => HahnSeries.single (1 : ℤ) (1 : ZMod 2)

/-! ## The involution -/

/-- **The last involution `σ_N` of `L_N/L_{N/2}` in the coordinate `y`** (`N = 2^{m+1}`):
`σ_N = Φ ∘ σ ∘ Φ`, where `σ = artTower_sigma m` is the last involution of the theta tower in the
coordinate `z` (extended by the identity outside its field) and `Φ(f) = f(y/(1+y))`. -/
noncomputable def combQI_sigmaY (m : ℕ) (x : Ω) : Ω :=
  artTower_PhiL (artTower_ext (artTower_sigma m) (artTower_PhiL x))

/-- `σ_N` maps `L_N` to itself (`N = 2^{m+1}`). -/
theorem combQI_sigmaY_mem (m : ℕ) {x : Ω} (hx : x ∈ artTower_Ly (m + 1)) :
    combQI_sigmaY m x ∈ artTower_Ly (m + 1) := by
  rw [artTowerC3_mem_Ly, combQI_sigmaY, artTower_PhiL_invol]
  exact artTower_ext_mem _ ((artTowerC3_mem_Ly _ _).mp hx)

/-- `σ_N` is additive on `L_N`. -/
theorem combQI_sigmaY_add (m : ℕ) {x x' : Ω} (hx : x ∈ artTower_Ly (m + 1))
    (hx' : x' ∈ artTower_Ly (m + 1)) :
    combQI_sigmaY m (x + x') = combQI_sigmaY m x + combQI_sigmaY m x' := by
  rw [combQI_sigmaY, map_add, artTower_ext_add _ ((artTowerC3_mem_Ly _ _).mp hx)
    ((artTowerC3_mem_Ly _ _).mp hx'), map_add]
  rfl

/-- `σ_N` is multiplicative on `L_N`. -/
theorem combQI_sigmaY_mul (m : ℕ) {x x' : Ω} (hx : x ∈ artTower_Ly (m + 1))
    (hx' : x' ∈ artTower_Ly (m + 1)) :
    combQI_sigmaY m (x * x') = combQI_sigmaY m x * combQI_sigmaY m x' := by
  rw [combQI_sigmaY, map_mul, artTower_ext_mul _ ((artTowerC3_mem_Ly _ _).mp hx)
    ((artTowerC3_mem_Ly _ _).mp hx'), map_mul]
  rfl

/-- `σ_N` fixes `L_{N/2}` pointwise. -/
theorem combQI_sigmaY_fix (m : ℕ) {x : Ω} (hx : x ∈ artTower_Ly m) : combQI_sigmaY m x = x := by
  rw [combQI_sigmaY, artTower_sigma_ext_fix m ((artTowerC3_mem_Ly _ _).mp hx),
    artTower_PhiL_invol]

/-- `σ_N` fixes `F₂(y)`. -/
theorem combQI_sigmaY_algebraMap (m : ℕ) (r : 𝔽) :
    combQI_sigmaY m (algebraMap 𝔽 Ω r) = algebraMap 𝔽 Ω r :=
  combQI_sigmaY_fix m (IntermediateField.algebraMap_mem _ r)

/-- The extended last involution of the theta tower is an involution on its field. -/
theorem combQI_ext_sigma_invol (m : ℕ) {z : Ω} (hz : z ∈ thetaTowerField modTwoS (m + 1)) :
    artTower_ext (artTower_sigma m) (artTower_ext (artTower_sigma m) z) = z := by
  rw [artTower_ext_apply _ hz, artTower_ext_apply _ (artTower_sigma m ⟨z, hz⟩).2]
  exact congrArg Subtype.val (artTower_sigmaFun_invol m ⟨z, hz⟩)

/-- `σ_N` is an involution of `L_N`. -/
theorem combQI_sigmaY_invol (m : ℕ) {x : Ω} (hx : x ∈ artTower_Ly (m + 1)) :
    combQI_sigmaY m (combQI_sigmaY m x) = x := by
  rw [combQI_sigmaY, combQI_sigmaY, artTower_PhiL_invol,
    combQI_ext_sigma_invol m ((artTowerC3_mem_Ly _ _).mp hx), artTower_PhiL_invol]

/-- Outside `L_N` the map `σ_N` is the identity (as `artTower_ext`). -/
theorem combQI_sigmaY_of_not_mem (m : ℕ) {x : Ω} (hx : x ∉ artTower_Ly (m + 1)) :
    combQI_sigmaY m x = x := by
  have h : artTower_PhiL x ∉ thetaTowerField modTwoS (m + 1) := fun h ↦
    hx ((artTowerC3_mem_Ly _ _).mpr h)
  rw [combQI_sigmaY]
  simp only [artTower_ext, h, ↓reduceDIte]
  exact artTower_PhiL_invol x

/-- **The last involution as an automorphism**: `σ_N` as an `F₂(y)`-algebra automorphism of
`L_N`, `N = 2^{m+1}`. -/
noncomputable def combQI_sigmaYEquiv (m : ℕ) : artTower_Ly (m + 1) ≃ₐ[𝔽] artTower_Ly (m + 1) where
  toFun x := ⟨combQI_sigmaY m x, combQI_sigmaY_mem m x.2⟩
  invFun x := ⟨combQI_sigmaY m x, combQI_sigmaY_mem m x.2⟩
  left_inv x := Subtype.ext (combQI_sigmaY_invol m x.2)
  right_inv x := Subtype.ext (combQI_sigmaY_invol m x.2)
  map_mul' x x' := Subtype.ext (combQI_sigmaY_mul m x.2 x'.2)
  map_add' x x' := Subtype.ext (combQI_sigmaY_add m x.2 x'.2)
  map_smul' r x := by
    apply Subtype.ext
    show combQI_sigmaY m (r • (x : Ω)) = r • combQI_sigmaY m x
    rw [Algebra.smul_def, Algebra.smul_def,
      combQI_sigmaY_mul m (IntermediateField.algebraMap_mem _ r) x.2, combQI_sigmaY_algebraMap]

/-- The automorphism `combQI_sigmaYEquiv m` on elements. -/
theorem combQI_sigmaYEquiv_apply (m : ℕ) (x : artTower_Ly (m + 1)) :
    (combQI_sigmaYEquiv m x : Ω) = combQI_sigmaY m x := rfl

/-- `σ_N` is the extension by the identity of the automorphism `combQI_sigmaYEquiv m`. -/
theorem combQI_sigmaY_eq_ext (m : ℕ) (x : Ω) :
    combQI_sigmaY m x = artTower_ext (combQI_sigmaYEquiv m) x := by
  by_cases hx : x ∈ artTower_Ly (m + 1)
  · rw [artTower_ext_apply _ hx, combQI_sigmaYEquiv_apply]
  · rw [combQI_sigmaY_of_not_mem m hx]
    simp only [artTower_ext, hx, ↓reduceDIte]

/-! ## Auxiliary identities -/

/-- In `F₂⸨y⸩` a natural number only matters through its parity. -/
theorem combQI_natCast_eq_of_cast {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (a : Ω) = (b : Ω) := by
  have h' := congrArg (algebraMap (ZMod 2) Ω) h
  rwa [map_natCast, map_natCast] at h'

/-- Lucas: `binom(j-1, M+k) ≡ binom(j-M-1, k) (mod 2)` for `M = 2^m < j < 2M`. -/
theorem combQI_lucas_shift (m j k : ℕ) (h1 : 2 ^ m < j) (h2 : j < 2 ^ (m + 1)) :
    ((j - 1).choose (2 ^ m + k) : Ω) = ((j - 2 ^ m - 1).choose k : Ω) := by
  refine combQI_natCast_eq_of_cast ?_
  have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have h := artTower_choose_add_two_pow (j - 2 ^ m - 1) m (2 ^ m + k)
  rw [show j - 2 ^ m - 1 + 2 ^ m = j - 1 by omega,
    Nat.choose_eq_zero_of_lt (show j - 2 ^ m - 1 < 2 ^ m + k by omega)] at h
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, Nat.cast_zero, zero_add] at h
  exact h

/-- Lucas: `binom(j-1, M-1) ≡ 0 (mod 2)` for `M = 2^m < j < 2M`. -/
theorem combQI_lucas_zero (m j : ℕ) (h1 : 2 ^ m < j) (h2 : j < 2 ^ (m + 1)) :
    ((j - 1).choose (2 ^ m - 1) : Ω) = 0 := by
  have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ m := by positivity
  have h := artTower_choose_add_two_pow (j - 2 ^ m - 1) m (2 ^ m - 1)
  rw [show j - 2 ^ m - 1 + 2 ^ m = j - 1 by omega,
    Nat.choose_eq_zero_of_lt (show j - 2 ^ m - 1 < 2 ^ m - 1 by omega)] at h
  have hlt : ¬ 2 ^ m ≤ 2 ^ m - 1 := by omega
  simp only [hlt, ↓reduceIte, Nat.cast_zero, add_zero] at h
  have h' := combQI_natCast_eq_of_cast (a := (j - 1).choose (2 ^ m - 1)) (b := 0)
    (by rw [h, Nat.cast_zero])
  rwa [Nat.cast_zero] at h'

/-- `a_0(U) = 1`. -/
theorem combQI_jetU_zero : modTwoJet artTower_Uy 0 = 1 := by
  rw [modTwoJet, hasseObsDeriv_zero]
  exact div_self (modTwoGauge_coe_ne_zero artTowerC4_Uy_constantCoeff)

/-- `Φ(1 + y) = (1 + y)⁻¹`. -/
theorem combQI_PhiL_one_add : artTower_PhiL (1 + 𝐲 : Ω) = (1 + 𝐲 : Ω)⁻¹ := by
  have h := congrArg artTower_PhiL artTowerC5_PhiL_inv_one_add
  rw [artTower_PhiL_invol] at h
  exact h.symm

/-- `Φ(y⁻¹) = (1 + y) y⁻¹`. -/
theorem combQI_PhiL_inv_single : artTower_PhiL ((𝐲 : Ω)⁻¹) = (1 + 𝐲 : Ω) * (𝐲 : Ω)⁻¹ := by
  rw [map_inv₀, artTowerC5_PhiL_single, mul_inv, inv_inv, mul_comm]

/-- The jets `a_i(𝔍⁷)`, `i < 2^{m+1}`, lie in the theta field of level `m + 1`. -/
theorem combQI_jet7_mem (m i : ℕ) (hi : i < 2 ^ (m + 1)) :
    modTwoJet (modTwoJz ^ 7) i ∈ thetaTowerField modTwoS (m + 1) :=
  artIndep_jetField_eq (m + 1) ▸ artTower_jet7_mem _ _ hi

/-- `Φ(a_j(U)) = Σ_{i=1}^j binom(j-1, i-1) (1+z)^{i+j} a_i(𝔍⁷)` for `j ≥ 1` (the chain rule
`combQI_PhiL_jet_comp_phi_binomial` for `U = 𝔍⁷ ∘ φ`). -/
theorem combQI_PhiL_jetU (j : ℕ) (hj : 1 ≤ j) :
    artTower_PhiL (modTwoJet artTower_Uy j) = ∑ i ∈ Finset.Icc 1 j,
      (Nat.choose (j - 1) (i - 1) : Ω) * (1 + 𝐲 : Ω) ^ (i + j) * modTwoJet (modTwoJz ^ 7) i :=
  combQI_PhiL_jet_comp_phi_binomial (modTwoJz ^ 7) j hj

/-! ## Transport of an involution formula from `z` to `y` -/

/-- `a_0(f) = 1` for a power series with nonzero constant term. -/
theorem combQI_jet_zero {f : (ZMod 2)⟦X⟧} (hf : constantCoeff f ≠ 0) : modTwoJet f 0 = 1 := by
  rw [modTwoJet, hasseObsDeriv_zero]
  exact div_self (modTwoGauge_coe_ne_zero hf)

/-- **Transport, `z`-side.** Let `f` be a unit power series whose jets `a_i(f)`, `i < N = 2^{m+1}`,
lie in the theta field of level `m + 1` and satisfy the involution formula
`σ a_i(f) = a_i(f) + [M ≤ i] z^{-M} a_{i-M}(f)`, `M = 2^m`. Then for `j < N`
`σ(Φ(a_j(f ∘ φ))) = Φ(a_j(f ∘ φ)) + [M ≤ j] (1+z)^{2M} z^{-M} Φ(a_{j-M}(f ∘ φ))`
(binomial chain rule and Lucas' congruences). -/
theorem combQI_sigma_PhiL_jet_comp (f : (ZMod 2)⟦X⟧) (m : ℕ) (hf : constantCoeff f ≠ 0)
    (hmem : ∀ i < 2 ^ (m + 1), modTwoJet f i ∈ thetaTowerField modTwoS (m + 1))
    (hσ : ∀ i < 2 ^ (m + 1), artTower_ext (artTower_sigma m) (modTwoJet f i) =
      modTwoJet f i + if 2 ^ m ≤ i then (𝐲 : Ω)⁻¹ ^ 2 ^ m * modTwoJet f (i - 2 ^ m) else 0)
    (j : ℕ) (hj : j < 2 ^ (m + 1)) :
    artTower_ext (artTower_sigma m)
        (artTower_PhiL (modTwoJet (modTwoComp f artTower_Phi) j)) =
      artTower_PhiL (modTwoJet (modTwoComp f artTower_Phi) j) +
        if 2 ^ m ≤ j then (1 + 𝐲 : Ω) ^ (2 * 2 ^ m) * (𝐲 : Ω)⁻¹ ^ 2 ^ m *
          artTower_PhiL (modTwoJet (modTwoComp f artTower_Phi) (j - 2 ^ m)) else 0 := by
  have hpos : 0 < 2 ^ m := by positivity
  have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hmono := thetaTower_mono modTwoS (Nat.le_succ m)
  have hf0 : modTwoJet f 0 = 1 := combQI_jet_zero hf
  have hφ0 : modTwoJet (modTwoComp f artTower_Phi) 0 = 1 :=
    combQI_jet_zero (by rwa [modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff])
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have hlt : ¬ 2 ^ m ≤ 0 := by omega
    simp only [hlt, ↓reduceIte, add_zero]
    rw [hφ0, map_one artTower_PhiL]
    exact artTower_sigma_ext_fix m (one_mem _)
  -- the coefficients are rational functions
  have hcf : ∀ i, (Nat.choose (j - 1) (i - 1) : Ω) * (1 + 𝐲 : Ω) ^ (i + j) ∈
      thetaTowerField modTwoS m := fun i ↦
    mul_mem (natCast_mem _ _) (pow_mem (add_mem (one_mem _) (modTwoJets_single_mem _)) _)
  have ha : ∀ i ∈ Finset.Icc 1 j, modTwoJet f i ∈ thetaTowerField modTwoS (m + 1) :=
    fun i hi ↦ hmem i (by have := (Finset.mem_Icc.mp hi).2; omega)
  rw [combQI_PhiL_jet_comp_phi_binomial f j hj1,
    artTower_ext_sum _ _ _ fun i hi ↦ mul_mem (hmono (hcf i)) (ha i hi)]
  have hterm : ∀ i ∈ Finset.Icc 1 j,
      artTower_ext (artTower_sigma m) ((Nat.choose (j - 1) (i - 1) : Ω) * (1 + 𝐲 : Ω) ^ (i + j) *
        modTwoJet f i) =
      (Nat.choose (j - 1) (i - 1) : Ω) * (1 + 𝐲 : Ω) ^ (i + j) * modTwoJet f i +
        if 2 ^ m ≤ i then (Nat.choose (j - 1) (i - 1) : Ω) * (1 + 𝐲 : Ω) ^ (i + j) *
          ((𝐲 : Ω)⁻¹ ^ 2 ^ m * modTwoJet f (i - 2 ^ m)) else 0 := by
    intro i hi
    rw [artTower_ext_mul _ (hmono (hcf i)) (ha i hi), artTower_sigma_ext_fix m (hcf i),
      hσ i (by have := (Finset.mem_Icc.mp hi).2; omega), mul_add]
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  by_cases hM : 2 ^ m ≤ j
  · simp only [hM, ↓reduceIte]
    rw [← Finset.sum_filter,
      show (Finset.Icc 1 j).filter (fun i ↦ 2 ^ m ≤ i) = Finset.Ico (2 ^ m) (j + 1) by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    rcases Nat.eq_or_lt_of_le hM with hjM | hjM
    · -- `j = M`
      rw [← hjM, show 2 ^ m + 1 - 2 ^ m = 1 by omega, Finset.sum_range_one, add_zero,
        Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, hf0, mul_one, hφ0,
        map_one artTower_PhiL, mul_one, two_mul]
    · -- `M < j < 2M`
      rw [show j + 1 - 2 ^ m = (j - 2 ^ m) + 1 by omega, Finset.sum_range_succ', add_zero,
        combQI_lucas_zero m j hjM hj, zero_mul, zero_mul, add_zero,
        combQI_PhiL_jet_comp_phi_binomial f (j - 2 ^ m) (by omega), Finset.mul_sum,
        show Finset.Icc 1 (j - 2 ^ m) = Finset.Ico 1 (j - 2 ^ m + 1) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [show 2 ^ m + (k + 1) - 1 = 2 ^ m + k by omega, combQI_lucas_shift m j k hjM hj,
        show 2 ^ m + (k + 1) - 2 ^ m = k + 1 by omega, Nat.add_sub_cancel_left,
        show 2 ^ m + (k + 1) + j = 2 * 2 ^ m + (k + 1 + (j - 2 ^ m)) by omega, add_comm 1 k]
      ring
  · simp only [hM, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : ¬ 2 ^ m ≤ i := by have := (Finset.mem_Icc.mp hi).2; omega
    simp only [hi', ↓reduceIte]

/-- **Transport, `y`-side.** Under the hypotheses of `combQI_sigma_PhiL_jet_comp`, for
`j < N = 2^{m+1}`, `M = 2^m`:
`σ_N a_j(f ∘ φ) = a_j(f ∘ φ) + [M ≤ j] (1+y)^{-M} y^{-M} a_{j-M}(f ∘ φ)`. -/
theorem combQI_sigmaY_jet_comp (f : (ZMod 2)⟦X⟧) (m : ℕ) (hf : constantCoeff f ≠ 0)
    (hmem : ∀ i < 2 ^ (m + 1), modTwoJet f i ∈ thetaTowerField modTwoS (m + 1))
    (hσ : ∀ i < 2 ^ (m + 1), artTower_ext (artTower_sigma m) (modTwoJet f i) =
      modTwoJet f i + if 2 ^ m ≤ i then (𝐲 : Ω)⁻¹ ^ 2 ^ m * modTwoJet f (i - 2 ^ m) else 0)
    (j : ℕ) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m (modTwoJet (modTwoComp f artTower_Phi) j) =
      modTwoJet (modTwoComp f artTower_Phi) j +
        if 2 ^ m ≤ j then ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m * (𝐲 : Ω)⁻¹ ^ 2 ^ m *
          modTwoJet (modTwoComp f artTower_Phi) (j - 2 ^ m) else 0 := by
  rw [combQI_sigmaY, combQI_sigma_PhiL_jet_comp f m hf hmem hσ j hj, map_add,
    artTower_PhiL_invol]
  congr 1
  split_ifs
  · have e : ((1 + 𝐲 : Ω)⁻¹) ^ (2 * 2 ^ m) * ((1 + 𝐲 : Ω) * (𝐲 : Ω)⁻¹) ^ 2 ^ m =
        ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m * (𝐲 : Ω)⁻¹ ^ 2 ^ m := by
      calc ((1 + 𝐲 : Ω)⁻¹) ^ (2 * 2 ^ m) * ((1 + 𝐲 : Ω) * (𝐲 : Ω)⁻¹) ^ 2 ^ m
          = ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m * (𝐲 : Ω)⁻¹ ^ 2 ^ m *
              ((1 + 𝐲 : Ω)⁻¹ * (1 + 𝐲 : Ω)) ^ 2 ^ m := by
            rw [two_mul, pow_add, mul_pow, mul_pow]
            ring
        _ = ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m * (𝐲 : Ω)⁻¹ ^ 2 ^ m := by
            rw [inv_mul_cancel₀ modTwoJets_one_add_ne_zero, one_pow, mul_one]
    rw [map_mul, map_mul, map_pow, map_pow, artTower_PhiL_invol, combQI_PhiL_one_add,
      combQI_PhiL_inv_single, e]
  · rw [map_zero]

/-- If the jets `a_i(f)`, `i < 2ⁿ`, lie in the theta field of level `n`, then the jets
`a_j(f ∘ φ)`, `j < 2ⁿ`, lie in `L_{2ⁿ}`. -/
theorem combQI_jet_comp_mem_Ly (f : (ZMod 2)⟦X⟧) (n : ℕ)
    (hmem : ∀ i < 2 ^ n, modTwoJet f i ∈ thetaTowerField modTwoS n) (j : ℕ) (hj : j < 2 ^ n) :
    modTwoJet (modTwoComp f artTower_Phi) j ∈ artTower_Ly n := by
  rw [artTower_jet_comp]
  refine sum_mem fun k hk ↦ mul_mem ((bot_le : (⊥ : IntermediateField 𝔽 Ω) ≤ artTower_Ly n)
    (artTowerC4_jet_comp_coeff_mem j k)) (artTowerC4_PhiL_mem n (hmem k ?_))
  have := Finset.mem_range.mp hk
  omega

/-- **Transport for the cleared jets.** Under the hypotheses of `combQI_sigma_PhiL_jet_comp`,
for `j < N = 2^{m+1}` and `A = (1+y)^{-N/2}`:
`σ_N(y^j a_j(f ∘ φ)) = y^j a_j(f ∘ φ) + 1_{j ≥ N/2} A y^{j-N/2} a_{j-N/2}(f ∘ φ)`. -/
theorem combQI_sigmaY_cleared_jet_comp (f : (ZMod 2)⟦X⟧) (m : ℕ) (hf : constantCoeff f ≠ 0)
    (hmem : ∀ i < 2 ^ (m + 1), modTwoJet f i ∈ thetaTowerField modTwoS (m + 1))
    (hσ : ∀ i < 2 ^ (m + 1), artTower_ext (artTower_sigma m) (modTwoJet f i) =
      modTwoJet f i + if 2 ^ m ≤ i then (𝐲 : Ω)⁻¹ ^ 2 ^ m * modTwoJet f (i - 2 ^ m) else 0)
    (j : ℕ) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m ((𝐲 : Ω) ^ j * modTwoJet (modTwoComp f artTower_Phi) j) =
      (𝐲 : Ω) ^ j * modTwoJet (modTwoComp f artTower_Phi) j +
        if 2 ^ m ≤ j then ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m *
          ((𝐲 : Ω) ^ (j - 2 ^ m) * modTwoJet (modTwoComp f artTower_Phi) (j - 2 ^ m))
        else 0 := by
  have hy : (𝐲 : Ω) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hyj : ∀ n, (𝐲 : Ω) ^ j ∈ artTower_Ly n := fun n ↦ pow_mem (modTwoJets_single_mem _) j
  rw [combQI_sigmaY_mul m (hyj _) (combQI_jet_comp_mem_Ly f _ hmem j hj),
    combQI_sigmaY_fix m (hyj m), combQI_sigmaY_jet_comp f m hf hmem hσ j hj, mul_add]
  congr 1
  split_ifs with hM
  · have e : (𝐲 : Ω) ^ j * (𝐲 : Ω)⁻¹ ^ 2 ^ m = (𝐲 : Ω) ^ (j - 2 ^ m) := by
      rw [show (𝐲 : Ω) ^ j = (𝐲 : Ω) ^ (j - 2 ^ m) * (𝐲 : Ω) ^ 2 ^ m by
        rw [← pow_add, Nat.sub_add_cancel hM], mul_assoc, ← mul_pow, mul_inv_cancel₀ hy, one_pow,
        mul_one]
    rw [← e]
    ring
  · rw [mul_zero]

/-- **The same statement for generating series**: with `ℛ_g(v) = g(y(1+v))/g(y) =
Σ_j y^j a_j(g) v^j` and `g = f ∘ φ`, `σ_N ℛ_g ≡ (1 + A v^{N/2}) ℛ_g (mod v^N)`,
`A = (1+y)^{-N/2}`, with `σ_N` applied coefficientwise. -/
theorem combQI_sigmaY_series_comp (f : (ZMod 2)⟦X⟧) (m : ℕ) (hf : constantCoeff f ≠ 0)
    (hmem : ∀ i < 2 ^ (m + 1), modTwoJet f i ∈ thetaTowerField modTwoS (m + 1))
    (hσ : ∀ i < 2 ^ (m + 1), artTower_ext (artTower_sigma m) (modTwoJet f i) =
      modTwoJet f i + if 2 ^ m ≤ i then (𝐲 : Ω)⁻¹ ^ 2 ^ m * modTwoJet f (i - 2 ^ m) else 0) :
    (X : PowerSeries Ω) ^ 2 ^ (m + 1) ∣
      artTower_sigS (combQI_sigmaYEquiv m)
          (PowerSeries.mk fun j ↦ (𝐲 : Ω) ^ j * modTwoJet (modTwoComp f artTower_Phi) j) -
        (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) *
          PowerSeries.mk fun j ↦ (𝐲 : Ω) ^ j * modTwoJet (modTwoComp f artTower_Phi) j := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, artTower_sigS_coeff, coeff_mk, ← combQI_sigmaY_eq_ext,
    combQI_sigmaY_cleared_jet_comp f m hf hmem hσ j hj, add_mul, one_mul, map_add, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  split_ifs <;> simp

/-! ## The last involution on the jets of `U` -/

/-- `𝔍⁷` has nonzero constant term. -/
theorem combQI_J7_constantCoeff : constantCoeff (modTwoJz ^ 7) ≠ 0 := by
  rw [map_pow, modTwoGauge_Jz_constantCoeff, one_pow]
  exact one_ne_zero

/-- **The `z`-side of the involution formula**: for `j < N = 2^{m+1}`, `M = 2^m`,
`σ(Φ(a_j(U))) = Φ(a_j(U)) + [M ≤ j] (1+z)^{2M} z^{-M} Φ(a_{j-M}(U))`, from `artTower_sigma_jet`
and Lucas' congruences. -/
theorem combQI_sigma_PhiL_jetU (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    artTower_ext (artTower_sigma m) (artTower_PhiL (modTwoJet artTower_Uy j)) =
      artTower_PhiL (modTwoJet artTower_Uy j) +
        if 2 ^ m ≤ j then (1 + 𝐲 : Ω) ^ (2 * 2 ^ m) * (𝐲 : Ω)⁻¹ ^ 2 ^ m *
          artTower_PhiL (modTwoJet artTower_Uy (j - 2 ^ m)) else 0 :=
  combQI_sigma_PhiL_jet_comp (modTwoJz ^ 7) m combQI_J7_constantCoeff (combQI_jet7_mem m)
    (artTower_sigma_jet m) j hj

/-- **The last involution on the jets of `U`**: for `j < N = 2^{m+1}`, `M = 2^m`,
`σ_N a_j(U) = a_j(U) + [M ≤ j] (1+y)^{-M} y^{-M} a_{j-M}(U)`. -/
theorem combQI_sigmaY_jetU (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m (modTwoJet artTower_Uy j) = modTwoJet artTower_Uy j +
      if 2 ^ m ≤ j then ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m * (𝐲 : Ω)⁻¹ ^ 2 ^ m *
        modTwoJet artTower_Uy (j - 2 ^ m) else 0 :=
  combQI_sigmaY_jet_comp (modTwoJz ^ 7) m combQI_J7_constantCoeff (combQI_jet7_mem m)
    (artTower_sigma_jet m) j hj

/-- The jets `a_j(U)`, `j < 2ⁿ`, lie in `L_{2ⁿ}`. -/
theorem combQI_jetU_mem (n j : ℕ) (hj : j < 2 ^ n) : modTwoJet artTower_Uy j ∈ artTower_Ly n :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

/-- **The last involution on the cleared jets `y^j a_j(U)`**: for `j < N = 2^{m+1}`, with
`A = (1+y)^{-N/2}`,
`σ_N(y^j a_j(U)) = y^j a_j(U) + 1_{j ≥ N/2} A y^{j-N/2} a_{j-N/2}(U)`. -/
theorem combQI_sigmaY_cleared_jet (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m ((𝐲 : Ω) ^ j * modTwoJet artTower_Uy j) =
      (𝐲 : Ω) ^ j * modTwoJet artTower_Uy j +
        if 2 ^ m ≤ j then ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m *
          ((𝐲 : Ω) ^ (j - 2 ^ m) * modTwoJet artTower_Uy (j - 2 ^ m)) else 0 :=
  combQI_sigmaY_cleared_jet_comp (modTwoJz ^ 7) m combQI_J7_constantCoeff (combQI_jet7_mem m)
    (artTower_sigma_jet m) j hj

/-- `y(1+y)` as a Laurent series. -/
theorem combQI_coe_X_mul :
    ((X * (1 + X) : (ZMod 2)⟦X⟧) : Ω) = (𝐲 : Ω) * (1 + 𝐲 : Ω) := by
  rw [map_mul (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
    map_add (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
    (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_one, HahnSeries.ofPowerSeries_X]

/-- **Equation `eq:invol`**: for `j < N = 2^{m+1}`, `σ_N S_j = S_j + [N/2 ≤ j] S_{j-N/2}`, where
`S_j = [y(1+y)]^j a_j(U)`. -/
theorem combQI_sigmaY_S (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m (artTower_S j) =
      artTower_S j + if 2 ^ m ≤ j then artTower_S (j - 2 ^ m) else 0 := by
  have h1 : ∀ n, (1 + 𝐲 : Ω) ^ j ∈ artTower_Ly n := fun n ↦
    pow_mem (add_mem (one_mem _) (modTwoJets_single_mem _)) j
  have hS : ∀ i, artTower_S i = (1 + 𝐲 : Ω) ^ i * ((𝐲 : Ω) ^ i * modTwoJet artTower_Uy i) := by
    intro i
    rw [artTower_S, combQI_coe_X_mul, mul_pow]
    ring
  rw [hS j, combQI_sigmaY_mul m (h1 _) (mul_mem (pow_mem (modTwoJets_single_mem _) j)
    (combQI_jetU_mem _ j hj)), combQI_sigmaY_fix m (h1 m), combQI_sigmaY_cleared_jet m j hj,
    mul_add]
  congr 1
  split_ifs with hM
  · have e : (1 + 𝐲 : Ω) ^ j * ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m = (1 + 𝐲 : Ω) ^ (j - 2 ^ m) := by
      rw [show (1 + 𝐲 : Ω) ^ j = (1 + 𝐲 : Ω) ^ (j - 2 ^ m) * (1 + 𝐲 : Ω) ^ 2 ^ m by
        rw [← pow_add, Nat.sub_add_cancel hM], mul_assoc, ← mul_pow,
        mul_inv_cancel₀ modTwoJets_one_add_ne_zero, one_pow, mul_one]
    rw [hS (j - 2 ^ m), ← e]
    ring
  · rw [mul_zero]

/-- `eq:invol`, lower half: `σ_N S_j = S_j` for `j < N/2 = 2^m`. -/
theorem combQI_sigmaY_S_lower (m j : ℕ) (hj : j < 2 ^ m) :
    combQI_sigmaY m (artTower_S j) = artTower_S j := by
  have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hM : ¬ 2 ^ m ≤ j := by omega
  rw [combQI_sigmaY_S m j (by omega)]
  simp only [hM, ↓reduceIte, add_zero]

/-- `eq:invol`, upper half: `σ_N S_j = S_j + S_{j-N/2}` for `N/2 = 2^m ≤ j < N = 2^{m+1}`. -/
theorem combQI_sigmaY_S_upper (m j : ℕ) (hM : 2 ^ m ≤ j) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m (artTower_S j) = artTower_S j + artTower_S (j - 2 ^ m) := by
  rw [combQI_sigmaY_S m j hj]
  simp only [hM, ↓reduceIte]

/-- `S_0 = 1`. -/
theorem combQI_S_zero : artTower_S 0 = 1 := by
  rw [artTower_S, pow_zero, one_mul, combQI_jetU_zero]

/-- **`σ_N` is not the identity on `L_N`**: `σ_N S_{N/2} = S_{N/2} + 1`. Since
`[L_N : L_{N/2}] = 2`, `σ_N` is the generator of `Gal(L_N/L_{N/2})`. -/
theorem combQI_sigmaY_ne (m : ℕ) :
    combQI_sigmaY m (artTower_S (2 ^ m)) = artTower_S (2 ^ m) + 1 ∧
      combQI_sigmaY m (artTower_S (2 ^ m)) ≠ artTower_S (2 ^ m) := by
  have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ m := by positivity
  have h := combQI_sigmaY_S_upper m (2 ^ m) le_rfl (by omega)
  rw [Nat.sub_self, combQI_S_zero] at h
  refine ⟨h, fun h' ↦ ?_⟩
  rw [h] at h'
  exact one_ne_zero (add_eq_left.mp h')

/-! ## Generating-series form -/

/-- **`σ_N ℛ_U ≡ (1 + A v^{N/2}) ℛ_U (mod v^N)`**, `A = (1+y)^{-N/2}`, `N = 2^{m+1}`, for the
multiplicative-increment series `ℛ_U(v) = U(y(1+v))/U(y) = Σ_j y^j a_j(U) v^j`, with `σ_N`
applied coefficientwise (`artTower_sigS`). -/
theorem combQI_sigmaY_series (m : ℕ) :
    (X : PowerSeries Ω) ^ 2 ^ (m + 1) ∣
      artTower_sigS (combQI_sigmaYEquiv m)
          (PowerSeries.mk fun j ↦ (𝐲 : Ω) ^ j * modTwoJet artTower_Uy j) -
        (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) *
          PowerSeries.mk fun j ↦ (𝐲 : Ω) ^ j * modTwoJet artTower_Uy j :=
  combQI_sigmaY_series_comp (modTwoJz ^ 7) m combQI_J7_constantCoeff (combQI_jet7_mem m)
    (artTower_sigma_jet m)

end Ising3D
