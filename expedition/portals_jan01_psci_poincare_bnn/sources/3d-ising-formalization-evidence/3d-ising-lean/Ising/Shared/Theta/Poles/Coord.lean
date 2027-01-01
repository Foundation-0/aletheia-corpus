import Ising.Shared.Theta.Poles.Valuations

/-!
# Stage C4 (tools): the theta tower in the coordinate `y`

Objects of Proposition 6.3 of the article on the cubic Ising model, transported from the
library's coordinate `z` to `y = z/(1+z)` by `φ(y) = y/(1+y)` (`artTower_Phi`, `artTower_PhiL`):

* `Φ(L_k^{(z)}) ⊆ L_k = artTower_Ly k` (`artTowerC4_PhiL_mem`), and the jets of `f ∘ φ` lie in
  `L_k` when `f ∈ L_k^{(z)}` (`artTowerC4_jet_comp_mem`);
* the `b`-point `s̃ = s ∘ φ` (`artTowerC4_s`, so `Δ(s̃) = b(y) = y(1+y)³`), `Ỹ = Θ ∘ s̃ = Y ∘ φ`
  (`artTowerC4_Y`), with `s̃ Ỹ⁸ = y(1+y)³` (`artTowerC4_rel`) and its normalised form
  `ν(s̃) ν(Ỹ)⁸ = (1 + t/y)(1 + t/(1+y))³` (`artTowerC4_nu_rel`);
* the chain rule `ν(Ỹ) = C̃(τ̃)`, `τ̃ = ν(s̃) - 1`, with the Lucas coefficients
  `C̃_j = modTwoJetsC Θ s̃ j` (`modTwoJets_chain`), and the Lucas inversion
  `ũ_{n,r} = Σ_{j < 2ⁿ} binom(j, e_r mod 2ⁿ) C̃_j` for the theta ratios `ũ_{n,r} = u_{n,r}(s̃)`
  (`artTowerC4_lucas_inv`);
* the theta product formula `Π_r u_{n,r}(g) = Δ(g)^{e_n}`, `e_{n+1} = 8ⁿ + 2 e_n`
  (`artTowerC4_theta_prod`, from the sibling relations; `6 e_n = 8ⁿ - 2ⁿ`);
* the gauge relation in `y` at level `m`: `U = Q Ỹ^{7+10μ} Ξ^{8d}` with `Q ∈ L_m` a unit
  (`artTowerC4_gauge`).
-/

open PowerSeries

namespace Ising3D

/-! ## Theta fields in the coordinate `y` -/

/-- The rational factor of the chain rule for `f ∘ φ` is a rational function. -/
theorem artTowerC4_jet_comp_coeff_mem (j k : ℕ) :
    artTower_PhiL (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ k *
        coeff j ((modTwoNormTaylor artTower_Phi - 1) ^ k) ∈
      (⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) :=
  mul_mem (pow_mem (artTower_PhiL_mem_bot artTower_single_mem_bot) _)
    (modTwoCoeffsIn_pow (artTower_tauPhi_coeffsIn (j + 1)) k j (Nat.lt_succ_self j))

/-- `Φ(a_j(𝔍⁷)) ∈ L_k` for `j < 2^k` (chain rule for `U ∘ φ = 𝔍⁷`). -/
theorem artTowerC4_PhiL_jet7_mem (k j : ℕ) (hj : j < 2 ^ k) :
    artTower_PhiL (modTwoJet (modTwoJz ^ 7) j) ∈ artTower_Ly k := by
  rw [← artTower_Uy_comp, artTower_jet_comp, map_sum]
  refine sum_mem fun i hi ↦ ?_
  rw [map_mul, artTower_PhiL_invol]
  refine mul_mem ((bot_le : (⊥ : IntermediateField (RatFunc (ZMod 2))
    (LaurentSeries (ZMod 2))) ≤ artTower_Ly k) (artTower_PhiL_mem_bot
      (artTowerC4_jet_comp_coeff_mem j i))) (IntermediateField.subset_adjoin _ _ ⟨i, ?_, rfl⟩)
  have := Finset.mem_range.mp hi
  show i < 2 ^ k
  omega

/-- **Theta fields in `y`**: `Φ(L_k^{(z)}) ⊆ L_k`. -/
theorem artTowerC4_PhiL_mem (k : ℕ) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS k) : artTower_PhiL x ∈ artTower_Ly k := by
  have h := artTower_PhiL_span (artTower_field_le_span k hx)
  have hle : Submodule.span (RatFunc (ZMod 2)) (artTower_PhiL '' Set.range
      fun j : Fin (2 ^ k) ↦ modTwoJet (modTwoJz ^ 7) j) ≤
        Subalgebra.toSubmodule (artTower_Ly k).toSubalgebra := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact artTowerC4_PhiL_jet7_mem k j j.2
  exact hle h

/-- **Hasse closure in `y`**: if `f ∈ L_k^{(z)}` then the jets of `f ∘ φ` lie in `L_k`. -/
theorem artTowerC4_jet_comp_mem (k : ℕ) (f : (ZMod 2)⟦X⟧)
    (hf : (f : LaurentSeries (ZMod 2)) ∈ thetaTowerField modTwoS k) (j : ℕ) :
    modTwoJet (modTwoComp f artTower_Phi) j ∈ artTower_Ly k := by
  rw [artTower_jet_comp]
  refine sum_mem fun i _ ↦ mul_mem ((bot_le : (⊥ : IntermediateField (RatFunc (ZMod 2))
    (LaurentSeries (ZMod 2))) ≤ artTower_Ly k) (artTowerC4_jet_comp_coeff_mem j i))
      (artTowerC4_PhiL_mem k ?_)
  exact div_mem (thetaTower_hasse_closed k f hf i) hf

/-! ## The `b`-point in the coordinate `y` -/

/-- Associativity of composition of power series without constant term. -/
theorem artTowerC4_comp_assoc (f g h : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (hh : constantCoeff h = 0) :
    modTwoComp (modTwoComp f g) h = modTwoComp f (modTwoComp g h) := by
  rw [modTwoComp, modTwoComp, modTwoComp, subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero' hg) (HasSubst.of_constantCoeff_zero' hh)]
  rfl

/-- The `b`-point `s̃ = s ∘ φ` in the coordinate `y` (`Δ(s̃) = y(1+y)³`). -/
noncomputable def artTowerC4_s : (ZMod 2)⟦X⟧ := modTwoComp modTwoS artTower_Phi

/-- `Ỹ = Θ ∘ s̃ = E(s̃)³`, the series `Y` in the coordinate `y`. -/
noncomputable def artTowerC4_Y : (ZMod 2)⟦X⟧ := modTwoComp thetaTowerJacobi artTowerC4_s

/-- `s̃(0) = 0`. -/
theorem artTowerC4_s_constantCoeff : constantCoeff artTowerC4_s = 0 := by
  rw [artTowerC4_s, modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff]
  exact modTwo_S_spec.2.1

/-- `s̃ ≠ 0`. -/
theorem artTowerC4_s_ne_zero : artTowerC4_s ≠ 0 := by
  intro h
  have h1 := artTower_comp_Phi_Phi modTwoS
  rw [← artTowerC4_s, h, modTwoComp,
    ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' artTower_Phi_constantCoeff),
    map_zero] at h1
  exact thetaTowerField_S_ne_zero h1.symm

/-- `Ỹ = Y ∘ φ`. -/
theorem artTowerC4_Y_eq : artTowerC4_Y = modTwoComp thetaTowerY artTower_Phi := by
  rw [artTowerC4_Y, thetaTowerY, artTowerC4_comp_assoc _ _ _ modTwo_S_spec.2.1
    artTower_Phi_constantCoeff, artTowerC4_s]

/-- `Ỹ(0) = 1`. -/
theorem artTowerC4_Y_constantCoeff : constantCoeff artTowerC4_Y = 1 := by
  rw [artTowerC4_Y_eq, modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff,
    modTwoGauge_Y_constantCoeff]

/-- **The relation `s̃ Ỹ⁸ = y(1+y)³`** (`Δ(s̃) = b(y)`), from `s Y⁸ (1+z)⁴ = z` and
`(1 + φ)(1 + y) = 1`. -/
theorem artTowerC4_rel : artTowerC4_s * artTowerC4_Y ^ 8 = X * (1 + X) ^ 3 := by
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := CharTwo.two_eq_zero
  set ψ := modTwoSubstHom artTower_Phi artTower_Phi_constantCoeff with hψ
  have hψX : ψ X = artTower_Phi := modTwoSubstHom_X _ _
  have hψ' : ∀ F, ψ F = modTwoComp F artTower_Phi := fun F ↦ modTwoSubstHom_apply _ _ F
  have h := congrArg ψ thetaTower_Y_rel.2.1
  rw [map_mul, map_mul, map_pow, map_pow, map_add, map_one, hψX, hψ' modTwoS, hψ' thetaTowerY,
    ← artTowerC4_s, ← artTowerC4_Y_eq] at h
  have h3 : (1 + artTower_Phi) * (1 + X) = 1 := by
    linear_combination artTower_Phi_mul + X * h2
  calc artTowerC4_s * artTowerC4_Y ^ 8
      = artTowerC4_s * artTowerC4_Y ^ 8 * ((1 + artTower_Phi) * (1 + X)) ^ 4 := by
        rw [h3, one_pow, mul_one]
    _ = (artTowerC4_s * artTowerC4_Y ^ 8 * (1 + artTower_Phi) ^ 4) * (1 + X) * (1 + X) ^ 3 := by
        ring
    _ = X * (1 + X) ^ 3 := by rw [h, artTower_Phi_mul]

/-- The normalised relation `ν(s̃) ν(Ỹ)⁸ = (1 + t/y)(1 + t/(1+y))³`. -/
theorem artTowerC4_nu_rel :
    modTwoNormTaylor artTowerC4_s * modTwoNormTaylor artTowerC4_Y ^ 8 =
      (1 + C (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X) *
        (1 + C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X) ^ 3 := by
  have h := congrArg (fun f ↦ modTwoJetsNorm (HahnSeries.ofPowerSeries ℤ (ZMod 2) f))
    artTowerC4_rel
  simp only [map_mul, map_pow, map_add, map_one, HahnSeries.ofPowerSeries_X,
    modTwoJetsNorm_mul, modTwoJetsNorm_pow, modTwoJetsNorm_coe, modTwoJetsNorm_X,
    modTwoJetsNorm_one_add_X] at h
  exact h

/-- The increment `τ̃ = ν(s̃) - 1` has no constant term. -/
theorem artTowerC4_tau_constantCoeff :
    constantCoeff (modTwoNormTaylor artTowerC4_s - 1) = 0 := by
  rw [map_sub, modTwoJets_normTaylor_constantCoeff artTowerC4_s_ne_zero, map_one, sub_self]

/-- **Chain rule in `y`**: `ν(Ỹ) = C̃(τ̃)` with `C̃_j = modTwoJetsC Θ s̃ j`. -/
theorem artTowerC4_chain :
    modTwoNormTaylor artTowerC4_Y =
      (PowerSeries.mk (modTwoJetsC thetaTowerJacobi artTowerC4_s)).subst
        (modTwoNormTaylor artTowerC4_s - 1) :=
  modTwoJets_chain _ _ artTowerC4_s_constantCoeff artTowerC4_s_ne_zero

/-- The theta ratios at the `b`-point in `y` are the images of those in `z`:
`u_{n,r}(s̃) = Φ(u_{n,r}(s))`. -/
theorem artTowerC4_U_eq (n : ℕ) (r : ℤ) :
    thetaTowerU artTowerC4_s n r = artTower_PhiL (thetaTowerU modTwoS n r) := by
  rw [thetaTowerU, thetaTowerU, map_div₀, artTower_PhiL_coe, artTower_PhiL_coe,
    artTowerC4_comp_assoc _ _ _ modTwo_S_spec.2.1 artTower_Phi_constantCoeff,
    artTowerC4_comp_assoc _ _ _ modTwo_S_spec.2.1 artTower_Phi_constantCoeff, artTowerC4_s]

/-- The theta ratios at the `b`-point in `y` lie in `L_n`. -/
theorem artTowerC4_U_mem (n : ℕ) {r : ℤ} (hr : Odd r) :
    thetaTowerU artTowerC4_s n r ∈ artTower_Ly n := by
  rw [artTowerC4_U_eq]
  exact artTowerC4_PhiL_mem n (artTower_U_mem n hr)

/-- **Lucas inversion in `y`**: `ũ_{n,r} = Σ_{j < 2ⁿ} binom(j, e_r mod 2ⁿ) C̃_j`,
`e_r = (r² - 1)/8` (`thetaTower_lucas_inv` at the point `s̃`). -/
theorem artTowerC4_lucas_inv (n r : ℕ) (hr : r ∈ thetaTowerOdd n) :
    thetaTowerU artTowerC4_s n r = ∑ j ∈ Finset.range (2 ^ n),
      (j.choose (((r ^ 2 - 1) / 8) % 2 ^ n)) • modTwoJetsC thetaTowerJacobi artTowerC4_s j := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom artTowerC4_s artTowerC4_s_constantCoeff
  have hθ := thetaTower_lucas_inv n r hr
  simp only [Nat.cast_smul_eq_nsmul] at hθ
  rw [thetaTowerU, ← hφ, ← hφ, show ((r : ℤ)) = ((r : ℕ) : ℤ) from rfl]
  rw [show thetaTowerLevelTheta n (r : ℤ) = thetaTowerLevelTheta n r from rfl, hθ, map_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_nsmul, modTwoJetsC, ← hφ, ← hφ, smul_div_assoc]

/-! ## The theta product formula -/

/-- The exponent of the theta product formula: `e_0 = 0`, `e_{n+1} = 8ⁿ + 2 e_n`. -/
def artTowerC4_e : ℕ → ℕ
  | 0 => 0
  | n + 1 => 8 ^ n + 2 * artTowerC4_e n

/-- `6 e_n + 2ⁿ = 8ⁿ`, i.e. `e_n = d(d² - 1)/6` with `d = 2ⁿ`. -/
theorem artTowerC4_e_spec (n : ℕ) : 6 * artTowerC4_e n + 2 ^ n = 8 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [artTowerC4_e, pow_succ, pow_succ]
    omega

/-- The sibling product: `u_{l+1,r} u_{l+1,2^{l+2}-r} = Δ(g)^{4^l} u_{l,2^{l+1}-r}²`. -/
theorem artTowerC4_U_sibling_mul (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (l : ℕ) {r : ℤ}
    (hr : Odd r) :
    thetaTowerU g (l + 1) r * thetaTowerU g (l + 1) (2 ^ (l + 2) - r) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^ (4 ^ l) *
        thetaTowerU g l (2 ^ (l + 1) - r) ^ 2 := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have hq := thetaTowerField_U_quadratic g hg l r hr
  have hs := artTower_U_sibling g hg l r
  have e : thetaTowerU g (l + 1) (2 ^ (l + 2) - r) =
      thetaTowerU g l r - thetaTowerU g (l + 1) r := by rw [← hs]; ring
  rw [e]
  linear_combination hq + (-(thetaTowerU g (l + 1) r ^ 2) -
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^ (4 ^ l) *
      thetaTowerU g l (2 ^ (l + 1) - r) ^ 2) * h2

/-- The reflection `r ↦ 2^{l+1} - r` permutes the odd representatives of level `l`. -/
theorem artTowerC4_odd_refl (l r : ℕ) (hr : r ∈ thetaTowerOdd l) :
    2 ^ (l + 1) - r ∈ thetaTowerOdd l ∧ r ≤ 2 ^ (l + 1) := by
  obtain ⟨hlt, hodd⟩ := (thetaTowerField_mem_odd l r).mp hr
  have hpos := hodd.pos
  refine ⟨(thetaTowerField_mem_odd l _).mpr ⟨by omega, Nat.Even.sub_odd hlt.le
    (Nat.even_pow.mpr ⟨even_two, by omega⟩) hodd⟩, hlt.le⟩

/-- There are `2^l` odd representatives at level `l`. -/
theorem artTowerC4_odd_card (l : ℕ) : (thetaTowerOdd l).card = 2 ^ l := by
  have h : thetaTowerOdd l = (Finset.range (2 ^ l)).image (fun i ↦ 2 * i + 1) := by
    ext r
    simp only [thetaTowerField_mem_odd, Finset.mem_image, Finset.mem_range]
    have h2 : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ]; ring
    constructor
    · rintro ⟨hlt, ⟨i, rfl⟩⟩
      exact ⟨i, by omega, by ring⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, ⟨i, by ring⟩⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab ↦ by omega),
    Finset.card_range]

/-- **Theta product formula**: `Π_{r} u_{l,r}(g) = Δ(g)^{e_l}` over the odd representatives
`0 < r < 2^{l+1}`. -/
theorem artTowerC4_theta_prod (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (l : ℕ) :
    ∏ r ∈ thetaTowerOdd l, thetaTowerU g l (r : ℤ) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^
        artTowerC4_e l := by
  set Δ := HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g)
  induction l with
  | zero =>
    have hodd : thetaTowerOdd 0 = {1} := by decide
    rw [hodd, Finset.prod_singleton, thetaTowerField_U_zero g hg, artTowerC4_e, pow_zero]
  | succ l ih =>
    -- reflection inside level `l`
    have hrefl : ∏ r ∈ thetaTowerOdd l, thetaTowerU g l ((2 ^ (l + 1) - r : ℕ) : ℤ) =
        ∏ r ∈ thetaTowerOdd l, thetaTowerU g l (r : ℤ) := by
      refine Finset.prod_nbij' (fun r ↦ 2 ^ (l + 1) - r) (fun r ↦ 2 ^ (l + 1) - r)
        (fun r hr ↦ (artTowerC4_odd_refl l r hr).1) (fun r hr ↦ (artTowerC4_odd_refl l r hr).1)
        (fun r hr ↦ by have := (artTowerC4_odd_refl l r hr).2; omega)
        (fun r hr ↦ by have := (artTowerC4_odd_refl l r hr).2; omega) (fun r hr ↦ rfl)
    -- splitting level `l + 1` into `r < 2^{l+1}` and `2^{l+2} - r`
    have hsplit : ∏ r ∈ thetaTowerOdd (l + 1), thetaTowerU g (l + 1) (r : ℤ) =
        ∏ r ∈ thetaTowerOdd l, (thetaTowerU g (l + 1) (r : ℤ) *
          thetaTowerU g (l + 1) ((2 ^ (l + 2) - r : ℕ) : ℤ)) := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter_mul_prod_filter_not
        (thetaTowerOdd (l + 1)) (fun r ↦ r < 2 ^ (l + 1))]
      congr 1
      · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext r
        simp only [Finset.mem_filter, thetaTowerField_mem_odd]
        constructor
        · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
        · rintro ⟨h', h⟩
          refine ⟨⟨?_, h⟩, h'⟩
          rw [pow_succ 2 (l + 1)]
          omega
      · refine Finset.prod_nbij' (fun r ↦ 2 ^ (l + 2) - r) (fun r ↦ 2 ^ (l + 2) - r) ?_ ?_ ?_ ?_
          (fun r hr ↦ ?_)
        · intro r hr
          simp only [Finset.mem_filter, thetaTowerField_mem_odd] at hr ⊢
          obtain ⟨⟨h1, h2⟩, h3⟩ := hr
          have h4 : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
          have h5 : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
          have h6 : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ]; ring
          have hpos := h2.pos
          obtain ⟨k, hk⟩ := id h2
          refine ⟨by omega, Nat.Even.sub_odd (by omega) (Nat.even_pow.mpr ⟨even_two, by omega⟩)
            h2⟩
        · intro r hr
          simp only [Finset.mem_filter, thetaTowerField_mem_odd] at hr ⊢
          obtain ⟨h1, h2⟩ := hr
          have h4 : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
          have h5 : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
          have hpos := h2.pos
          refine ⟨⟨by omega, Nat.Even.sub_odd (by omega)
            (Nat.even_pow.mpr ⟨even_two, by omega⟩) h2⟩, by omega⟩
        · intro r hr
          simp only [Finset.mem_filter, thetaTowerField_mem_odd] at hr
          have h4 : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
          have h5 : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
          omega
        · intro r hr
          simp only [thetaTowerField_mem_odd] at hr
          have h5 : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
          omega
        · simp only [Finset.mem_filter, thetaTowerField_mem_odd] at hr
          have h4 : 2 ^ (l + 1 + 1) = 2 ^ (l + 2) := rfl
          rw [Nat.sub_sub_self (by omega)]
    rw [hsplit]
    have hterm : ∀ r ∈ thetaTowerOdd l, thetaTowerU g (l + 1) (r : ℤ) *
        thetaTowerU g (l + 1) ((2 ^ (l + 2) - r : ℕ) : ℤ) =
          Δ ^ (4 ^ l) * thetaTowerU g l ((2 ^ (l + 1) - r : ℕ) : ℤ) ^ 2 := by
      intro r hr
      have hle := (artTowerC4_odd_refl l r hr).2
      have hodd : Odd (r : ℤ) := by
        exact_mod_cast ((thetaTowerField_mem_odd l r).mp hr).2
      have h5 : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
      rw [show ((2 ^ (l + 2) - r : ℕ) : ℤ) = 2 ^ (l + 2) - (r : ℤ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring,
        show ((2 ^ (l + 1) - r : ℕ) : ℤ) = 2 ^ (l + 1) - (r : ℤ) by
          rw [Nat.cast_sub hle]; push_cast; ring]
      exact artTowerC4_U_sibling_mul g hg l hodd
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow, hrefl, ih, artTowerC4_e, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    rw [artTowerC4_odd_card, ← mul_pow, show (4 : ℕ) * 2 = 8 by norm_num]
    ring

/-! ## The gauge relation in the coordinate `y` -/

/-- **Gauge relation in `y`** at level `m` (`d = 2^m`): `U = Q Ỹ^{7+10μ} Ξ^{8d}` for units `Q`,
`Ξ` with `Q ∈ L_m` and all jets of `Q` in `L_m` (`thetaTower_actual_gauge` composed with `φ`;
`Q = Q₀ ∘ φ`, `Q₀ = (1+z)^{7+3μ} V(s)³ V(s³)⁹`). -/
theorem artTowerC4_gauge (m : ℕ) :
    ∃ Q Ξ : (ZMod 2)⟦X⟧, constantCoeff Q = 1 ∧ constantCoeff Ξ = 1 ∧
      (∀ j, modTwoJet Q j ∈ artTower_Ly m) ∧
      HahnSeries.ofPowerSeries ℤ (ZMod 2) Q ∈ artTower_Ly m ∧
      artTower_Uy = Q * artTowerC4_Y ^ (7 + 10 * thetaTowerMu m) * Ξ ^ 2 ^ (m + 3) := by
  obtain ⟨Ξ, hΞ, hJ⟩ := thetaTower_actual_gauge m
  obtain ⟨hV1, hV3⟩ := thetaTower_gauge_mem m
  have hS0 := modTwo_S_spec.2.1
  set Q₀ := (1 + X) ^ (7 + 3 * thetaTowerMu m) * modTwoComp (thetaTowerV m) modTwoS ^ 3 *
      modTwoComp (thetaTowerV m) (modTwoS ^ 3) ^ 9 with hQ₀
  have hQ₀1 : constantCoeff Q₀ = 1 := by
    rw [hQ₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_add, map_one, constantCoeff_X,
      modTwoGauge_comp_constantCoeff _ _ hS0,
      modTwoGauge_comp_constantCoeff _ _ modTwoGauge_S_cube_constantCoeff,
      modTwoGauge_V_constantCoeff]
    norm_num
  have hQ₀mem : HahnSeries.ofPowerSeries ℤ (ZMod 2) Q₀ ∈ thetaTowerField modTwoS m := by
    rw [hQ₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_add, map_one,
      HahnSeries.ofPowerSeries_X]
    exact mul_mem (mul_mem (pow_mem (add_mem (one_mem _) (modTwoGauge_single_mem _)) _)
      (pow_mem hV1 _)) (pow_mem hV3 _)
  set ψ := modTwoSubstHom artTower_Phi artTower_Phi_constantCoeff with hψ
  have hψ' : ∀ F, ψ F = modTwoComp F artTower_Phi := fun F ↦ modTwoSubstHom_apply _ _ F
  refine ⟨modTwoComp Q₀ artTower_Phi, modTwoComp Ξ artTower_Phi, ?_, ?_,
    fun j ↦ artTowerC4_jet_comp_mem m Q₀ hQ₀mem j, ?_, ?_⟩
  · rw [modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff, hQ₀1]
  · rw [modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff, hΞ]
  · rw [← artTower_PhiL_coe]
    exact artTowerC4_PhiL_mem m hQ₀mem
  · calc artTower_Uy = ψ (modTwoJz ^ 7) := (hψ' _).symm
      _ = ψ Q₀ * ψ thetaTowerY ^ (7 + 10 * thetaTowerMu m) * ψ Ξ ^ (8 * 2 ^ m) := by
        rw [hJ, map_mul, map_mul, map_pow, map_pow]
      _ = _ := by
        rw [hψ', hψ', hψ', ← artTowerC4_Y_eq, show 8 * 2 ^ m = 2 ^ (m + 3) by ring]

/-- In characteristic two, `ν(Ξ)^{2^k} ≡ 1` modulo `t^{2^k}`. -/
theorem artTowerC4_frob_dvd (Ξ : (ZMod 2)⟦X⟧) (hΞ : constantCoeff Ξ = 1) (k : ℕ) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ 2 ^ k ∣ modTwoNormTaylor Ξ ^ 2 ^ k - 1 := by
  have hchar := modTwo_laurent_charP
  have h1 : constantCoeff (modTwoNormTaylor Ξ) = 1 :=
    modTwoGauge_normTaylor_constantCoeff _ (by rw [hΞ]; exact one_ne_zero)
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, artTower_coeff_pow_two_pow, coeff_one]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [h1]
  · have hnd : ¬ 2 ^ k ∣ i := fun hd ↦ absurd (Nat.le_of_dvd hpos hd) (by omega)
    simp [hnd, hpos.ne']

/-- **Normalised gauge relation in `y`**: `ν(U) = ν(Q) ν(Ỹ)^{7+10μ} ν(Ξ)^{8d}` with
`ν(Ξ)^{8d} ≡ 1` modulo `t^{8d}`. -/
theorem artTowerC4_nu_gauge (m : ℕ) :
    ∃ Q Ξ : (ZMod 2)⟦X⟧, constantCoeff Q = 1 ∧ (∀ j, modTwoJet Q j ∈ artTower_Ly m) ∧
      HahnSeries.ofPowerSeries ℤ (ZMod 2) Q ∈ artTower_Ly m ∧
      modTwoNormTaylor artTower_Uy = modTwoNormTaylor Q *
        modTwoNormTaylor artTowerC4_Y ^ (7 + 10 * thetaTowerMu m) *
          modTwoNormTaylor Ξ ^ 2 ^ (m + 3) ∧
      (X : PowerSeries (LaurentSeries (ZMod 2))) ^ 2 ^ (m + 3) ∣
        modTwoNormTaylor Ξ ^ 2 ^ (m + 3) - 1 := by
  obtain ⟨Q, Ξ, hQ1, hΞ1, hQj, hQm, hU⟩ := artTowerC4_gauge m
  have hne : ∀ f : (ZMod 2)⟦X⟧, constantCoeff f = 1 → constantCoeff f ≠ 0 := fun f hf ↦ by
    rw [hf]
    exact one_ne_zero
  have hYq : constantCoeff (artTowerC4_Y ^ (7 + 10 * thetaTowerMu m)) ≠ 0 := by
    rw [map_pow, artTowerC4_Y_constantCoeff, one_pow]
    exact one_ne_zero
  have hΞq : constantCoeff (Ξ ^ 2 ^ (m + 3)) ≠ 0 := by
    rw [map_pow, hΞ1, one_pow]
    exact one_ne_zero
  refine ⟨Q, Ξ, hQ1, hQj, hQm, ?_, artTowerC4_frob_dvd Ξ hΞ1 _⟩
  rw [hU, modTwo_normTaylor_mul _ _ (by rw [map_mul]; exact mul_ne_zero (hne _ hQ1) hYq) hΞq,
    modTwo_normTaylor_mul _ _ (hne _ hQ1) hYq,
    modTwoGauge_normTaylor_pow _ (hne _ artTowerC4_Y_constantCoeff),
    modTwoGauge_normTaylor_pow _ (hne _ hΞ1)]

end Ising3D
