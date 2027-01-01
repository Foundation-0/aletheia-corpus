import Ising.Shared.Theta.Galois.Cyclic
import Ising.Shared.Theta.Integrality.Tower
import Ising.Shared.Theta.Poles.Pole

/-!
# Norms and poles of the theta coordinates

The pole clause of Proposition `prop:theta` of the combined manuscript:
`Π_r u_{n,r} = x^{d(d²-1)/6}` and `pole_∞(u_{n,r}) = (d² - 1)/6` (`d = 2ⁿ`), the pole order of
`x = β` being normalised to one at every place above infinity.

* `combG_theta_norm` (coordinate `z`): `N_{L_n/F₂(z)}(u_{n,r}) = β^{e_n}` for every odd `r`,
  `6 e_n = d³ - d` (`artTowerC4_e_spec`). The `d` theta coordinates of level `n` are Galois
  conjugate (`combG_exists_aut`), so they have the same norm, and their product is `β^{e_n}`
  (`artTowerC4_theta_prod`); `N(u)^d = β^{d e_n}` and Frobenius is injective.
* `combG_theta_pole` (coordinate `y = z/(1+z)`, where the place `x = ∞` becomes `y = ∞`): with
  the library's norm valuation `V = -deg N_{L_N/F₂(y)}` of the unique place of `L_N` above
  `y = ∞` (`artIndep_infty_valuation`), `6 V(ũ_{n,r}) = (d² - 1) V(b)` for the image
  `b = y(1+y)³` of `β`; explicitly `V(ũ_{n,r}) = -4 e_n` and `V(b) = -4d`. The automorphisms
  are transported to `y` by the substitution `Φ` (`combG_trans`).
-/

open PowerSeries

namespace Ising3D

/-! ## Norms of conjugate elements -/

/-- In characteristic two, `x^{2ⁿ} = y^{2ⁿ}` forces `x = y` in `F₂(z)`. -/
theorem combG_pow_two_pow_inj {x y : RatFunc (ZMod 2)} (n : ℕ) (h : x ^ 2 ^ n = y ^ 2 ^ n) :
    x = y := by
  have hchar : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  have e := sub_pow_char_pow (p := 2) (n := n) x y
  rw [h, sub_self] at e
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by positivity)).mp e)

section Norm

variable {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}

/-- Conjugate elements have the same norm: `N(σ x) = N(x)`. -/
theorem combG_norm_ext (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) :
    Algebra.norm (RatFunc (ZMod 2)) (⟨artTower_ext σ x, artTower_ext_mem σ hx⟩ : L) =
      Algebra.norm (RatFunc (ZMod 2)) (⟨x, hx⟩ : L) := by
  have e : (⟨artTower_ext σ x, artTower_ext_mem σ hx⟩ : L) = σ ⟨x, hx⟩ :=
    Subtype.ext (artTower_ext_apply σ hx)
  rw [e, Algebra.norm_eq_of_algEquiv]

/-- **Norm from a product of conjugates.** If `[L : F₂(z)] = 2ⁿ` and `2ⁿ` conjugates `v_ρ` of
`x₀` multiply to `c ∈ F₂(z)`, then `N_{L/F₂(z)}(x₀) = c`. -/
theorem combG_norm_eq_of_prod [FiniteDimensional (RatFunc (ZMod 2)) L] (n : ℕ)
    (hL : Module.finrank (RatFunc (ZMod 2)) L = 2 ^ n) (s : Finset ℕ) (hs : s.card = 2 ^ n)
    (v : ℕ → LaurentSeries (ZMod 2)) {x₀ : LaurentSeries (ZMod 2)} (hx₀ : x₀ ∈ L)
    (hconj : ∀ ρ ∈ s, ∃ σ : L ≃ₐ[RatFunc (ZMod 2)] L, artTower_ext σ x₀ = v ρ)
    (c : RatFunc (ZMod 2))
    (hprod : ∏ ρ ∈ s, v ρ = algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) c) :
    Algebra.norm (RatFunc (ZMod 2)) (⟨x₀, hx₀⟩ : L) = c := by
  classical
  have hv : ∀ ρ ∈ s, v ρ ∈ L := fun ρ hρ ↦ by
    obtain ⟨σ, hσ⟩ := hconj ρ hρ
    rw [← hσ]
    exact artTower_ext_mem σ hx₀
  let w : ℕ → L := fun ρ ↦ if h : ρ ∈ s then ⟨v ρ, hv ρ h⟩ else 1
  have hw : ∀ ρ ∈ s, Algebra.norm (RatFunc (ZMod 2)) (w ρ) =
      Algebra.norm (RatFunc (ZMod 2)) (⟨x₀, hx₀⟩ : L) := by
    intro ρ hρ
    obtain ⟨σ, hσ⟩ := hconj ρ hρ
    have e : w ρ = ⟨artTower_ext σ x₀, artTower_ext_mem σ hx₀⟩ := by
      simp only [w, hρ, ↓reduceDIte, hσ]
    rw [e, combG_norm_ext]
  have hprodL : ∏ ρ ∈ s, w ρ = algebraMap (RatFunc (ZMod 2)) L c := by
    apply Subtype.ext
    rw [show ((∏ ρ ∈ s, w ρ : L) : LaurentSeries (ZMod 2)) = L.val (∏ ρ ∈ s, w ρ) from rfl,
      map_prod]
    rw [← Finset.prod_congr rfl (fun ρ (hρ : ρ ∈ s) ↦ show v ρ = L.val (w ρ) by
      simp only [w, hρ, ↓reduceDIte]; rfl), hprod]
    rfl
  have h := congrArg (Algebra.norm (RatFunc (ZMod 2))) hprodL
  rw [map_prod, Finset.prod_congr rfl hw, Finset.prod_const, hs, Algebra.norm_algebraMap,
    hL] at h
  exact combG_pow_two_pow_inj n h

end Norm

/-! ## The coordinate `z` -/

/-- **Norms of the theta coordinates** (`Π_r u_{n,r} = x^{d(d²-1)/6}` in norm form): for every
odd `r`, `N_{L_n/F₂(z)}(u_{n,r}) = β^{e_n}`, `6 e_n = d³ - d`, `d = 2ⁿ`. -/
theorem combG_theta_norm (n : ℕ) {r : ℤ} (hr : Odd r) :
    Algebra.norm (RatFunc (ZMod 2))
        (⟨thetaTowerU modTwoS n r, artTower_U_mem n hr⟩ : thetaTowerField modTwoS n) =
      modTwoBeta ^ artTowerC4_e n := by
  have := thetaTower_finiteDimensional n
  have hS0 := modTwo_S_spec.2.1
  have h1 : Algebra.norm (RatFunc (ZMod 2)) (⟨thetaTowerU modTwoS n 1, artTower_U_mem n odd_one⟩ :
      thetaTowerField modTwoS n) = modTwoBeta ^ artTowerC4_e n := by
    refine combG_norm_eq_of_prod n (artIndep_tower_finrank n) (thetaTowerOdd n)
      (artTowerC4_odd_card n) (fun ρ ↦ thetaTowerU modTwoS n (ρ : ℤ)) _ ?_ _ ?_
    · intro ρ hρ
      have hρo : Odd (ρ : ℤ) := (Int.odd_natCast ρ).mpr ((thetaTowerField_mem_odd n ρ).mp hρ).2
      obtain ⟨σ, hσ⟩ := combG_exists_aut hρo n
      exact ⟨σ, by rw [hσ n le_rfl, mul_one]⟩
    · rw [artTowerC4_theta_prod modTwoS hS0 n, thetaTowerField_delta, map_pow]
  obtain ⟨σ, hσ⟩ := combG_exists_aut hr n
  have e := combG_norm_ext σ (artTower_U_mem n odd_one)
  simp only [hσ n le_rfl, mul_one] at e
  rw [e, h1]

/-! ## Transport to the coordinate `y` -/

section Trans

variable (n : ℕ) (σ : thetaTowerField modTwoS n ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n)

/-- The conjugate `Φ ∘ σ ∘ Φ` of an automorphism of `L_n^{(z)}`, as an algebra endomorphism of
`L_n^{(y)} = artTower_Ly n`. -/
noncomputable def combG_transHom :
    artTower_Ly n →ₐ[RatFunc (ZMod 2)] artTower_Ly n where
  toFun x := ⟨artTower_PhiL (artTower_ext σ (artTower_PhiL x)), (artTowerC4I_mem_Ly n _).mpr (by
    rw [artTower_PhiL_invol]
    exact artTower_ext_mem σ ((artTowerC4I_mem_Ly n x).mp x.2))⟩
  map_one' := Subtype.ext (by
    show artTower_PhiL (artTower_ext σ (artTower_PhiL 1)) = 1
    rw [map_one, combG_ext_one, map_one])
  map_mul' x y := Subtype.ext (by
    show artTower_PhiL (artTower_ext σ (artTower_PhiL ((x : LaurentSeries (ZMod 2)) * y))) =
      artTower_PhiL (artTower_ext σ (artTower_PhiL x)) *
        artTower_PhiL (artTower_ext σ (artTower_PhiL y))
    rw [map_mul, artTower_ext_mul σ ((artTowerC4I_mem_Ly n x).mp x.2)
      ((artTowerC4I_mem_Ly n y).mp y.2), map_mul])
  map_zero' := Subtype.ext (by
    show artTower_PhiL (artTower_ext σ (artTower_PhiL 0)) = 0
    rw [map_zero, artTower_ext_zero, map_zero])
  map_add' x y := Subtype.ext (by
    show artTower_PhiL (artTower_ext σ (artTower_PhiL ((x : LaurentSeries (ZMod 2)) + y))) =
      artTower_PhiL (artTower_ext σ (artTower_PhiL x)) +
        artTower_PhiL (artTower_ext σ (artTower_PhiL y))
    rw [map_add, artTower_ext_add σ ((artTowerC4I_mem_Ly n x).mp x.2)
      ((artTowerC4I_mem_Ly n y).mp y.2), map_add])
  commutes' r := Subtype.ext (by
    show artTower_PhiL (artTower_ext σ (artTower_PhiL
      (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r))) =
        algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r
    obtain ⟨r', hr'⟩ := IntermediateField.mem_bot.mp (artTower_PhiL_bot r)
    rw [← hr', artTower_ext_algebraMap, hr', artTower_PhiL_invol])

/-- The transported automorphism `Φ σ Φ` of `L_n^{(y)}`. -/
noncomputable def combG_trans :
    artTower_Ly n ≃ₐ[RatFunc (ZMod 2)] artTower_Ly n :=
  AlgEquiv.ofBijective (combG_transHom n σ) (AlgHom.bijective _)

/-- The transported automorphism acts by `x ↦ Φ(σ(Φ(x)))`. -/
theorem combG_trans_ext {x : LaurentSeries (ZMod 2)} (hx : x ∈ artTower_Ly n) :
    artTower_ext (combG_trans n σ) x = artTower_PhiL (artTower_ext σ (artTower_PhiL x)) := by
  rw [artTower_ext_apply _ hx]
  rfl

end Trans

/-- **Norms of the theta coordinates in `y`**: `N_{L_N/F₂(y)}(ũ_{n,r}) = (y(1+y)³)^{e_n}` for
every odd `r`, where `ũ_{n,r} = u_{n,r}(s̃) = Φ(u_{n,r})`. -/
theorem combG_theta_norm_y (n : ℕ) {r : ℤ} (hr : Odd r) :
    Algebra.norm (RatFunc (ZMod 2))
        (⟨thetaTowerU artTowerC4_s n r, artTowerC4_U_mem n hr⟩ : artTower_Ly n) =
      (RatFunc.X * (1 + RatFunc.X) ^ 3) ^ artTowerC4_e n := by
  have hS0 := modTwo_S_spec.2.1
  have hconj : ∀ {c : ℤ}, Odd c → ∃ σ : artTower_Ly n ≃ₐ[RatFunc (ZMod 2)] artTower_Ly n,
      artTower_ext σ (thetaTowerU artTowerC4_s n 1) = thetaTowerU artTowerC4_s n c := by
    intro c hc
    obtain ⟨σ, hσ⟩ := combG_exists_aut hc n
    refine ⟨combG_trans n σ, ?_⟩
    rw [combG_trans_ext n σ (artTowerC4_U_mem n odd_one), artTowerC4_U_eq, artTowerC4_U_eq,
      artTower_PhiL_invol, hσ n le_rfl, mul_one]
  have h1 : Algebra.norm (RatFunc (ZMod 2))
      (⟨thetaTowerU artTowerC4_s n 1, artTowerC4_U_mem n odd_one⟩ : artTower_Ly n) =
        (RatFunc.X * (1 + RatFunc.X) ^ 3) ^ artTowerC4_e n := by
    refine combG_norm_eq_of_prod n (artIndep_S_basis n).1 (thetaTowerOdd n)
      (artTowerC4_odd_card n) (fun ρ ↦ thetaTowerU artTowerC4_s n (ρ : ℤ)) _ ?_ _ ?_
    · intro ρ hρ
      exact hconj ((Int.odd_natCast ρ).mpr ((thetaTowerField_mem_odd n ρ).mp hρ).2)
    · simp only [artTowerC4_U_eq]
      rw [← map_prod, artTowerC4_theta_prod modTwoS hS0 n, thetaTowerField_delta, map_pow,
        artTowerC4I_PhiL_beta, artTowerC4I_b, map_pow]
  obtain ⟨σ, hσ⟩ := hconj hr
  have e := combG_norm_ext σ (artTowerC4_U_mem n odd_one)
  simp only [hσ] at e
  rw [e, h1]

/-- **Pole of the theta coordinates at infinity (Proposition `prop:theta`).** In the coordinate
`y`, with the norm valuation `V = -deg N_{L_N/F₂(y)}` of the unique place of `L_N` above `y = ∞`
(`artIndep_infty_valuation`), every theta coordinate of level `n` (`d = 2ⁿ`) has
`V(ũ_{n,r}) = -4 e_n` and `V(b) = -4d` for `b = y(1+y)³ = Φ(x)`; hence
`6 V(ũ_{n,r}) = (d² - 1) V(b)`, i.e. `pole(u_{n,r}) = (d² - 1)/6` when the pole of `x` is
normalised to one. -/
theorem combG_theta_pole (n : ℕ) {r : ℤ} (hr : Odd r) :
    artTowerC3_V (artTower_Ly n) (thetaTowerU artTowerC4_s n r) = -(4 * artTowerC4_e n) ∧
      artTowerC3_V (artTower_Ly n) artTowerC4I_b = -(4 * 2 ^ n) ∧
      6 * artTowerC3_V (artTower_Ly n) (thetaTowerU artTowerC4_s n r) =
        (4 ^ n - 1) * artTowerC3_V (artTower_Ly n) artTowerC4I_b := by
  have hb : artTowerC4I_b ∈ artTower_Ly n := IntermediateField.algebraMap_mem _ _
  have hU : artTowerC3_V (artTower_Ly n) (thetaTowerU artTowerC4_s n r) =
      -(4 * artTowerC4_e n) := by
    rw [artTowerC3_V_def _ (artTowerC4_U_mem n hr), combG_theta_norm_y n hr,
      artTowerC4_intDegree_pow, artTowerC4_intDegree_b]
    ring
  have hB : artTowerC3_V (artTower_Ly n) artTowerC4I_b = -(4 * 2 ^ n) := by
    rw [artTowerC3_V_def _ hb]
    have e : (⟨artTowerC4I_b, hb⟩ : artTower_Ly n) = algebraMap (RatFunc (ZMod 2)) (artTower_Ly n)
        (RatFunc.X * (1 + RatFunc.X) ^ 3) := rfl
    rw [e, artTowerC4_norm_algebraMap, (artIndep_S_basis n).1, artTowerC4_intDegree_b]
    push_cast
    ring
  refine ⟨hU, hB, ?_⟩
  rw [hU, hB]
  have h := artTowerC4_e_spec n
  have h' : (6 : ℤ) * artTowerC4_e n + 2 ^ n = 8 ^ n := by exact_mod_cast h
  have h8 : (8 : ℤ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  linear_combination (-4) * h' + (-4) * h8

end Ising3D
