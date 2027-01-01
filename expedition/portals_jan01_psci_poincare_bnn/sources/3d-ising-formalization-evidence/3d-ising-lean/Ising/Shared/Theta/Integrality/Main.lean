import Ising.Shared.Theta.Integrality.Local

/-!
# Stage C4 (integrality, part 8): `S_j` is integral over `F₂[y]`

Proposition 6.3 of the article (integrality). Write `S_j = π^j D^{[j]} h / h` with `h ∈ L_N` good
(`artTowerC4I_S_formula`, `π = y(1+y)`), and let `P` be the minimal polynomial of `S_j` over
`F₂(y)`. Since `L_N/F₂(y)` is Galois (`artTowerC4I_isGalois`), `P` splits in `L_N` and its roots
are the conjugates `ι_c(S_j) = π^j D^{[j]} ι_c(h) / ι_c(h)`; so are the roots of `P(1 + y, T)`,
`τ(ι_c(S_j))`. Every coefficient `r` of `P` therefore satisfies

* `r ∈ F₂[[y]]` and `r(1 + y) ∈ F₂[[y]]` (local Hasse estimate `artTowerC4I_jet_local`): no pole
  at `y = 0` or `y = 1`;
* `π^k r` is integral over `F₂[y]` for some `k` (`S_j ∈ R` and the conjugates of elements of `R`
  lie in `R`): no pole elsewhere;

hence `r ∈ F₂[y]` (`artTowerC4I_rat_mem`), and `P` lifts to a monic polynomial over `F₂[y]`
(`artTowerC4I_S_integral`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-! ## Rational functions without poles -/

/-- `π = y(1+y)` as a rational function. -/
noncomputable def artTowerC4I_piK : 𝔽 := algebraMap 𝔸 𝔽 artTowerC4I_piP

/-- `π` in `F₂((y))` through `F₂(y)`. -/
theorem artTowerC4I_pi_K : algebraMap 𝔽 Ω artTowerC4I_piK = artTowerC4I_pi := by
  rw [artTowerC4I_piK, artTowerC4I_pi, IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω]

/-- `π ≠ 0` in `F₂(y)`. -/
theorem artTowerC4I_piK_ne_zero : artTowerC4I_piK ≠ 0 := by
  intro h
  apply artTowerC4I_pi_ne_zero
  rw [← artTowerC4I_pi_K, h, map_zero]

/-- If `p = π^k r` and `r ∈ F₂[[y]]`, then `y^k ∣ p`. -/
theorem artTowerC4I_X_pow_dvd {k : ℕ} {r : 𝔽} {p : 𝔸}
    (hp : algebraMap 𝔸 𝔽 p = artTowerC4I_piK ^ k * r)
    (hr : algebraMap 𝔽 Ω r ∈ artTowerC4I_PS) : Polynomial.X ^ k ∣ p := by
  obtain ⟨s, hs⟩ := hr
  have h1 : HahnSeries.ofPowerSeries ℤ (ZMod 2) (p : (ZMod 2)⟦X⟧) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (X ^ k * ((1 + X) ^ k * s)) := by
    rw [RatFunc.coe_coe, RatFunc.coePolynomial_eq_algebraMap, hp, map_mul, map_pow,
      artTowerC4I_pi_K, ← hs, ← artTowerC4I_pi_coe,
      ← map_pow, ← map_mul, mul_pow, mul_assoc]
  have h2 := HahnSeries.ofPowerSeries_injective h1
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [← Polynomial.coeff_coe, h2, coeff_X_pow_mul']
  simp only [show ¬ k ≤ d by omega, ↓reduceIte]

/-- `(X + 1) ∘ (X + 1) = X` and `π(1 + y) = π`. -/
theorem artTowerC4I_piP_comp :
    artTowerC4I_piP.comp (Polynomial.X + 1) = artTowerC4I_piP := by
  have h2 : (1 + 1 : 𝔸) = 0 := by
    rw [← Polynomial.C_1, ← Polynomial.C_add, show (1 + 1 : ZMod 2) = 0 from rfl, Polynomial.C_0]
  rw [artTowerC4I_piP, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.X_comp]
  linear_combination (Polynomial.X + 1 : 𝔸) * h2

/-- **A rational function without poles at finite places is a polynomial**: if `r ∈ F₂[[y]]`,
`r(1 + y) ∈ F₂[[y]]` and `π^k r` is integral over `F₂[y]`, then `r ∈ F₂[y]`. -/
theorem artTowerC4I_rat_mem (r : 𝔽) (h1 : algebraMap 𝔽 Ω r ∈ artTowerC4I_PS)
    (h2 : algebraMap 𝔽 Ω r ∈ artTowerC4I_R)
    (h3 : algebraMap 𝔽 Ω (artTowerC4I_alpha r) ∈ artTowerC4I_PS) :
    ∃ q : 𝔸, algebraMap 𝔸 𝔽 q = r := by
  obtain ⟨k, hk⟩ := h2
  have hk' : IsIntegral 𝔸 (artTowerC4I_piK ^ k * r) := by
    refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom 𝔸 𝔽 Ω)
      (algebraMap 𝔽 Ω).injective).mp ?_
    rw [IsScalarTower.coe_toAlgHom', map_mul, map_pow, artTowerC4I_pi_K]
    exact hk
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hk'
  have hX : Polynomial.X ^ k ∣ p := artTowerC4I_X_pow_dvd hp h1
  have hX1 : (Polynomial.X + 1) ^ k ∣ p := by
    have hp' : algebraMap 𝔸 𝔽 (p.comp (Polynomial.X + 1)) =
        artTowerC4I_piK ^ k * artTowerC4I_alpha r := by
      rw [← artTowerC4I_alpha_poly, hp, map_mul, map_pow, artTowerC4I_piK,
        artTowerC4I_alpha_poly, artTowerC4I_piP_comp]
    obtain ⟨q, hq⟩ := artTowerC4I_X_pow_dvd hp' h3
    refine ⟨q.comp (Polynomial.X + 1), ?_⟩
    rw [← artTowerC4I_comp_comp p, hq, Polynomial.mul_comp, Polynomial.X_pow_comp]
  have hcop : IsCoprime (Polynomial.X ^ k : 𝔸) ((Polynomial.X + 1) ^ k) := by
    refine IsCoprime.pow ⟨1, 1, ?_⟩
    have h2 : (1 + 1 : 𝔸) = 0 := by
      rw [← Polynomial.C_1, ← Polynomial.C_add, show (1 + 1 : ZMod 2) = 0 from rfl,
        Polynomial.C_0]
    linear_combination (Polynomial.X : 𝔸) * h2
  obtain ⟨q, hq⟩ := hcop.mul_dvd hX hX1
  refine ⟨q, ?_⟩
  have hpk : artTowerC4I_piK ^ k ≠ 0 := pow_ne_zero _ artTowerC4I_piK_ne_zero
  apply mul_left_cancel₀ hpk
  rw [← hp, hq, ← mul_pow, map_mul, map_pow, artTowerC4I_piK, artTowerC4I_piP, add_comm 1]

/-! ## Conjugates of the cleared jets -/

/-- If `ψ` is a ring homomorphism on `L_N` commuting with the Hasse derivatives and fixing `π`,
then `ψ(π^j D^{[j]} h / h) = π^j D^{[j]} ψ(h) / ψ(h)` is a power series. -/
theorem artTowerC4I_image_PS {n : ℕ} {ψ : Ω → Ω} (hψ : artTowerC4I_HomOn (artTower_Ly n) ψ)
    (hc : artTowerC4I_Comm (artTower_Ly n) ψ) (hπ : ψ artTowerC4I_pi = artTowerC4I_pi)
    {h : Ω} (hL : h ∈ artTower_Ly n) (h0 : h ≠ 0) (j : ℕ) :
    ψ (artTowerC4I_pi ^ j * (artTowerC4I_D j h * h⁻¹)) ∈ artTowerC4I_PS := by
  have hπL : artTowerC4I_pi ∈ artTower_Ly n := by
    rw [← artTowerC4I_pi_K]
    exact IntermediateField.algebraMap_mem _ _
  have hDL := artTowerC4I_hasse n hL j
  rw [hψ.2.2 _ (pow_mem hπL j) _ (mul_mem hDL (inv_mem hL)), artTowerC4I_HomOn_pow hψ hπL, hπ,
    hψ.2.2 _ hDL _ (inv_mem hL), artTowerC4I_HomOn_inv hψ hL, hc h hL j]
  refine artTowerC4I_jet_local ?_ j
  intro h1
  have := hψ.2.2 _ hL _ (inv_mem hL)
  rw [mul_inv_cancel₀ h0, hψ.1, h1, zero_mul] at this
  exact one_ne_zero this

/-- `τ ∘ ι_c` is a ring homomorphism on `L_N` commuting with the Hasse derivatives. -/
theorem artTowerC4I_tau_iota (n : ℕ) {c : ℤ} (hc : Odd c) :
    artTowerC4I_HomOn (artTower_Ly n) (artTowerC4I_tau n ∘ artTowerC4I_iota n c) ∧
      artTowerC4I_Comm (artTower_Ly n) (artTowerC4I_tau n ∘ artTowerC4I_iota n c) := by
  have hι := artTowerC4I_iota_homOn n hc
  have hτ := artTowerC4I_tau_homOn n
  have hm := fun {x} (hx : x ∈ artTower_Ly n) ↦ artTowerC4I_iota_mem n hc hx
  refine ⟨⟨?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩, fun x hx j ↦ ?_⟩
  · simp only [Function.comp_apply, hι.1, hτ.1]
  · simp only [Function.comp_apply]
    rw [hι.2.1 x hx y hy, hτ.2.1 _ (hm hx) _ (hm hy)]
  · simp only [Function.comp_apply]
    rw [hι.2.2 x hx y hy, hτ.2.2 _ (hm hx) _ (hm hy)]
  · simp only [Function.comp_apply]
    rw [artTowerC4I_iota_comm n hc x hx j, artTowerC4I_tau_comm n _ (hm hx) j]

/-- `α(π) = π`. -/
theorem artTowerC4I_alpha_pi : artTowerC4I_alpha artTowerC4I_piK = artTowerC4I_piK := by
  rw [artTowerC4I_piK, artTowerC4I_alpha_poly, artTowerC4I_piP_comp]

/-- `τ(π) = π`. -/
theorem artTowerC4I_tau_pi (n : ℕ) : artTowerC4I_tau n artTowerC4I_pi = artTowerC4I_pi := by
  rw [← artTowerC4I_pi_K, artTowerC4I_tau_bot, artTowerC4I_alpha_pi]

/-- `ι_c(π) = π`. -/
theorem artTowerC4I_iota_pi (n : ℕ) {c : ℤ} (hc : Odd c) :
    artTowerC4I_iota n c artTowerC4I_pi = artTowerC4I_pi :=
  artTowerC4I_iota_bot n hc (by rw [← artTowerC4I_pi_K]; exact IntermediateField.algebraMap_mem _ _)

/-- `τ` as a ring homomorphism `L_N → F₂((y))`. -/
noncomputable def artTowerC4I_tauL (n : ℕ) : artTower_Ly n →+* Ω where
  toFun x := artTowerC4I_tau n x
  map_one' := (artTowerC4I_tau_homOn n).1
  map_mul' x y := (artTowerC4I_tau_homOn n).2.2 x x.2 y y.2
  map_zero' := artTowerC4I_HomOn_zero (artTowerC4I_tau_homOn n)
  map_add' x y := (artTowerC4I_tau_homOn n).2.1 x x.2 y y.2

/-- Automorphisms of `L_N` preserve `R`. -/
theorem artTowerC4I_gal_R (n : ℕ) (σ : artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) (x : artTower_Ly n)
    (hx : (x : Ω) ∈ artTowerC4I_R) : ((σ x : artTower_Ly n) : Ω) ∈ artTowerC4I_R := by
  obtain ⟨k, hk⟩ := hx
  set ι : artTower_Ly n →ₐ[𝔸] Ω := (IsScalarTower.toAlgHom 𝔽 (artTower_Ly n) Ω).restrictScalars 𝔸
  have hι : ∀ y : artTower_Ly n, ι y = (y : Ω) := fun y ↦ rfl
  have hinj : Function.Injective ι := fun a b h ↦ Subtype.ext h
  set πL : artTower_Ly n := algebraMap 𝔽 (artTower_Ly n) artTowerC4I_piK
  have hπL : (πL : Ω) = artTowerC4I_pi := artTowerC4I_pi_K
  have h1 : IsIntegral 𝔸 (πL ^ k * x) := by
    refine (isIntegral_algHom_iff ι hinj).mp ?_
    rw [hι]
    push_cast
    rw [hπL]
    exact hk
  have h2 := h1.map ((σ : artTower_Ly n →ₐ[𝔽] artTower_Ly n).restrictScalars 𝔸)
  have h3 := h2.map ι
  refine ⟨k, ?_⟩
  rw [hι] at h3
  have e : (((σ : artTower_Ly n →ₐ[𝔽] artTower_Ly n).restrictScalars 𝔸 (πL ^ k * x) :
      artTower_Ly n) : Ω) = artTowerC4I_pi ^ k * ((σ x : artTower_Ly n) : Ω) := by
    rw [AlgHom.restrictScalars_apply, map_mul, map_pow, AlgHom.commutes]
    push_cast
    rw [artTowerC4I_pi_K]
  rwa [e] at h3

/-! ## The integrality theorem -/

/-- **Proposition 6.3 (integrality).** Each cleared jet `S_j` is integral over `F₂[y]`. -/
theorem artTowerC4I_S_integral (j : ℕ) :
    ∃ Q : Polynomial 𝔸, Q.Monic ∧
      Q.eval₂ ((algebraMap 𝔽 Ω).comp (algebraMap 𝔸 𝔽)) (artTower_S j) = 0 := by
  obtain ⟨n, h, hL, hgood, hS⟩ := artTowerC4I_S_formula j
  have hgal := artTowerC4I_isGalois n
  have hπL : artTowerC4I_pi ∈ artTower_Ly n := by
    rw [← artTowerC4I_pi_K]
    exact IntermediateField.algebraMap_mem _ _
  have hSL : artTower_S j ∈ artTower_Ly n := by
    rw [hS]
    exact mul_mem (pow_mem hπL j) (mul_mem (artTowerC4I_hasse n hL j) (inv_mem hL))
  have hSR : artTower_S j ∈ artTowerC4I_R := by
    rw [hS]
    exact mul_mem (pow_mem (artTowerC4I_HR_le artTowerC4I_good_pi.1) j)
      (mul_mem (hgood.1 j) hgood.2.2)
  set x : artTower_Ly n := ⟨artTower_S j, hSL⟩ with hxdef
  have hint : IsIntegral 𝔽 x := Algebra.IsIntegral.isIntegral x
  set P := minpoly 𝔽 x with hPdef
  have hPm : P.Monic := minpoly.monic hint
  have hsplit : (P.map (algebraMap 𝔽 (artTower_Ly n))).Splits :=
    (IsGalois.to_normal (F := 𝔽) (E := artTower_Ly n)).splits x
  -- the roots are the conjugates `ι_c(S_j)`
  have hroot : ∀ ρ ∈ (P.map (algebraMap 𝔽 (artTower_Ly n))).roots, ∃ c : ℤ, Odd c ∧
      ∃ σ : artTower_Ly n ≃ₐ[𝔽] artTower_Ly n, σ x = ρ ∧
        (ρ : Ω) = artTowerC4I_iota n c (artTower_S j) := by
    intro ρ hρ
    have hρ' : Polynomial.aeval ρ P = 0 := by
      rw [Polynomial.mem_roots_map (minpoly.ne_zero hint)] at hρ
      rwa [Polynomial.aeval_def]
    have hmin : minpoly 𝔽 ρ = minpoly 𝔽 x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hρ' hPm).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (artTower_Ly n)).mp hmin
    obtain ⟨c, hc, hσc⟩ := artTowerC4I_gal_eq n σ
    have hσ' : σ x = ρ := hσ
    refine ⟨c, hc, σ, hσ', ?_⟩
    rw [← hσ']
    exact hσc x
  -- the roots lie in `F₂[[y]] ∩ R` and their images under `τ` in `F₂[[y]]`
  have hrootPS : ∀ ρ ∈ (P.map (algebraMap 𝔽 (artTower_Ly n))).roots,
      (ρ : Ω) ∈ artTowerC4I_PS ⊓ artTowerC4I_R ∧ artTowerC4I_tauL n ρ ∈ artTowerC4I_PS := by
    intro ρ hρ
    obtain ⟨c, hc, σ, hσ, hρc⟩ := hroot ρ hρ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hρc, hS]
      exact artTowerC4I_image_PS (artTowerC4I_iota_homOn n hc) (artTowerC4I_iota_comm n hc)
        (artTowerC4I_iota_pi n hc) hL hgood.2.1 j
    · rw [← hσ]
      exact artTowerC4I_gal_R n σ x hSR
    · obtain ⟨h1, h2⟩ := artTowerC4I_tau_iota n hc
      show artTowerC4I_tau n (ρ : Ω) ∈ _
      rw [hρc, hS]
      exact artTowerC4I_image_PS h1 h2 (by
        simp only [Function.comp_apply, artTowerC4I_iota_pi n hc, artTowerC4I_tau_pi]) hL
        hgood.2.1 j
  -- coefficients of `P` in `F₂[[y]] ∩ R`
  set T : Subring (artTower_Ly n) :=
    (artTowerC4I_PS ⊓ artTowerC4I_R).comap (algebraMap (artTower_Ly n) Ω)
  have hlift := hsplit.mem_lift_of_roots_mem_range (hPm.map _) T.subtype
    fun ρ hρ ↦ ⟨⟨ρ, (hrootPS ρ hρ).1⟩, rfl⟩
  have hC1 : ∀ k, algebraMap 𝔽 Ω (P.coeff k) ∈ artTowerC4I_PS ⊓ artTowerC4I_R := by
    intro k
    rw [Polynomial.lifts_iff_coeff_lifts] at hlift
    obtain ⟨t, ht⟩ := hlift k
    rw [Polynomial.coeff_map] at ht
    have := t.2
    rw [Subring.mem_comap, show (t : artTower_Ly n) = algebraMap 𝔽 _ (P.coeff k) from ht,
      ← IsScalarTower.algebraMap_apply] at this
    exact this
  -- coefficients of `P(1 + y, T)` in `F₂[[y]]`
  have hC2 : ∀ k, algebraMap 𝔽 Ω (artTowerC4I_alpha (P.coeff k)) ∈ artTowerC4I_PS := by
    intro k
    have hprod := hsplit.eq_prod_roots_of_monic (hPm.map _)
    have hmap : (P.map (algebraMap 𝔽 (artTower_Ly n))).map (artTowerC4I_tauL n) ∈
        Polynomial.lifts artTowerC4I_PS.subtype := by
      rw [hprod, Polynomial.map_multiset_prod, Multiset.map_map,
        Polynomial.lifts_iff_liftsRing]
      refine Subring.multiset_prod_mem _ _ fun g hg ↦ ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hg
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Subring.sub_mem _ (Polynomial.X_mem_lifts _)
        (Polynomial.C'_mem_lifts ⟨⟨_, (hrootPS ρ hρ).2⟩, rfl⟩)
    rw [Polynomial.lifts_iff_coeff_lifts] at hmap
    obtain ⟨t, ht⟩ := hmap k
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at ht
    have e : artTowerC4I_tauL n (algebraMap 𝔽 (artTower_Ly n) (P.coeff k)) =
        algebraMap 𝔽 Ω (artTowerC4I_alpha (P.coeff k)) := by
      show artTowerC4I_tau n (algebraMap 𝔽 Ω (P.coeff k)) = _
      exact artTowerC4I_tau_bot n _
    rw [← e, ← ht]
    exact t.2
  -- the coefficients are polynomials
  have hcoeff : ∀ k, P.coeff k ∈ Set.range (algebraMap 𝔸 𝔽) := fun k ↦
    artTowerC4I_rat_mem _ (hC1 k).1 (hC1 k).2 (hC2 k)
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts P).mpr hcoeff) hPm
  refine ⟨Q, hQm, ?_⟩
  rw [← Polynomial.eval₂_map, hQ]
  have h1 := minpoly.aeval 𝔽 x
  rw [Polynomial.aeval_def] at h1
  have h2 := congrArg (algebraMap (artTower_Ly n) Ω) h1
  rw [Polynomial.hom_eval₂, map_zero, ← IsScalarTower.algebraMap_eq] at h2
  exact h2

end Ising3D
