import Ising.Shared.Theta.Growth.Jets

/-!
# Stage C0 and C2'': the coordinate `y = z/(1+z)` and the bases `S_j`

Proposition 5.3 of the article on the cubic Ising model in the coordinate `y`: for
`U(y) = 𝔍(y/(1+y))⁷` the field `L_N = F₂(y)(a_j(U) : j < N)`, `N = 2ⁿ`, has degree `N` over
`F₂(y)`, and the cleared jets `S_j = [y(1+y)]^j a_j(U)`, `j < N`, form a basis
(`artIndep_S_basis`). Here the Laurent variable is called `y` and `RatFunc (ZMod 2)` is `F₂(y)`.

Copies of the skeleton definitions `artIndepPhi`, `artIndepUy`, `artIndepS`, `artIndepLy` carry
the prefix `artTower_` (`artTower_Phi`, `artTower_Uy`, `artTower_S`, `artTower_Ly`).

* Stage C0 (transport): `φ(y) = y/(1+y)` is an involution of `F₂⟦y⟧` (`artTower_Phi_invol`); the
  substitution `f ↦ f ∘ φ` extends to an involutive field automorphism `artTower_PhiL` of
  `F₂((y))` (`IsFractionRing.lift`) that preserves `F₂(y)` (`artTower_PhiL_bot`: the subfield of
  `F₂(y)` mapped into `F₂(y)` contains `y`, hence everything).
* The chain rule `modTwoJets_chain` for `f ∘ φ` (`artTower_jet_comp`): `a_j(f ∘ φ)` is an
  `F₂(y)`-combination of `Φ(a_k(f))`, `k ≤ j`, since the normalised Taylor series of `φ` has
  rational coefficients (`artTower_tauPhi_coeffsIn`).
* Applied to `f = 𝔍⁷` and, as `φ ∘ φ = y`, to `f = U`: the spans of `a_j(U)` and of
  `Φ(a_j(𝔍⁷))`, `j < N`, coincide; the latter are independent (`artIndep_jet_basis`), so the
  `a_j(U)` are a basis of this span, which equals `Φ(L_n) ⊇ L_N`.
-/

open PowerSeries

namespace Ising3D

/-! ## The coordinate change -/

/-- `φ(y) = y/(1 + y)`, an involution of `F₂⟦y⟧` in characteristic two (skeleton
`artIndepPhi`). -/
noncomputable def artTower_Phi : (ZMod 2)⟦X⟧ := X * (1 + X)⁻¹

/-- The actual unit `U(y) = 𝔍(y/(1+y))⁷` in the coordinate `y` (skeleton `artIndepUy`). -/
noncomputable def artTower_Uy : (ZMod 2)⟦X⟧ := modTwoComp (modTwoJz ^ 7) artTower_Phi

/-- The cleared jets `S_j = [y(1+y)]^j a_j(U)` of Proposition 5.3 (skeleton `artIndepS`). -/
noncomputable def artTower_S (j : ℕ) : LaurentSeries (ZMod 2) :=
  ((X * (1 + X) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ j * modTwoJet artTower_Uy j

/-- The field `L_N`, `N = 2ⁿ`, in the coordinate `y`: the field generated over `F₂(y)` by the
first `N` jets of `U` (skeleton `artIndepLy`). -/
noncomputable def artTower_Ly (n : ℕ) :
    IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  modTwoJetField artTower_Uy (2 ^ n)

/-- `(1 + y)(1 + y)⁻¹ = 1` in `F₂⟦y⟧`. -/
theorem artTower_one_add_X_mul_inv : (1 + X : (ZMod 2)⟦X⟧) * (1 + X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- `φ(0) = 0`. -/
theorem artTower_Phi_constantCoeff : constantCoeff artTower_Phi = 0 := by
  simp [artTower_Phi]

/-- `φ (1 + y) = y`. -/
theorem artTower_Phi_mul : artTower_Phi * (1 + X) = X := by
  rw [artTower_Phi, mul_assoc, mul_comm (1 + X)⁻¹, artTower_one_add_X_mul_inv, mul_one]

/-- `φ ≠ 0`. -/
theorem artTower_Phi_ne_zero : artTower_Phi ≠ 0 := by
  intro h
  have := artTower_Phi_mul
  rw [h, zero_mul] at this
  exact X_ne_zero this.symm

/-- **`φ` is an involution**: `φ(φ(y)) = y` in characteristic two. -/
theorem artTower_Phi_invol : modTwoComp artTower_Phi artTower_Phi = X := by
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := CharTwo.two_eq_zero
  set ψ := modTwoSubstHom artTower_Phi artTower_Phi_constantCoeff with hψ
  have hψX : ψ X = artTower_Phi := modTwoSubstHom_X _ _
  have h1 : ψ artTower_Phi * (1 + artTower_Phi) = artTower_Phi := by
    have := congrArg ψ artTower_Phi_mul
    rwa [map_mul, map_add, map_one, hψX] at this
  have h3 : (1 + artTower_Phi) * (1 + X) = 1 := by
    linear_combination artTower_Phi_mul + X * h2
  rw [modTwoComp, ← modTwoSubstHom_apply artTower_Phi artTower_Phi_constantCoeff, ← hψ]
  calc ψ artTower_Phi = ψ artTower_Phi * ((1 + artTower_Phi) * (1 + X)) := by rw [h3, mul_one]
    _ = X := by rw [← mul_assoc, h1, artTower_Phi_mul]

/-- `f ∘ φ ∘ φ = f`. -/
theorem artTower_comp_Phi_Phi (f : (ZMod 2)⟦X⟧) :
    modTwoComp (modTwoComp f artTower_Phi) artTower_Phi = f := by
  have hs : HasSubst artTower_Phi := HasSubst.of_constantCoeff_zero' artTower_Phi_constantCoeff
  rw [modTwoComp, modTwoComp, subst_comp_subst_apply hs hs]
  have h := artTower_Phi_invol
  rw [modTwoComp] at h
  rw [h]
  exact X_subst f

/-- `U ∘ φ = 𝔍⁷`. -/
theorem artTower_Uy_comp : modTwoComp artTower_Uy artTower_Phi = modTwoJz ^ 7 :=
  artTower_comp_Phi_Phi _

/-! ## The substitution automorphism of `F₂((y))` -/

/-- The substitution `f ↦ f ∘ φ` from `F₂⟦y⟧` to `F₂((y))`. -/
noncomputable def artTower_PhiG : (ZMod 2)⟦X⟧ →+* LaurentSeries (ZMod 2) :=
  (HahnSeries.ofPowerSeries ℤ (ZMod 2)).comp
    (modTwoSubstHom artTower_Phi artTower_Phi_constantCoeff)

/-- The substitution `f ↦ f ∘ φ` is injective (it is an involution on `F₂⟦y⟧`). -/
theorem artTower_PhiG_injective : Function.Injective artTower_PhiG := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : modTwoComp f artTower_Phi = 0 := by
    have : HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp f artTower_Phi) = 0 := by
      rw [← hf, artTower_PhiG, RingHom.comp_apply, modTwoSubstHom_apply]
      rfl
    exact HahnSeries.ofPowerSeries_injective (this.trans (map_zero _).symm)
  rw [← artTower_comp_Phi_Phi f, h1]
  rw [modTwoComp, ← modTwoSubstHom_apply artTower_Phi artTower_Phi_constantCoeff, map_zero]

/-- **The substitution automorphism** `Φ : F₂((y)) → F₂((y))`, `Φ(f) = f ∘ φ`. -/
noncomputable def artTower_PhiL : LaurentSeries (ZMod 2) →+* LaurentSeries (ZMod 2) :=
  IsFractionRing.lift (A := (ZMod 2)⟦X⟧) artTower_PhiG_injective

/-- `Φ` on power series is the substitution `f ↦ f ∘ φ`. -/
theorem artTower_PhiL_coe (f : (ZMod 2)⟦X⟧) :
    artTower_PhiL (HahnSeries.ofPowerSeries ℤ (ZMod 2) f) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp f artTower_Phi) := by
  have h := IsFractionRing.lift_algebraMap (K := LaurentSeries (ZMod 2))
    artTower_PhiG_injective f
  rw [LaurentSeries.coe_algebraMap] at h
  rw [artTower_PhiL, h, artTower_PhiG, RingHom.comp_apply, modTwoSubstHom_apply]
  rfl

/-- `Φ` is an involution. -/
theorem artTower_PhiL_invol (x : LaurentSeries (ZMod 2)) : artTower_PhiL (artTower_PhiL x) = x := by
  have h : artTower_PhiL.comp artTower_PhiL = RingHom.id _ := by
    refine IsFractionRing.ringHom_ext (A := (ZMod 2)⟦X⟧) fun f ↦ ?_
    rw [RingHom.comp_apply, RingHom.id_apply, LaurentSeries.coe_algebraMap, artTower_PhiL_coe,
      artTower_PhiL_coe, artTower_comp_Phi_Phi]
  exact congrArg (fun F : LaurentSeries (ZMod 2) →+* LaurentSeries (ZMod 2) ↦ F x) h

/-- `Φ` is injective. -/
theorem artTower_PhiL_injective : Function.Injective artTower_PhiL :=
  Function.LeftInverse.injective artTower_PhiL_invol

/-- `Φ(y) = y/(1 + y)`. -/
theorem artTower_PhiL_X :
    artTower_PhiL (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) (RatFunc.X * (1 + RatFunc.X)⁻¹) := by
  have hcoe : HahnSeries.ofPowerSeries ℤ (ZMod 2) ((1 + X : (ZMod 2)⟦X⟧)⁻¹) =
      (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← HahnSeries.ofPowerSeries_X, ← map_one (HahnSeries.ofPowerSeries ℤ (ZMod 2)), ← map_add,
      ← map_mul, artTower_one_add_X_mul_inv]
  have hs : HasSubst artTower_Phi := HasSubst.of_constantCoeff_zero' artTower_Phi_constantCoeff
  rw [← HahnSeries.ofPowerSeries_X, artTower_PhiL_coe, modTwoComp, subst_X hs, artTower_Phi,
    map_mul, hcoe, HahnSeries.ofPowerSeries_X, map_mul, map_inv₀, map_add,
    (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).map_one, modTwo_algebraMap_X]

/-- **`Φ` preserves `F₂(y)`**: the rational functions `r` with `Φ(r) ∈ F₂(y)` form a subfield
containing `y`, hence all of `F₂(y)`. -/
theorem artTower_PhiL_bot (r : RatFunc (ZMod 2)) :
    artTower_PhiL (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r) ∈
      (⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) := by
  let T : Subfield (RatFunc (ZMod 2)) :=
    (((⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).toSubfield).comap
      artTower_PhiL).comap (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
  have hT : ∀ r, r ∈ T ↔ artTower_PhiL (algebraMap (RatFunc (ZMod 2))
      (LaurentSeries (ZMod 2)) r) ∈ (⊥ : IntermediateField (RatFunc (ZMod 2))
        (LaurentSeries (ZMod 2))) := fun r ↦ Iff.rfl
  have hX : RatFunc.X ∈ T := by
    rw [hT, modTwo_algebraMap_X, artTower_PhiL_X]
    exact IntermediateField.algebraMap_mem _ _
  have hpoly : ∀ p : Polynomial (ZMod 2),
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p ∈ T := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
      exact natCast_mem T _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial k a h =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact mul_mem h hX
  have hr : r ∈ T := by
    induction r using RatFunc.induction_on with
    | f p q _ => exact div_mem (hpoly p) (hpoly q)
  exact (hT r).mp hr

/-- `Φ` maps rational functions to rational functions. -/
theorem artTower_PhiL_mem_bot {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ (⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))) :
    artTower_PhiL x ∈ (⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) := by
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hx
  exact artTower_PhiL_bot r

/-- `Φ` is semilinear over `F₂(y)`: it maps spans to spans. -/
theorem artTower_PhiL_span {S : Set (LaurentSeries (ZMod 2))} {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ Submodule.span (RatFunc (ZMod 2)) S) :
    artTower_PhiL x ∈ Submodule.span (RatFunc (ZMod 2)) (artTower_PhiL '' S) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy =>
    obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp (artTower_PhiL_bot c)
    rw [Algebra.smul_def, map_mul, ← hc', ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hy

/-- A rational multiple of an element of a span lies in the span. -/
theorem artTower_bot_mul_mem_span {S : Set (LaurentSeries (ZMod 2))} {x v : LaurentSeries (ZMod 2)}
    (hx : x ∈ (⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))))
    (hv : v ∈ Submodule.span (RatFunc (ZMod 2)) S) :
    x * v ∈ Submodule.span (RatFunc (ZMod 2)) S := by
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hv

/-! ## The chain rule for `f ∘ φ` -/

/-- The coordinate `y` is a rational function. -/
theorem artTower_single_mem_bot :
    HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈
      (⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) :=
  modTwoJets_single_mem _

/-- The normalised Taylor series of `φ` has rational coefficients:
`ν(φ) = (1 + t/y)(1 + t/(1+y))⁻¹`. -/
theorem artTower_tauPhi_coeffsIn (N : ℕ) :
    modTwoCoeffsIn (⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) N
      (modTwoNormTaylor artTower_Phi - 1) := by
  have hcoe : HahnSeries.ofPowerSeries ℤ (ZMod 2) artTower_Phi =
      HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ := by
    have h := artTower_PhiL_X
    rw [← HahnSeries.ofPowerSeries_X, artTower_PhiL_coe, modTwoComp,
      subst_X (HasSubst.of_constantCoeff_zero' artTower_Phi_constantCoeff),
      map_mul, map_inv₀, map_add, (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).map_one,
      modTwo_algebraMap_X] at h
    rw [h]
  have hinv : modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) *
      modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ = 1 := by
    rw [← modTwoJetsNorm_mul, mul_inv_cancel₀ modTwoJets_one_add_ne_zero]
    have := modTwoJetsNorm_pow (1 : LaurentSeries (ZMod 2)) 0
    rwa [pow_zero, pow_zero] at this
  rw [modTwoJetsNorm_one_add_X] at hinv
  have hG : modTwoCoeffsIn ⊥ N (modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) :=
    modTwoCoeffsIn_of_mul_eq_one (modTwoJets_one_add_coeffsIn _ N) hinv
  rw [← modTwoJetsNorm_coe, hcoe, modTwoJetsNorm_mul, modTwoJetsNorm_X]
  exact modTwoJets_coeffsIn_sub (modTwoCoeffsIn_mul (modTwoJets_coeffsIn_linear
    (inv_mem artTower_single_mem_bot)) hG) modTwoCoeffsIn_one

/-- **Chain rule for `f ∘ φ`**: `a_j(f ∘ φ) = Σ_{k ≤ j} Φ(y)^k [t^j] τ_φ^k · Φ(a_k(f))`, with
`τ_φ = ν(φ) - 1` (`modTwoJets_chain`; `C_k = Φ(y^k a_k(f))`). -/
theorem artTower_jet_comp (f : (ZMod 2)⟦X⟧) (j : ℕ) :
    modTwoJet (modTwoComp f artTower_Phi) j = ∑ k ∈ Finset.range (j + 1),
      (artTower_PhiL (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ k *
        coeff j ((modTwoNormTaylor artTower_Phi - 1) ^ k)) *
          artTower_PhiL (modTwoJet f k) := by
  have hτ0 : constantCoeff (modTwoNormTaylor artTower_Phi - 1) = 0 := by
    rw [map_sub, modTwoJets_normTaylor_constantCoeff artTower_Phi_ne_zero, map_one, sub_self]
  have h := congrArg (coeff j) (modTwoJets_chain f artTower_Phi artTower_Phi_constantCoeff
    artTower_Phi_ne_zero)
  rw [modTwoNormTaylor, coeff_mk, modTwo_coeff_subst _ _ hτ0] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_mk, modTwoJetsC, ← artTower_PhiL_coe, ← artTower_PhiL_coe, ← map_div₀, map_mul,
    map_pow, HahnSeries.ofPowerSeries_X, mul_div_assoc, map_mul, map_pow, modTwoJet]
  ring

/-- `a_j(f ∘ φ)` lies in every span containing `Φ(a_k(f))`, `k ≤ j`. -/
theorem artTower_jet_comp_mem_span (f : (ZMod 2)⟦X⟧) (j : ℕ) (S : Set (LaurentSeries (ZMod 2)))
    (hS : ∀ k ≤ j, artTower_PhiL (modTwoJet f k) ∈ Submodule.span (RatFunc (ZMod 2)) S) :
    modTwoJet (modTwoComp f artTower_Phi) j ∈ Submodule.span (RatFunc (ZMod 2)) S := by
  rw [artTower_jet_comp]
  refine sum_mem fun k hk ↦ artTower_bot_mul_mem_span (mul_mem (pow_mem
    (artTower_PhiL_mem_bot artTower_single_mem_bot) _)
      (modTwoCoeffsIn_pow (artTower_tauPhi_coeffsIn (j + 1)) k j (Nat.lt_succ_self j)))
    (hS k (by have := Finset.mem_range.mp hk; omega))

/-! ## Proposition 5.3 in the coordinate `y` -/

/-- The level-`n` theta field is the `F₂(z)`-span of the jets `a_j(𝔍⁷)`, `j < 2ⁿ`. -/
theorem artTower_field_le_span (n : ℕ) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS n) :
    x ∈ Submodule.span (RatFunc (ZMod 2))
      (Set.range fun j : Fin (2 ^ n) ↦ modTwoJet (modTwoJz ^ 7) j) := by
  have h1 : Submodule.span (RatFunc (ZMod 2))
      (Set.range fun j : Fin (2 ^ n) ↦ modTwoJet (modTwoJz ^ 7) j) ≤
        Subalgebra.toSubmodule (thetaTowerField modTwoS n).toSubalgebra := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (artIndep_jetField_eq n ▸ artTower_jet7_mem _ _ j.2 :
      modTwoJet (modTwoJz ^ 7) j ∈ thetaTowerField modTwoS n)
  have h2 := finrank_span_eq_card (artIndep_jet_basis n)
  have h3 : Module.finrank (RatFunc (ZMod 2))
      (Subalgebra.toSubmodule (thetaTowerField modTwoS n).toSubalgebra) = 2 ^ n := by
    rw [Subalgebra.finrank_toSubmodule, IntermediateField.finrank_eq_finrank_subalgebra,
      artIndep_tower_finrank]
  rw [Fintype.card_fin] at h2
  have : FiniteDimensional (RatFunc (ZMod 2))
      (Subalgebra.toSubmodule (thetaTowerField modTwoS n).toSubalgebra) :=
    Module.finite_of_finrank_pos (by rw [h3]; positivity)
  have heq := Submodule.eq_of_le_of_finrank_eq h1 (h2.trans h3.symm)
  rw [heq]
  exact hx

/-- The images `Φ(a_j(𝔍⁷))`, `j < 2ⁿ`, are linearly independent over `F₂(y)`. -/
theorem artTower_PhiL_jet_indep (n : ℕ) :
    LinearIndependent (RatFunc (ZMod 2))
      (fun j : Fin (2 ^ n) ↦ artTower_PhiL (modTwoJet (modTwoJz ^ 7) j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsurj : ∀ c : RatFunc (ZMod 2), ∃ c' : RatFunc (ZMod 2),
      artTower_PhiL (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) c') =
        algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) c := by
    intro c
    obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp (artTower_PhiL_bot c)
    exact ⟨c', by rw [hc', artTower_PhiL_invol]⟩
  choose g' hg' using fun j ↦ hsurj (g j)
  have h0 : artTower_PhiL (∑ j, g' j • modTwoJet (modTwoJz ^ 7) j) = 0 := by
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hg']
  have h1 : ∑ j, g' j • modTwoJet (modTwoJz ^ 7) j = 0 :=
    artTower_PhiL_injective (h0.trans (map_zero _).symm)
  have h2 := Fintype.linearIndependent_iff.mp (artIndep_jet_basis n) g' h1 i
  have h3 := hg' i
  rw [h2, map_zero, map_zero] at h3
  exact (map_eq_zero_iff _ (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).injective).mp
    h3.symm

/-- **Proposition 5.3 in `y`.** `[L_N : F₂(y)] = N` and `S_0, …, S_{N-1}` is an `F₂(y)`-basis of
`L_N`, `N = 2ⁿ`. -/
theorem artIndep_S_basis (n : ℕ) :
    Module.finrank (RatFunc (ZMod 2)) (artTower_Ly n) = 2 ^ n ∧
      (∀ j < 2 ^ n, artTower_S j ∈ artTower_Ly n) ∧
      LinearIndependent (RatFunc (ZMod 2)) (fun j : Fin (2 ^ n) ↦ artTower_S j) := by
  -- notation
  set W := Submodule.span (RatFunc (ZMod 2))
    (Set.range fun j : Fin (2 ^ n) ↦ artTower_PhiL (modTwoJet (modTwoJz ^ 7) j)) with hW
  set V := Submodule.span (RatFunc (ZMod 2))
    (Set.range fun j : Fin (2 ^ n) ↦ modTwoJet artTower_Uy j) with hV
  -- the jets of `U` lie in `W`
  have hD1 : ∀ i < 2 ^ n, modTwoJet artTower_Uy i ∈ W := fun i hi ↦
    artTower_jet_comp_mem_span (modTwoJz ^ 7) i _ fun k hk ↦
      Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  -- the images of the jets of `𝔍⁷` lie in `V`
  have hD2 : ∀ j < 2 ^ n, artTower_PhiL (modTwoJet (modTwoJz ^ 7) j) ∈ V := by
    intro j hj
    have h := artTower_jet_comp_mem_span artTower_Uy j
      (Set.range fun k : Fin (2 ^ n) ↦ artTower_PhiL (modTwoJet artTower_Uy k))
      fun k hk ↦ Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
    rw [artTower_Uy_comp] at h
    have h' := artTower_PhiL_span h
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, by simp only [artTower_PhiL_invol]⟩
  have hVW : V = W := le_antisymm
    (by rw [hV, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hD1 i i.2)
    (by rw [hW, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hD2 j j.2)
  have hfinW : Module.finrank (RatFunc (ZMod 2)) W = 2 ^ n := by
    rw [hW, finrank_span_eq_card (artTower_PhiL_jet_indep n), Fintype.card_fin]
  -- the jets of `U` are independent
  have hindep : LinearIndependent (RatFunc (ZMod 2))
      (fun j : Fin (2 ^ n) ↦ modTwoJet artTower_Uy j) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    show 2 ^ n = Module.finrank (RatFunc (ZMod 2)) V
    rw [hVW, hfinW]
  -- the field `L_N` in `y` is `V`
  let WIF : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
    ((thetaTowerField modTwoS n).toSubfield.comap artTower_PhiL).toIntermediateField
      fun r ↦ ((bot_le : (⊥ : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) ≤
        thetaTowerField modTwoS n) (artTower_PhiL_bot r))
  have hLyW : artTower_Ly n ≤ WIF := by
    rw [artTower_Ly, modTwoJetField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have h := artTower_PhiL_span (hD1 i hi)
    show artTower_PhiL (modTwoJet artTower_Uy i) ∈ thetaTowerField modTwoS n
    have hspan : Submodule.span (RatFunc (ZMod 2)) (artTower_PhiL '' Set.range fun j : Fin (2 ^ n) ↦
        artTower_PhiL (modTwoJet (modTwoJz ^ 7) j)) ≤
          Subalgebra.toSubmodule (thetaTowerField modTwoS n).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [artTower_PhiL_invol]
      exact (artIndep_jetField_eq n ▸ artTower_jet7_mem _ _ j.2 :
        modTwoJet (modTwoJz ^ 7) j ∈ thetaTowerField modTwoS n)
    exact hspan h
  have hWV : ∀ y ∈ WIF, y ∈ V := by
    intro y hy
    have h1 : artTower_PhiL y ∈ thetaTowerField modTwoS n := hy
    have h2 := artTower_PhiL_span (artTower_field_le_span n h1)
    rw [artTower_PhiL_invol] at h2
    rw [hVW, hW]
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  have hsub : Subalgebra.toSubmodule (artTower_Ly n).toSubalgebra = V := by
    refine le_antisymm (fun y hy ↦ hWV y (hLyW hy)) ?_
    rw [hV, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨i, i.2, rfl⟩
  have hc : ((X * (1 + X) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) (RatFunc.X * (1 + RatFunc.X)) := by
    rw [map_mul (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
      map_add (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
      (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_one, HahnSeries.ofPowerSeries_X,
      map_mul, map_add, (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).map_one,
      modTwo_algebraMap_X]
  refine ⟨?_, ?_, ?_⟩
  · rw [← IntermediateField.finrank_eq_finrank_subalgebra, ← Subalgebra.finrank_toSubmodule, hsub,
      hVW, hfinW]
  · intro j hj
    rw [artTower_S, hc]
    exact mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _)
      (IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩)
  · have hne : (RatFunc.X * (1 + RatFunc.X) : RatFunc (ZMod 2)) ≠ 0 := by
      refine mul_ne_zero RatFunc.X_ne_zero ?_
      intro h
      have := congrArg (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) h
      rw [map_add, (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).map_one,
        modTwo_algebraMap_X, map_zero] at this
      exact modTwoJets_one_add_ne_zero this
    have h := hindep.units_smul (fun j : Fin (2 ^ n) ↦ Units.mk0 _ (pow_ne_zero (j : ℕ) hne))
    convert h using 1
    funext j
    show artTower_S j = (Units.mk0 _ (pow_ne_zero (j : ℕ) hne) : (RatFunc (ZMod 2))ˣ) •
      modTwoJet artTower_Uy j
    rw [Units.smul_def, Units.val_mk0, Algebra.smul_def, map_pow, artTower_S, hc]

end Ising3D
