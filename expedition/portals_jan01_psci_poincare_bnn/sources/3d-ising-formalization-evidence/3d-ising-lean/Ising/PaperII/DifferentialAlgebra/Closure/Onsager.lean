import Ising.PaperII.DifferentialAlgebra.Closure.Main
import Ising.Shared.ClosedForms.Onsager.LogEuler

set_option autoImplicit false

/-!
# The library's Onsager-type closed forms belong to the class `𝒪` (stage P2R)

The library predicate `OnsagerType` (`OnsagerDefs.lean`) describes the closed forms of Onsager's
kind for a formal power series `F` in `n` couplings: a constant plus a finite `ℂ`-linear combination
of torus means of `log P_i`, where `P_i` is a polynomial in the couplings whose coefficients are
Laurent polynomials in the angular variables and `P_i(0, z) = 1`. For one variable (`n = 1`) this
file shows that every such series, read as a germ in `ξ`, belongs to the class `𝒪` of Paper II,
App. I l.356-362 (`p2R_classO`):

* `p2R_one`: the isomorphism between series in the single variable `x_0` and `E⟦ξ⟧`;
* `p2R_lp m`: the Laurent polynomials in `z` inside the iterated Laurent series;
* `p2R_onsagerType_mem_classO`: the inclusion;
* `p2R_onsagerType_excluded`: hence, for transcendental `y₀`, neither `𝓕(ξ, y₀)` nor `𝓑(ξ, y₀)` is
  of Onsager type.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-! ## One variable -/

/-- Series in the single variable `x_0` as power series in one variable. -/
def p2R_one (R : Type*) [CommRing R] : MvPowerSeries (Fin 1) R →ₐ[R] R⟦X⟧ :=
  MvPowerSeries.rename (Equiv.equivPUnit (Fin 1))

/-- The coefficients of `p2R_one`. -/
theorem p2R_coeff_one {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 1) R) (n : ℕ) :
    PowerSeries.coeff n (p2R_one R F) = MvPowerSeries.coeff (Finsupp.single 0 n) F := by
  have h1 := MvPowerSeries.coeff_embDomain_rename (Equiv.equivPUnit (Fin 1)).toEmbedding F
    (Finsupp.single 0 n)
  rw [Finsupp.embDomain_single] at h1
  exact h1

/-- The Euler operator of the variable becomes `ξ d/dξ`. -/
theorem p2R_one_euler {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 1) R) :
    p2R_one R (onsager_euler 0 F) = PowerSeries.X * PowerSeries.derivative (p2R_one R F) := by
  ext n
  rw [p2R_coeff_one, onsager_lg_coeff_euler, Finsupp.single_eq_same]
  rcases n with _ | n
  · simp
  · rw [mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_derivative,
      p2R_coeff_one, mul_comm]
    push_cast
    ring

/-! ## Laurent polynomials -/

/-- The monomials `z^g` among the iterated Laurent series. -/
def p2R_lexMon (m : ℕ) : Multiplicative (Fin m →₀ ℤ) →* HahnSeries (Lex (Fin m → ℤ)) ℂ where
  toFun g := HahnSeries.single (toLex (⇑g.toAdd)) 1
  map_one' := rfl
  map_mul' g h := by
    rw [HahnSeries.single_mul_single, mul_one]
    rfl

/-- **The Laurent polynomials in `z_1, …, z_m`** inside the iterated Laurent series. -/
def p2R_lp (m : ℕ) : onsager_Angle m →ₐ[ℂ] HahnSeries (Lex (Fin m → ℤ)) ℂ :=
  AddMonoidAlgebra.lift ℂ _ _ (p2R_lexMon m)

/-- The coefficients of a Laurent polynomial are unchanged. -/
theorem p2R_lp_coeff (m : ℕ) (a : onsager_Angle m) (g : Fin m →₀ ℤ) :
    (p2R_lp m a).coeff (toLex ⇑g) = a.coeff g := by
  classical
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, HahnSeries.coeff_add', Pi.add_apply, ha, hb, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
  | single h r =>
    have h1 : p2R_lp m (AddMonoidAlgebra.single h r) =
        r • HahnSeries.single (toLex (⇑h)) (1 : ℂ) := by
      rw [p2R_lp, AddMonoidAlgebra.lift_single]
      rfl
    rw [h1, HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_single]
    by_cases hgh : g = h
    · subst hgh
      rw [HahnSeries.coeff_single_same, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · have h2 : (toLex ⇑g : Lex (Fin m → ℤ)) ≠ toLex ⇑h := fun h3 ↦
        hgh (DFunLike.coe_injective (toLex.injective h3))
      rw [HahnSeries.coeff_single_of_ne h2, Finsupp.single_eq_of_ne hgh, smul_zero]

/-- Integrands of the formal convention at `ξ = 0`, as Laurent series. -/
abbrev p2R_FormalSer (m : ℕ) : Type := HahnSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) ℂ)

/-- The monomials `z^g` are rational functions of the angular variables. -/
theorem p2R_lexMon_rational (m : ℕ) (g : Lex (Fin m → ℤ)) :
    p2R_fr (p2R_formalInt ℂ m 0)
      (p2R_toFormal 0 (HahnSeries.C (HahnSeries.single g 1) : p2R_FormalSer m)) ∈
        p2R_angRat (p2R_formalInt ℂ m 0) := by
  classical
  set S := p2R_formalInt ℂ m 0 with hS
  let μ : Lex (Fin m → ℤ) → FractionRing S.H := fun g ↦
    p2R_fr S (p2R_toFormal 0 (HahnSeries.C (HahnSeries.single g 1) : p2R_FormalSer m))
  have hmul : ∀ g h, μ (g + h) = μ g * μ h := by
    intro g h
    have h1 : (HahnSeries.C (HahnSeries.single (g + h) 1) : p2R_FormalSer m) =
        HahnSeries.C (HahnSeries.single g 1) * HahnSeries.C (HahnSeries.single h 1) := by
      rw [← map_mul, HahnSeries.single_mul_single, mul_one]
    have h2 : μ (g + h) = p2R_fr S (p2R_toFormal 0 (HahnSeries.C (HahnSeries.single g 1) *
        HahnSeries.C (HahnSeries.single h 1) : p2R_FormalSer m)) :=
      congrArg (fun f ↦ p2R_fr S (p2R_toFormal 0 f)) h1
    rw [h2]
    exact map_mul (p2R_fr S) _ _
  have hone : μ 0 = 1 := by
    have h1 : (HahnSeries.C (HahnSeries.single (0 : Lex (Fin m → ℤ)) 1) : p2R_FormalSer m) = 1 :=
      map_one HahnSeries.C
    have h2 : μ 0 = p2R_fr S (p2R_toFormal 0 (1 : p2R_FormalSer m)) :=
      congrArg (fun f ↦ p2R_fr S (p2R_toFormal 0 f)) h1
    rw [h2]
    exact map_one (p2R_fr S)
  let B : AddSubgroup (Lex (Fin m → ℤ)) :=
    { carrier := {g | μ g ∈ p2R_angRat S}
      zero_mem' := by
        change μ 0 ∈ p2R_angRat S
        rw [hone]
        exact (p2R_angRat S).one_mem
      add_mem' := fun {g h} hg hh ↦ by
        change μ (g + h) ∈ p2R_angRat S
        rw [hmul]
        exact (p2R_angRat S).mul_mem hg hh
      neg_mem' := fun {g} hg ↦ by
        change μ (-g) ∈ p2R_angRat S
        have h1 : μ g * μ (-g) = 1 := by rw [← hmul, add_neg_cancel, hone]
        rw [eq_inv_of_mul_eq_one_right h1]
        exact (p2R_angRat S).inv_mem hg }
  have hunit : ∀ j : Fin m, p2R_lexUnit j ∈ B := fun j ↦
    IntermediateField.subset_adjoin ℂ _ ⟨some j, rfl⟩
  have hg : g = ∑ j, (ofLex g j) • p2R_lexUnit j := by
    have h1 : ∀ i, p2R_lexCoord i (∑ j, (ofLex g j) • p2R_lexUnit j) = ofLex g i := by
      intro i
      rw [map_sum]
      simp only [map_zsmul, p2R_lexCoord_unit, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (ofLex.injective (funext fun i ↦ h1 i)).symm
  have hgB : g ∈ B := by
    rw [hg]
    exact B.sum_mem fun j _ ↦ B.zsmul_mem (hunit j) _
  exact hgB

/-- The integrand of the formal convention given by a polynomial in `ξ` with Laurent-polynomial
coefficients. -/
def p2R_lpSer (m : ℕ) : MvPowerSeries (Fin 1) (onsager_Angle m) →+* p2R_FormalSer m :=
  (HahnSeries.ofPowerSeries ℤ _).comp
    ((PowerSeries.map (p2R_lp m : onsager_Angle m →+* HahnSeries (Lex (Fin m → ℤ)) ℂ)).comp
      (p2R_one (onsager_Angle m) : MvPowerSeries (Fin 1) (onsager_Angle m) →+* _))

/-- The definition of `p2R_lpSer` written out. -/
theorem p2R_lpSer_eq (m : ℕ) (F : MvPowerSeries (Fin 1) (onsager_Angle m)) :
    p2R_lpSer m F = HahnSeries.ofPowerSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) ℂ)
      (PowerSeries.map (p2R_lp m : onsager_Angle m →+* HahnSeries (Lex (Fin m → ℤ)) ℂ)
        (p2R_one (onsager_Angle m) F)) :=
  rfl

/-- A polynomial in `ξ` with Laurent-polynomial coefficients is a rational function of
`ξ, z_1, …, z_m`. -/
theorem p2R_lpSer_rational (m : ℕ) (P : MvPolynomial (Fin 1) (onsager_Angle m)) :
    p2R_fr (p2R_formalInt ℂ m 0) (p2R_toFormal 0 (p2R_lpSer m (P : onsager_Ser 1 m))) ∈
      p2R_angRat (p2R_formalInt ℂ m 0) := by
  set S := p2R_formalInt ℂ m 0 with hS
  let ψ : p2R_FormalSer m →+* FractionRing S.H :=
    (show S.H →+* FractionRing S.H from (p2R_fr S).toRingHom)
  change ψ (p2R_lpSer m (P : onsager_Ser 1 m)) ∈ p2R_angRat S
  -- coefficients
  have hC : ∀ a : onsager_Angle m, ψ (HahnSeries.C (p2R_lp m a)) ∈ p2R_angRat S := by
    intro a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact (p2R_angRat S).zero_mem
    | add a b ha hb =>
      rw [map_add, map_add, map_add]
      exact (p2R_angRat S).add_mem ha hb
    | single h r =>
      have h1 : p2R_lp m (AddMonoidAlgebra.single h r) =
          HahnSeries.C r * HahnSeries.single (toLex (⇑h)) (1 : ℂ) := by
        rw [p2R_lp, AddMonoidAlgebra.lift_single, HahnSeries.C_mul_eq_smul]
        rfl
      rw [h1, map_mul, map_mul]
      refine (p2R_angRat S).mul_mem ?_ (p2R_lexMon_rational m (toLex ⇑h))
      have h2 : ψ (HahnSeries.C (HahnSeries.C r)) = algebraMap ℂ (FractionRing S.H) r :=
        (p2R_fr S).commutes r
      rw [h2]
      exact (p2R_angRat S).algebraMap_mem r
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : p2R_lpSer m ((MvPolynomial.C a : MvPolynomial (Fin 1) (onsager_Angle m)) :
        onsager_Ser 1 m) = HahnSeries.C (p2R_lp m a) := by
      have h2 : p2R_one (onsager_Angle m) (MvPowerSeries.C a) = PowerSeries.C a :=
        MvPowerSeries.rename_C _ a
      rw [p2R_lpSer_eq, MvPolynomial.coe_C, h2, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
      rfl
    rw [h1]
    exact hC a
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, map_add, map_add]
    exact (p2R_angRat S).add_mem hP hQ
  | mul_X P j hP =>
    rw [MvPolynomial.coe_mul, map_mul, map_mul]
    refine (p2R_angRat S).mul_mem hP ?_
    have h1 : p2R_lpSer m ((MvPolynomial.X j : MvPolynomial (Fin 1) (onsager_Angle m)) :
        onsager_Ser 1 m) = p2R_lsX _ (0 : ℂ) := by
      have h2 : p2R_one (onsager_Angle m) (MvPowerSeries.X j) = PowerSeries.X :=
        MvPowerSeries.rename_X _ j
      rw [p2R_lpSer_eq, MvPolynomial.coe_X, h2, PowerSeries.map_X,
        HahnSeries.ofPowerSeries_X, p2R_lsX, map_zero, zero_add]
    rw [h1]
    exact IntermediateField.subset_adjoin ℂ _ ⟨none, rfl⟩

/-- The series `log P` of the library has no constant term. -/
theorem p2R_onsager_log_constantCoeff {m : ℕ} (P : MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) :
    MvPowerSeries.coeff 0 (onsager_log P) = 0 := by
  have hg : MvPowerSeries.constantCoeff ((P : onsager_Ser 1 m) - 1) = 0 := by
    rw [map_sub, map_one, onsager_lg_constantCoeff_coe, hP, sub_self]
  have h1 := onsager_lg_coeff_subst_congr hg (f₁ := PowerSeries.log ℂ) (f₂ := 0) (a := 0)
    (fun d hd ↦ by
      have hd0 : d = 0 := by simpa using hd
      rw [hd0]
      simp [PowerSeries.coeff_log])
  have h2 : ((0 : ℂ⟦X⟧).subst ((P : onsager_Ser 1 m) - 1) : onsager_Ser 1 m) = 0 := by
    rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero hg), map_zero]
  rw [h2, map_zero] at h1
  exact h1

/-- **The library's logarithm is a branch of the logarithm** in the formal convention. -/
theorem p2R_onsager_log_branch {m : ℕ} (P : MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) :
    p2R_IsLog (p2R_formalInt ℂ m 0) (p2R_toFormal 0 (p2R_lpSer m (onsager_log P)))
      (p2R_toFormal 0 (p2R_lpSer m (P : onsager_Ser 1 m))) := by
  let R := HahnSeries (Lex (Fin m → ℤ)) ℂ
  let j : onsager_Angle m →+* R := (p2R_lp m : onsager_Angle m →+* R)
  let θ : MvPowerSeries (Fin 1) (onsager_Angle m) →+* R⟦X⟧ :=
    (PowerSeries.map j).comp (p2R_one (onsager_Angle m) : _ →+* _)
  have hder : ∀ F, θ (onsager_euler 0 F) = PowerSeries.X * PowerSeries.derivative (θ F) := by
    intro F
    change PowerSeries.map j (p2R_one _ (onsager_euler 0 F)) = _
    rw [p2R_one_euler, map_mul, PowerSeries.map_X]
    congr 1
    refine PowerSeries.ext fun n ↦ ?_
    change j (PowerSeries.coeff n (PowerSeries.derivative (p2R_one (onsager_Angle m) F))) =
      PowerSeries.coeff n (PowerSeries.derivative (PowerSeries.map j (p2R_one _ F)))
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul,
      map_add, map_natCast, map_one]
  have hcoeff0 : ∀ F, PowerSeries.constantCoeff (θ F) = j (MvPowerSeries.coeff 0 F) := by
    intro F
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change j (PowerSeries.coeff 0 (p2R_one _ F)) = _
    rw [p2R_coeff_one, Finsupp.single_zero]
  have hP1 : PowerSeries.constantCoeff (θ (P : onsager_Ser 1 m)) = 1 := by
    rw [hcoeff0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, onsager_lg_constantCoeff_coe, hP,
      map_one]
  have hL0 : PowerSeries.constantCoeff (θ (onsager_log P)) = 0 := by
    rw [hcoeff0, p2R_onsager_log_constantCoeff P hP, map_zero]
  have hlogder : PowerSeries.derivative (θ (onsager_log P)) * θ (P : onsager_Ser 1 m) =
      PowerSeries.derivative (θ (P : onsager_Ser 1 m)) := by
    have h1 := congrArg θ (onsager_lg_mul_euler_log 0 P hP)
    rw [map_mul, hder, hder] at h1
    refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := R)) ?_
    rw [← h1]
    ring
  have hlog : θ (onsager_log P) = PowerSeries.logOf (θ (P : onsager_Ser 1 m)) :=
    p2C_logOf_unique hP1 hL0 hlogder
  let _ : Algebra ℚ (p2R_iterated ℂ m).R := (inferInstance : Algebra ℚ R)
  have h2 := p2R_log_branch (p2R_iterated ℂ m) (0 : ℂ) (θ (P : onsager_Ser 1 m)) hP1
  have h3 : p2R_lpSer m (onsager_log P) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.logOf (θ (P : onsager_Ser 1 m))) := by
    rw [← hlog]
    rfl
  rw [h3]
  exact h2

/-- **The library's Onsager-type series in one variable belong to the class `𝒪`.** If
`F = c + Σ_i λ_i (2π)^{-m} ∫ log P_i(ξ, e^{iθ}) dθ` in the sense of `OnsagerType`, then the germ of
`F` in `ℂ((ξ))` belongs to `𝒪`. -/
theorem p2R_onsagerType_mem_classO (F : MvPowerSeries (Fin 1) ℂ) (hF : OnsagerType F) :
    p2R_ser (p2R_one ℂ F) ∈ p2R_classO (p2R_laurent ℂ 0) := by
  obtain ⟨m, k, a, lam, P, hP, rfl⟩ := hF
  refine ⟨algebraMap ℂ _ a, k, lam, fun _ ↦ m, fun _ ↦ p2R_formalInt ℂ m 0,
    fun i ↦ p2R_toFormal 0 (p2R_lpSer m (P i : onsager_Ser 1 m)),
    fun i ↦ p2R_toFormal 0 (p2R_lpSer m (onsager_log (P i))), ?_, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · exact p2R_DFin_of_mem (p2R_rat_stable _) ((p2R_rat _).algebraMap_mem a)
  · exact isAlgebraic_algebraMap
      (⟨_, p2R_lpSer_rational m (P i)⟩ : p2R_angRat (p2R_formalInt ℂ m 0))
  · exact p2R_onsager_log_branch (P i) (hP i)
  · have hC : p2R_one ℂ (MvPowerSeries.C a) = PowerSeries.C a := MvPowerSeries.rename_C _ a
    have hmean : ∀ i, p2R_ser (p2R_one ℂ (onsager_torusMean (onsager_log (P i)))) =
        p2R_mean (p2R_formalInt ℂ m 0) (p2R_toFormal 0 (p2R_lpSer m (onsager_log (P i)))) := by
      intro i
      have h1 : HahnSeries.ofPowerSeries ℤ ℂ (p2R_one ℂ (onsager_torusMean (onsager_log (P i)))) =
          p2R_CT ℂ m (p2R_lpSer m (onsager_log (P i))) := by
        ext n
        have h2 : (p2R_CT ℂ m (p2R_lpSer m (onsager_log (P i)))).coeff n =
            ((p2R_lpSer m (onsager_log (P i))).coeff n).coeff 0 := rfl
        rw [h2, p2R_lpSer_eq, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
        by_cases hn : n < 0
        · simp only [hn, ↓reduceIte, HahnSeries.coeff_zero]
        · simp only [hn, ↓reduceIte, PowerSeries.coeff_map]
          rw [p2R_coeff_one, p2R_coeff_one, onsager_lg_coeff_torusMean]
          exact (p2R_lp_coeff m _ 0).symm
      exact h1.trans (p2R_formal_mean_eq_CT 0 _).symm
    have hadd : ∀ f g : ℂ⟦X⟧, p2R_ser (f + g) = p2R_ser f + p2R_ser g :=
      map_add (p2R_laurentExpansion ℂ).map
    have hsmul : ∀ (r : ℂ) (f : ℂ⟦X⟧), p2R_ser (r • f) = r • p2R_ser f :=
      map_smul (p2R_laurentExpansion ℂ).map
    have hsum : ∀ f : Fin k → ℂ⟦X⟧, p2R_ser (∑ i, f i) = ∑ i, p2R_ser (f i) := fun f ↦
      map_sum (p2R_laurentExpansion ℂ).map f _
    rw [map_add, map_sum, hadd, hsum, hC]
    congr 1
    · exact (p2R_laurentExpansion ℂ).map.commutes a
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hsmul, hmean i]

/-- **Consequence of Theorem A for the library's class** (compare `isoFld_not_onsagerType`, which
concerns the two-variable series `f(t, y)`): for `y₀ ∈ ℂ` transcendental over `ℚ`, no series of
Onsager type in the single variable `ξ` is equal to `𝓕(ξ, y₀)` or to `𝓑(ξ, y₀)`. -/
theorem p2R_onsagerType_excluded (y₀ : ℂ) (hy : Transcendental ℚ y₀)
    (F : MvPowerSeries (Fin 1) ℂ) (hF : OnsagerType F) :
    p2R_one ℂ F ≠ p2Q_calF ℂ y₀ ∧ p2R_one ℂ F ≠ p2Q_calB ℂ y₀ := by
  have h := p2R_onsagerType_mem_classO F hF
  have hA := p2R_thmA_fixed y₀ hy
  exact ⟨fun h0 ↦ hA.1 (h0 ▸ h), fun h0 ↦ hA.2 (h0 ▸ h)⟩

end

end Ising3D
