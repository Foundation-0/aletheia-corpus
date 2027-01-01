import Ising.PaperI.Arithmetic.Ramification.RelXGen

/-!
# Towers of function fields at infinity: the relative ring and transitivity

For an abstract tower `𝔽₂(x) ⊆ F_K ⊆ F_L` of finite separable extensions, `C` is the integral
closure of `B_∞(F_K)` in `F_L`. It coincides with `B_∞(F_L)` (both are the elements of `F_L`
integral over `O_∞`), which gives the transitivity of the different exponent at infinity
(Stichtenoth Cor. 3.4.12) and of the ramification index. The relative different exponent and
ramification index at infinity are `combRD_rel_delta` and `combRD_rel_eInf`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

open IsDedekindDomain

/-! ## Invariance under isomorphisms of fields -/

section Iso

variable {F F' : Type*} [Field F] [Field F'] [Algebra 𝔽 F] [Algebra 𝔽 F'] [FiniteDimensional 𝔽 F]
  [Algebra.IsSeparable 𝔽 F] [FiniteDimensional 𝔽 F'] [Algebra.IsSeparable 𝔽 F']

/-- An isomorphism of fields over `𝔽₂(x)` restricts to the rings at infinity. -/
def combRD_rel_binfEquiv (e : F ≃ₐ[𝔽] F') :
    ↥(combRD_Binf F) ≃ₐ[↥combRD_Oinf] ↥(combRD_Binf F') :=
  (e.restrictScalars ↥combRD_Oinf).mapIntegralClosure

/-- The different exponent at infinity is invariant under isomorphisms over `𝔽₂(x)`. -/
theorem combRD_rel_deltaInf_eq (e : F ≃ₐ[𝔽] F') : combRD_deltaInf F' = combRD_deltaInf F :=
  combRD_rel_iSup_diffExp_map (K := 𝔽) (L := F) (RingEquiv.refl _)
    (combRD_rel_binfEquiv e).toRingEquiv fun a ↦ (combRD_rel_binfEquiv e).commutes a

/-- Unique total ramification at infinity is invariant under isomorphisms over `𝔽₂(x)`. -/
theorem combRD_rel_inftyUniqTotal_of_equiv (e : F ≃ₐ[𝔽] F') (h : combRD_InftyUniqTotal F) :
    combRD_InftyUniqTotal F' := by
  obtain ⟨P, hP, he⟩ := h
  let eB := (combRD_rel_binfEquiv e).toRingEquiv
  refine ⟨combRD_rel_hosEquiv eB P, fun Q ↦ ?_, ?_⟩
  · rw [← (combRD_rel_hosEquiv eB).apply_symm_apply Q, hP ((combRD_rel_hosEquiv eB).symm Q)]
  · rw [combRD_rel_hosEquiv_asIdeal, combRD_rel_ramificationIdx_map (RingEquiv.refl _) eB
      (fun a ↦ (combRD_rel_binfEquiv e).commutes a) P, he, e.toLinearEquiv.finrank_eq]

end Iso

/-! ## The relative ring of a tower -/

section Tower

variable (FK FL : Type*) [Field FK] [Field FL] [Algebra 𝔽 FK] [Algebra 𝔽 FL] [Algebra FK FL]
  [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FK] [Algebra.IsSeparable 𝔽 FK]
  [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL]
  [Algebra.IsSeparable FK FL]

/-- Shortcut: the relative ring `C` is a `B_∞(F_K)`-algebra. -/
instance combRD_rel_algC :
    Algebra ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  Subalgebra.algebra _

/-- Shortcut: the module structure of `combRD_rel_algC`. -/
instance combRD_rel_modC :
    Module ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  Algebra.toModule

/-- Shortcut: the scalar action of `combRD_rel_algC`. -/
instance combRD_rel_smulC :
    SMul ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  Algebra.toSMul

/-- Shortcut: `C` is a torsion-free `B_∞(F_K)`-module. -/
instance combRD_rel_tfC :
    Module.IsTorsionFree ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  Subalgebra.instIsTorsionFree _

/-- The relative ring `C` is a Dedekind domain. -/
instance combRD_rel_dedC : IsDedekindDomain ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  integralClosure.isDedekindDomain ↥(combRD_Binf FK) FK FL

/-- `F_L` is the fraction field of the relative ring `C`. -/
instance combRD_rel_fracC : IsFractionRing ↥(integralClosure ↥(combRD_Binf FK) FL) FL :=
  integralClosure.isFractionRing_of_finite_extension FK FL

/-- The tower `B_∞(F_K) → C → F_L`. -/
instance combRD_rel_towerC :
    IsScalarTower ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) FL :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The tower `O_∞ → B_∞(F_K) → C`. -/
instance combRD_rel_towerOC :
    IsScalarTower ↥combRD_Oinf ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  IsScalarTower.of_algebraMap_eq fun o ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply 𝔽 FK FL (o : 𝔽))

/-- The tower `O_∞ → C → F_L`. -/
instance combRD_rel_towerOCL :
    IsScalarTower ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL) FL :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- `C` is a finite `B_∞(F_K)`-module. -/
instance combRD_rel_finC :
    Module.Finite ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  IsIntegralClosure.finite ↥(combRD_Binf FK) FK FL ↥(integralClosure ↥(combRD_Binf FK) FL)

/-- `C` is a finite `O_∞`-module. -/
instance combRD_rel_finOC : Module.Finite ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  Module.Finite.trans ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL)

/-- `C` is integral over `O_∞`. -/
instance combRD_rel_intOC :
    Algebra.IsIntegral ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  Algebra.IsIntegral.trans ↥(combRD_Binf FK)

/-- `C` is a torsion-free `O_∞`-module. -/
instance combRD_rel_tfOC :
    Module.IsTorsionFree ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  (Module.isTorsionFree_iff_algebraMap_injective (R := ↥combRD_Oinf)
    (A := ↥(integralClosure ↥(combRD_Binf FK) FL))).mpr (by
    rw [IsScalarTower.algebraMap_eq ↥combRD_Oinf ↥(combRD_Binf FK)
      ↥(integralClosure ↥(combRD_Binf FK) FL)]
    exact ((Module.isTorsionFree_iff_algebraMap_injective (R := ↥(combRD_Binf FK))
      (A := ↥(integralClosure ↥(combRD_Binf FK) FL))).mp inferInstance).comp
      ((Module.isTorsionFree_iff_algebraMap_injective (R := ↥combRD_Oinf)
        (A := ↥(combRD_Binf FK))).mp inferInstance))

/-- `C` is a faithful `O_∞`-module. -/
instance combRD_rel_faithOC :
    FaithfulSMul ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((Module.isTorsionFree_iff_algebraMap_injective (R := ↥combRD_Oinf)
      (A := ↥(integralClosure ↥(combRD_Binf FK) FL))).mp inferInstance)

/-- `C` is a flat `B_∞(F_K)`-module (torsion-free over a Dedekind domain). -/
instance combRD_rel_flatC :
    Module.Flat ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) := by
  have key : ∀ (R M : Type _) [CommRing R] [AddCommGroup M] [Module R M] [IsDedekindDomain R]
      [Module.IsTorsionFree R M], Module.Flat R M := fun _ _ _ _ _ _ _ ↦ inferInstance
  exact key ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL)

/-- **The relative different exponent at infinity** of `F_L/F_K` (maximum over the places of
`F_L` above `∞`). -/
def combRD_rel_delta : ℕ :=
  ⨆ P : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL),
    combRD_diffExp ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) P.asIdeal

/-- **The relative ramification index at infinity** of `F_L/F_K` (maximum over the places). -/
def combRD_rel_eInf : ℕ :=
  ⨆ P : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL),
    P.asIdeal.ramificationIdx ↥(combRD_Binf FK)

omit [FiniteDimensional 𝔽 FK] [Algebra.IsSeparable 𝔽 FK] [FiniteDimensional 𝔽 FL]
  [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL] [Algebra.IsSeparable FK FL] in
/-- An element of `F_L` is integral over `O_∞` iff it is integral over `B_∞(F_K)`. -/
theorem combRD_rel_isIntegral_iff (z : FL) :
    IsIntegral ↥combRD_Oinf z ↔ IsIntegral ↥(combRD_Binf FK) z :=
  ⟨fun h ↦ h.tower_top, fun h ↦ isIntegral_trans z h⟩

/-- `B_∞(F_L)` and the relative ring `C` are the same subring of `F_L`. -/
def combRD_rel_towerEquiv :
    ↥(combRD_Binf FL) ≃+* ↥(integralClosure ↥(combRD_Binf FK) FL) where
  toFun z := ⟨z.1, (combRD_rel_isIntegral_iff FK FL z.1).mp z.2⟩
  invFun z := ⟨z.1, (combRD_rel_isIntegral_iff FK FL z.1).mpr z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

omit [FiniteDimensional 𝔽 FK] [Algebra.IsSeparable 𝔽 FK] [FiniteDimensional 𝔽 FL]
  [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL] [Algebra.IsSeparable FK FL] in
/-- `combRD_rel_towerEquiv` is `O_∞`-linear. -/
theorem combRD_rel_towerEquiv_alg (o : ↥combRD_Oinf) :
    combRD_rel_towerEquiv FK FL (algebraMap ↥combRD_Oinf ↥(combRD_Binf FL) o) =
      algebraMap ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL) o := rfl

/-- The different exponent at infinity of `F_L` computed in the relative ring `C`. -/
theorem combRD_rel_deltaInf_eq_C :
    combRD_deltaInf FL = ⨆ P : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL),
      combRD_diffExp ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL) P.asIdeal :=
  (combRD_rel_iSup_diffExp_map (K := 𝔽) (L := FL) (RingEquiv.refl _)
    (combRD_rel_towerEquiv FK FL) (combRD_rel_towerEquiv_alg FK FL)).symm

/-- Unique total ramification of `F_L` read in the relative ring `C`. -/
theorem combRD_rel_unique_C (hL : combRD_InftyUniqTotal FL) :
    ∃ Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL), (∀ Q', Q' = Q) ∧
      Q.asIdeal.ramificationIdx ↥combRD_Oinf = Module.finrank 𝔽 FL := by
  obtain ⟨P, hP, he⟩ := hL
  let e := combRD_rel_hosEquiv (R := ↥(combRD_Binf FL))
    (S := ↥(integralClosure ↥(combRD_Binf FK) FL)) (combRD_rel_towerEquiv FK FL)
  refine ⟨e P, fun Q ↦ ?_, ?_⟩
  · rw [← e.apply_symm_apply Q, hP (e.symm Q)]
  · rw [combRD_rel_hosEquiv_asIdeal, combRD_rel_ramificationIdx_map (A := ↥combRD_Oinf)
      (B := ↥(combRD_Binf FL)) (A' := ↥combRD_Oinf)
      (B' := ↥(integralClosure ↥(combRD_Binf FK) FL)) (RingEquiv.refl _)
      (combRD_rel_towerEquiv FK FL) (combRD_rel_towerEquiv_alg FK FL) P, he]

/-- The prime of `B_∞(F_K)` below a place of the relative ring `C`. -/
def combRD_rel_underHOS (Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL)) :
    HeightOneSpectrum ↥(combRD_Binf FK) :=
  ⟨Q.asIdeal.under ↥(combRD_Binf FK), Ideal.IsPrime.under _ _,
    Ideal.IsIntegral.under_ne_bot _ Q.ne_bot⟩

omit [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL] in
/-- **Multiplicativity of the ramification index** in `O_∞ → B_∞(F_K) → C`. -/
theorem combRD_rel_ram_tower (Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL)) :
    Q.asIdeal.ramificationIdx ↥combRD_Oinf =
      (combRD_rel_underHOS FK FL Q).asIdeal.ramificationIdx ↥combRD_Oinf *
        Q.asIdeal.ramificationIdx ↥(combRD_Binf FK) :=
  Ideal.ramificationIdx_tower (Q.asIdeal.under ↥(combRD_Binf FK)) Q.asIdeal

attribute [local instance] FractionRing.liftAlgebra in
/-- **Transitivity of the different exponent at infinity** (Stichtenoth Cor. 3.4.12) for an
abstract tower with one place above `∞` in `F_K` and in `F_L`. -/
theorem combRD_rel_trans_gen (hK : combRD_InftyUniqTotal FK) (hL : combRD_InftyUniqTotal FL) :
    combRD_deltaInf FL = combRD_rel_delta FK FL + combRD_rel_eInf FK FL * combRD_deltaInf FK := by
  obtain ⟨Q, hQ, -⟩ := combRD_rel_unique_C FK FL hL
  obtain ⟨PK, hPK, -⟩ := hK
  rw [combRD_rel_deltaInf_eq_C FK FL, combRD_rel_delta, combRD_rel_eInf, combRD_deltaInf,
    combRD_rel_iSup_unique _ Q hQ, combRD_rel_iSup_unique _ Q hQ, combRD_rel_iSup_unique _ Q hQ,
    combRD_rel_iSup_unique _ PK hPK]
  unfold combRD_diffExp
  have hunder : Q.asIdeal.under ↥(combRD_Binf FK) = PK.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal (hPK (combRD_rel_underHOS FK FL Q))
  have := combRD_rel_isSeparable_fractionRing ↥combRD_Oinf
    ↥(integralClosure ↥(combRD_Binf FK) FL) 𝔽 FL
  have := combRD_rel_isSeparable_fractionRing ↥combRD_Oinf ↥(combRD_Binf FK) 𝔽 FK
  have hQr : Prime Q.asIdeal := Ideal.prime_of_isPrime Q.ne_bot Q.isPrime
  have htrans := differentIdeal_eq_differentIdeal_mul_differentIdeal ↥combRD_Oinf
    ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL)
  have hfin : FiniteMultiplicity Q.asIdeal (differentIdeal ↥combRD_Oinf
      ↥(integralClosure ↥(combRD_Binf FK) FL)) :=
    FiniteMultiplicity.of_prime_left hQr differentIdeal_ne_bot
  rw [htrans] at hfin ⊢
  rw [multiplicity_mul hQr hfin, combRD_rel_multiplicity_map_ideal Q differentIdeal_ne_bot,
    hunder]

/-- The ramification index over `O_∞` of a place of `F_L`, read in the relative ring `C`. -/
theorem combRD_rel_ram_C (P : HeightOneSpectrum ↥(combRD_Binf FL)) :
    (combRD_rel_hosEquiv (R := ↥(combRD_Binf FL)) (S := ↥(integralClosure ↥(combRD_Binf FK) FL))
      (combRD_rel_towerEquiv FK FL) P).asIdeal.ramificationIdx ↥combRD_Oinf =
        P.asIdeal.ramificationIdx ↥combRD_Oinf := by
  rw [combRD_rel_hosEquiv_asIdeal, combRD_rel_ramificationIdx_map (A := ↥combRD_Oinf)
    (B := ↥(combRD_Binf FL)) (A' := ↥combRD_Oinf)
    (B' := ↥(integralClosure ↥(combRD_Binf FK) FL)) (RingEquiv.refl _)
    (combRD_rel_towerEquiv FK FL) (combRD_rel_towerEquiv_alg FK FL) P]

/-- **Unique total ramification of `F_L` from the relative data**: if `F_K` has one place above
`∞`, totally ramified, and `C` has one place, with relative index `[F_L : F_K]`, then `F_L` has
one place above `∞`, totally ramified. -/
theorem combRD_rel_inftyUniqTotal_of_rel (hK : combRD_InftyUniqTotal FK)
    (Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL)) (hQ : ∀ Q', Q' = Q)
    (he : Q.asIdeal.ramificationIdx ↥(combRD_Binf FK) = Module.finrank FK FL) :
    combRD_InftyUniqTotal FL := by
  obtain ⟨PK, hPK, heK⟩ := hK
  let e := combRD_rel_hosEquiv (R := ↥(combRD_Binf FL))
    (S := ↥(integralClosure ↥(combRD_Binf FK) FL)) (combRD_rel_towerEquiv FK FL)
  refine ⟨e.symm Q, fun P ↦ ?_, ?_⟩
  · rw [← hQ (e P), e.symm_apply_apply]
  · rw [← combRD_rel_ram_C FK FL, e.apply_symm_apply, combRD_rel_ram_tower, he,
      hPK (combRD_rel_underHOS FK FL Q), heK, Module.finrank_mul_finrank]

/-- **The relative ramification index** of a place of `C` is `[F_L : F_K]` when both fields
have one totally ramified place above `∞`. -/
theorem combRD_rel_e_eq (hK : combRD_InftyUniqTotal FK) (hL : combRD_InftyUniqTotal FL)
    (Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL)) :
    Q.asIdeal.ramificationIdx ↥(combRD_Binf FK) = Module.finrank FK FL := by
  obtain ⟨Q0, hQ0, he0⟩ := combRD_rel_unique_C FK FL hL
  obtain ⟨PK, hPK, heK⟩ := hK
  have h := combRD_rel_ram_tower FK FL Q
  rw [hQ0 Q, he0, hPK (combRD_rel_underHOS FK FL Q0), heK,
    ← Module.finrank_mul_finrank 𝔽 FK FL] at h
  rw [hQ0 Q]
  exact (Nat.eq_of_mul_eq_mul_left Module.finrank_pos h).symm

/-- The relative ramification index at infinity is `[F_L : F_K]`. -/
theorem combRD_rel_eInf_eq (hK : combRD_InftyUniqTotal FK) (hL : combRD_InftyUniqTotal FL) :
    combRD_rel_eInf FK FL = Module.finrank FK FL := by
  obtain ⟨Q0, hQ0, -⟩ := combRD_rel_unique_C FK FL hL
  rw [combRD_rel_eInf, combRD_rel_iSup_unique _ Q0 hQ0, combRD_rel_e_eq FK FL hK hL]

omit [Algebra 𝔽 FL] [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] in
/-- **The different bound from a generator** (`aeval_derivative_mem_differentIdeal`): if
`F_L = F_K(s)` with `s` a root of a monic `p ∈ B_∞(F_K)[T]` of degree `[F_L : F_K]` and
`p' = c` constant, then `δ(Q) ≤ v_Q(c)` at every place `Q` of `C`. -/
theorem combRD_rel_diffExp_le (s : FL) (p : Polynomial ↥(combRD_Binf FK)) (hp : p.Monic)
    (hps : Polynomial.aeval s p = 0) (hdeg : p.natDegree = Module.finrank FK FL)
    (hgen : IntermediateField.adjoin FK {s} = ⊤) (c : ↥(combRD_Binf FK))
    (hc : Polynomial.derivative p = Polynomial.C c) (hc0 : c ≠ 0)
    (Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL)) :
    combRD_diffExp ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) Q.asIdeal ≤
      multiplicity Q.asIdeal (Ideal.span {algebraMap _ _ c}) := by
  have hint : IsIntegral ↥(combRD_Binf FK) s := ⟨p, hp, hps⟩
  let s' : ↥(integralClosure ↥(combRD_Binf FK) FL) := ⟨s, hint⟩
  have hgen' : Algebra.adjoin FK {algebraMap ↥(integralClosure ↥(combRD_Binf FK) FL) FL s'} =
      ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      exact (Algebra.IsIntegral.isIntegral (R := FK) s).isAlgebraic)).mp hgen
  have hmin : minpoly ↥(combRD_Binf FK) s' = p := by
    have h1 : minpoly ↥(combRD_Binf FK) s' = minpoly ↥(combRD_Binf FK) s :=
      (minpoly.algebraMap_eq (IsFractionRing.injective _ FL) s').symm
    rw [h1]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp
      (minpoly.isIntegrallyClosed_dvd hint hps) ?_).symm
    rw [hdeg, ← (minpoly.monic hint).natDegree_map (algebraMap ↥(combRD_Binf FK) FK),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' FK hint,
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := FK) s), hgen,
      IntermediateField.finrank_top']
  have hmem := aeval_derivative_mem_differentIdeal ↥(combRD_Binf FK) FK FL s' hgen'
  rw [hmin, hc, Polynomial.aeval_C] at hmem
  have hdvd : differentIdeal ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) ∣
      Ideal.span {algebraMap _ _ c} := by
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  have hQr : Prime Q.asIdeal := Ideal.prime_of_isPrime Q.ne_bot Q.isPrime
  have hne : (Ideal.span {algebraMap _ _ c} :
      Ideal ↥(integralClosure ↥(combRD_Binf FK) FL)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h ↦ hc0 ((Module.isTorsionFree_iff_algebraMap_injective (R := ↥(combRD_Binf FK))
      (A := ↥(integralClosure ↥(combRD_Binf FK) FL))).mp inferInstance
        (h.trans (map_zero _).symm))
  have hfc := FiniteMultiplicity.of_prime_left hQr hne
  have hfd := hfc.of_dvd hdvd
  have h := emultiplicity_le_emultiplicity_of_dvd_right (a := Q.asIdeal) hdvd
  rw [hfd.emultiplicity_eq_multiplicity, hfc.emultiplicity_eq_multiplicity] at h
  exact_mod_cast h

omit [FiniteDimensional 𝔽 FK] [Algebra.IsSeparable 𝔽 FK] [FiniteDimensional 𝔽 FL]
  [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL] [Algebra.IsSeparable FK FL] in
/-- The prime of `O_∞` below a place of `C` is the maximal ideal. -/
theorem combRD_rel_under_O (Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL)) :
    Q.asIdeal.under ↥combRD_Oinf = IsLocalRing.maximalIdeal ↥combRD_Oinf :=
  IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal (Ideal.IsPrime.under _ _)
    (Ideal.IsIntegral.under_ne_bot _ Q.ne_bot))

omit [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] in
/-- `v_Q(1/x) = e(Q|∞)` at a place `Q` of the relative ring `C`. -/
theorem combRD_rel_multiplicity_w (Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL)) :
    multiplicity Q.asIdeal (Ideal.span {(algebraMap ↥(combRD_Binf FK)
      ↥(integralClosure ↥(combRD_Binf FK) FL) (algebraMap ↥combRD_Oinf ↥(combRD_Binf FK)
        combRD_relBase_w))}) = Q.asIdeal.ramificationIdx ↥combRD_Oinf := by
  have hspan : Ideal.span {(algebraMap ↥(combRD_Binf FK)
      ↥(integralClosure ↥(combRD_Binf FK) FL)
        (algebraMap ↥combRD_Oinf ↥(combRD_Binf FK) combRD_relBase_w))} =
        (Q.asIdeal.under ↥combRD_Oinf).map
          (algebraMap ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL)) := by
    rw [combRD_rel_under_O, combRD_relBase_maximalIdeal, Ideal.map_span, Set.image_singleton,
      ← IsScalarTower.algebraMap_apply]
  have hne : (Q.asIdeal.under ↥combRD_Oinf).map
      (algebraMap ↥combRD_Oinf ↥(integralClosure ↥(combRD_Binf FK) FL)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (Ideal.IsIntegral.under_ne_bot _ Q.ne_bot)
  rw [hspan, ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hne]

/-- **The relative different from a generator with derivative `1/x`**: if `F_L = F_K(s)` with
`s` a root of a monic `p ∈ B_∞(F_K)[T]` of degree `[F_L : F_K]` and `p' = 1/x`, then
`δ(F_L/F_K) ≤ v(1/x) = [F_L : 𝔽₂(x)]` at infinity (one totally ramified place in `F_L`). -/
theorem combRD_rel_delta_le_gen (hL : combRD_InftyUniqTotal FL) (s : FL)
    (p : Polynomial ↥(combRD_Binf FK)) (hp : p.Monic) (hps : Polynomial.aeval s p = 0)
    (hdeg : p.natDegree = Module.finrank FK FL) (hgen : IntermediateField.adjoin FK {s} = ⊤)
    (hc : Polynomial.derivative p = Polynomial.C
      (algebraMap ↥combRD_Oinf ↥(combRD_Binf FK) combRD_relBase_w))
    (hc0 : algebraMap ↥combRD_Oinf ↥(combRD_Binf FK) combRD_relBase_w ≠ 0) :
    combRD_rel_delta FK FL ≤ Module.finrank 𝔽 FL := by
  obtain ⟨Q, hQ, he⟩ := combRD_rel_unique_C FK FL hL
  refine ciSup_le' fun P ↦ ?_
  have h := combRD_rel_diffExp_le FK FL s p hp hps hdeg hgen _ hc hc0 P
  rw [combRD_rel_multiplicity_w] at h
  exact h.trans (by rw [hQ P, he])

end Tower

/-! ## Towers of subfields of `𝔽₂((x))` -/

section Sub

variable {K L : IntermediateField 𝔽 Ω} (hKL : K ≤ L)

/-- `L` and `L` viewed over `K` are the same field. -/
def combRD_rel_extEquiv : ↥L ≃ₐ[𝔽] ↥(IntermediateField.extendScalars hKL) where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `L` over `K`, as a field over `𝔽₂(x)`, is finite. -/
theorem combRD_rel_ext_fd [FiniteDimensional 𝔽 ↥L] :
    FiniteDimensional 𝔽 ↥(IntermediateField.extendScalars hKL) :=
  LinearEquiv.finiteDimensional (combRD_rel_extEquiv hKL).toLinearEquiv

/-- `L` over `K`, as a field over `𝔽₂(x)`, is separable. -/
theorem combRD_rel_ext_sep [Algebra.IsSeparable 𝔽 ↥L] :
    Algebra.IsSeparable 𝔽 ↥(IntermediateField.extendScalars hKL) :=
  Algebra.IsSeparable.of_algHom 𝔽 ↥L (combRD_rel_extEquiv hKL).symm.toAlgHom

end Sub

end

end Ising3D
