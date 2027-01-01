import Ising.PaperI.Isotropic.ThetaFields.Tower

/-!
# Places, ramification and the different: definitions (`lem:local`, `lem:diff`, Appendix D)

Definitions behind the ramification clauses of `manuscript/ising_obstructions_combined.tex`
(Lemma `lem:local`, l.1899-1907; Lemma `lem:diff`, l.1909-1956; Appendix D.2, l.3093-3143;
Appendix D.4, l.3172-3221), all through Mathlib's notions.

*Global objects.* For a field `F` that is a finite separable `𝔽₂(x)`-algebra
(`𝔽 = RatFunc (ZMod 2)`, `x = RatFunc.X`):

* `combRD_Oinf`: the valuation ring `{f : deg f ≤ 0}` of the infinite place of `𝔽₂(x)`
  (Mathlib's `RatFunc.inftyValuation`); a DVR;
* `combRD_Binf F`: the integral closure of `O_∞` in `F` (a Dedekind domain); its height-one
  primes are the places of `F` above `x = ∞`;
* `combRD_Bfin F`: the integral closure of `𝔽₂[x]` in `F` (Mathlib's
  `FunctionField.ringOfIntegers`); its height-one primes are the finite places of `F`;
* `combRD_diffExp A B P`: the different exponent of `P` in `B/A`, the multiplicity of `P` in
  Mathlib's `differentIdeal A B` (Stichtenoth Def. 3.4.3 via the complementary module);
* ramification indices are Mathlib's `Ideal.ramificationIdx`, unramifiedness is Mathlib's
  `Algebra.IsUnramifiedAt`, and `combRD_ord` is the normalised additive valuation of a
  height-one prime (`-log` of Mathlib's `HeightOneSpectrum.valuation`).

*Local objects* (`lem:local`). `𝕃 = LaurentSeries (ZMod 2)` is `𝔽₂((w))`, `w = 1/x`, with
`x = combRD_xw = w⁻¹`; `𝕆 = PowerSeries (ZMod 2)` is `𝔽₂[[w]]`. For a finite separable
`𝕃`-algebra `E`, `combRD_OE E` is the integral closure of `𝕆` (the valuation ring of `E`; it
has a single height-one prime, `combRD_loc_unique_place`), and `e`, `δ`, `η = δ + 1 - e` are
`combRD_locE`, `combRD_locDelta`, `combRD_locEta`. The Hasse derivatives `D_x^{[j]}` extended to
`E` are the coefficients of a *Taylor homomorphism* `τ : E →+* E⟦Z⟧` with `τ h ≡ h (mod Z)` and
`τ x = x + Z` (`combRD_IsTaylor`); such `τ` exists and is unique (`CombRDLocHasse.lean`), and on
`𝕃` itself its coefficients are the termwise Hasse derivatives `combRD_hasseW`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open scoped Polynomial

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)
local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open IsDedekindDomain

/-! ## The different exponent and the normalised valuation (generic) -/

/-- The **different exponent** of a prime `P` of `B` in the extension `B/A`: the multiplicity of
`P` in Mathlib's different ideal `differentIdeal A B` (the inverse of the trace dual of `B`). -/
def combRD_diffExp (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [IsDomain A]
    [IsDedekindDomain B] [Module.IsTorsionFree A B] (P : Ideal B) : ℕ :=
  multiplicity P (differentIdeal A B)

/-- The normalised additive valuation `ord_P : F → ℤ` of a height-one prime `P` of a Dedekind
domain `B` with fraction field `F` (`ord_P(π) = 1` for a uniformiser; junk value `0` at `0`). -/
def combRD_ord {B : Type*} [CommRing B] [IsDedekindDomain B] (F : Type*) [Field F] [Algebra B F]
    [IsFractionRing B F] (P : HeightOneSpectrum B) (h : F) : ℤ :=
  -WithZero.log (P.valuation F h)

/-! ## The infinite place of `𝔽₂(x)` and the rings of a function field -/

open Classical in
/-- The valuation ring `O_∞ = {f : deg f ≤ 0}` of the infinite place of `𝔽₂(x)` (l.1911). -/
def combRD_Oinf : ValuationSubring 𝔽 := (RatFunc.inftyValuation (ZMod 2)).valuationSubring

/-- `O_∞` is a discrete valuation ring. -/
instance combRD_Oinf_isDVR : IsDiscreteValuationRing ↥combRD_Oinf := by
  unfold combRD_Oinf
  infer_instance

/-- Membership in `O_∞`: `f ∈ O_∞ ↔ f = 0 ∨ deg f ≤ 0`. -/
theorem combRD_mem_Oinf (f : 𝔽) : f ∈ combRD_Oinf ↔ f = 0 ∨ f.intDegree ≤ 0 := by
  classical
  unfold combRD_Oinf
  rw [Valuation.mem_valuationSubring_iff]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero _ hf,
      WithZero.exp_le_one_iff]
    simp [hf]

/-- The ring of elements of `F` integral at every place above `x = ∞`: the integral closure
of `O_∞` in `F`. Its height-one primes are the places of `F` above `∞`. -/
abbrev combRD_Binf (F : Type*) [Field F] [Algebra 𝔽 F] : Subalgebra ↥combRD_Oinf F :=
  integralClosure ↥combRD_Oinf F

/-- The ring of elements of `F` integral at every finite place: the integral closure of
`𝔽₂[x]` in `F`. Its height-one primes are the finite places of `F`. -/
abbrev combRD_Bfin (F : Type*) [Field F] [Algebra 𝔸 F] : Subalgebra 𝔸 F :=
  integralClosure 𝔸 F

section Instances

variable (F : Type*) [Field F] [Algebra 𝔽 F] [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F]

/-- `combRD_Binf F` is a Dedekind domain. -/
instance combRD_Binf_isDedekind : IsDedekindDomain ↥(combRD_Binf F) :=
  integralClosure.isDedekindDomain ↥combRD_Oinf 𝔽 F

/-- `combRD_Binf F` is a finite `O_∞`-module. -/
instance combRD_Binf_finite : Module.Finite ↥combRD_Oinf ↥(combRD_Binf F) :=
  IsIntegralClosure.finite ↥combRD_Oinf 𝔽 F _

/-- `F` is the fraction field of `combRD_Binf F`. -/
instance combRD_Binf_isFractionRing : IsFractionRing ↥(combRD_Binf F) F :=
  integralClosure.isFractionRing_of_finite_extension 𝔽 F

variable [Algebra 𝔸 F] [IsScalarTower 𝔸 𝔽 F]

/-- `F` is a torsion-free `𝔽₂[x]`-module. -/
instance combRD_torsionFree_poly : Module.IsTorsionFree 𝔸 F :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq 𝔸 𝔽 F]
    exact (algebraMap 𝔽 F).injective.comp (IsFractionRing.injective 𝔸 𝔽))

/-- `combRD_Bfin F` is a torsion-free `𝔽₂[x]`-module. -/
instance combRD_Bfin_torsionFree : Module.IsTorsionFree 𝔸 ↥(combRD_Bfin F) :=
  Subalgebra.instIsTorsionFree _

/-- `combRD_Bfin F` is a Dedekind domain. -/
instance combRD_Bfin_isDedekind : IsDedekindDomain ↥(combRD_Bfin F) :=
  integralClosure.isDedekindDomain 𝔸 𝔽 F

end Instances

/-! ## Ramification predicates at infinity and at the finite places -/

section Predicates

variable (F : Type*) [Field F] [Algebra 𝔽 F] [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F]

/-- **"The infinite place is uniquely and totally ramified in `F/𝔽₂(x)`"** (l.1911): there is
exactly one place of `F` above `x = ∞`, and its ramification index is `[F : 𝔽₂(x)]`. -/
def combRD_InftyUniqTotal : Prop :=
  ∃ P : HeightOneSpectrum ↥(combRD_Binf F), (∀ Q : HeightOneSpectrum ↥(combRD_Binf F), Q = P) ∧
    P.asIdeal.ramificationIdx ↥combRD_Oinf = Module.finrank 𝔽 F

/-- **The different exponent at infinity** of `F/𝔽₂(x)` (l.1911): the different exponent of
the place above `x = ∞` (the maximum over these places; there is exactly one for the fields
of the manuscript). -/
def combRD_deltaInf : ℕ :=
  ⨆ P : HeightOneSpectrum ↥(combRD_Binf F),
    combRD_diffExp ↥combRD_Oinf ↥(combRD_Binf F) P.asIdeal

/-- **"Every finite place of `F/𝔽₂(x)` is unramified"** (l.1911), in Mathlib's sense
`Algebra.IsUnramifiedAt` (equivalently `e = 1`, `combRD_finiteUnram_iff_ramificationIdx`, or
`P ∤ 𝔇`, `combRD_finiteUnram_iff_different`). -/
def combRD_FiniteUnram [Algebra 𝔸 F] : Prop :=
  ∀ P : HeightOneSpectrum ↥(combRD_Bfin F), Algebra.IsUnramifiedAt 𝔸 P.asIdeal

/-- Quotients of `𝔽₂[x]` by nonzero ideals are finite (`𝔽₂[x]/(f)` has `𝔽₂`-dimension
`deg f`). -/
theorem combRD_defs_finite_quot (p : Ideal 𝔸) (hp : p ≠ ⊥) : Finite (𝔸 ⧸ p) := by
  obtain ⟨f, hf⟩ := (IsPrincipalIdealRing.principal p).principal
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hp (by rw [hf]; simp)
  have := (AdjoinRoot.powerBasis hf0).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod 2)
  rw [hf]
  exact this

/-- `combRD_Bfin F` is a finite `𝔽₂[x]`-module. -/
theorem combRD_defs_Bfin_finite [Algebra 𝔸 F] [IsScalarTower 𝔸 𝔽 F] :
    Module.Finite 𝔸 ↥(combRD_Bfin F) :=
  IsIntegralClosure.finite 𝔸 𝔽 F _

omit [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F] in
/-- The residue fields of `𝔽₂[x]` at the primes below finite places are finite, hence perfect. -/
theorem combRD_defs_perfect [Algebra 𝔸 F] [IsScalarTower 𝔸 𝔽 F]
    (P : HeightOneSpectrum ↥(combRD_Bfin F)) :
    PerfectField (P.asIdeal.under 𝔸).ResidueField := by
  have hp : P.asIdeal.under 𝔸 ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot P.ne_bot
  have : (P.asIdeal.under 𝔸).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp
  have := combRD_defs_finite_quot _ hp
  have : Finite (P.asIdeal.under 𝔸).ResidueField :=
    Finite.of_surjective _ (P.asIdeal.under 𝔸).bijective_algebraMap_quotient_residueField.2
  infer_instance

/-- Agreement with the ramification-index form: every finite place has `e = 1`. -/
theorem combRD_finiteUnram_iff_ramificationIdx [Algebra 𝔸 F] [IsScalarTower 𝔸 𝔽 F] :
    combRD_FiniteUnram F ↔
      ∀ P : HeightOneSpectrum ↥(combRD_Bfin F), P.asIdeal.ramificationIdx 𝔸 = 1 := by
  refine forall_congr' fun P ↦ ?_
  have := combRD_defs_Bfin_finite F
  have := combRD_defs_perfect F P
  exact Ideal.ramificationIdx_eq_one_iff.symm

set_option synthInstance.maxHeartbeats 200000 in
/-- Agreement with the different form: no finite place divides the different of
`B_fin/𝔽₂[x]`. -/
theorem combRD_finiteUnram_iff_different [Algebra 𝔸 F] [IsScalarTower 𝔸 𝔽 F] :
    combRD_FiniteUnram F ↔
      ∀ P : HeightOneSpectrum ↥(combRD_Bfin F),
        ¬ P.asIdeal ∣ differentIdeal 𝔸 ↥(combRD_Bfin F) := by
  refine forall_congr' fun P ↦ ?_
  have := combRD_defs_Bfin_finite F
  have : IsFractionRing ↥(combRD_Bfin F) F :=
    integralClosure.isFractionRing_of_finite_extension 𝔽 F
  let := FractionRing.liftAlgebra 𝔸 (FractionRing ↥(combRD_Bfin F))
  have : Algebra.IsSeparable (FractionRing 𝔸) (FractionRing ↥(combRD_Bfin F)) := by
    refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv 𝔸 𝔽).symm.toRingEquiv
      (FractionRing.algEquiv ↥(combRD_Bfin F) F).symm.toRingEquiv ?_
    ext x
    exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv 𝔸 𝔽).symm
      (FractionRing.algEquiv ↥(combRD_Bfin F) F).symm x
  exact not_dvd_differentIdeal_iff.symm

end Predicates

/-! ## Relative objects for a tower `K ≤ L` of subfields of `Ω` -/

section Relative

variable (K L : IntermediateField 𝔽 Ω) (hKL : K ≤ L)

/-- For `K ≤ L` inside `Ω`, the integral closure of `combRD_Binf K` in `L` (with `L` viewed as a
`K`-algebra): the ring of `L` above the places at infinity of `K`. -/
abbrev combRD_BinfRel : Subalgebra ↥(combRD_Binf ↥K) ↥(IntermediateField.extendScalars hKL) :=
  integralClosure ↥(combRD_Binf ↥K) ↥(IntermediateField.extendScalars hKL)

/-- Shortcut: `L` is a `combRD_Binf K`-algebra (through `K`). -/
instance combRD_relAlg : Algebra ↥(combRD_Binf ↥K) ↥(IntermediateField.extendScalars hKL) :=
  Subalgebra.toAlgebra _

/-- Shortcut: the module structure of `combRD_relAlg` (avoids a slow instance search). -/
instance combRD_relModule : Module ↥(combRD_Binf ↥K) ↥(IntermediateField.extendScalars hKL) :=
  Algebra.toModule

/-- Shortcut: `combRD_BinfRel K L` is a `combRD_Binf K`-algebra. -/
instance combRD_BinfRel_alg : Algebra ↥(combRD_Binf ↥K) ↥(combRD_BinfRel K L hKL) :=
  Subalgebra.algebra _

/-- Shortcut: the module structure of `combRD_BinfRel_alg`. -/
instance combRD_BinfRel_module : Module ↥(combRD_Binf ↥K) ↥(combRD_BinfRel K L hKL) :=
  Algebra.toModule

/-- `L` is a torsion-free `combRD_Binf K`-module. -/
instance combRD_torsionFree_rel :
    Module.IsTorsionFree ↥(combRD_Binf ↥K) ↥(IntermediateField.extendScalars hKL) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq ↥(combRD_Binf ↥K) ↥K ↥(IntermediateField.extendScalars hKL)]
    exact (algebraMap ↥K _).injective.comp Subtype.val_injective)

/-- `combRD_BinfRel K L` is a torsion-free `combRD_Binf K`-module. -/
instance combRD_BinfRel_torsionFree :
    Module.IsTorsionFree ↥(combRD_Binf ↥K) ↥(combRD_BinfRel K L hKL) :=
  Subalgebra.instIsTorsionFree _

variable [FiniteDimensional 𝔽 ↥K] [Algebra.IsSeparable 𝔽 ↥K]
  [FiniteDimensional ↥K ↥(IntermediateField.extendScalars hKL)]
  [Algebra.IsSeparable ↥K ↥(IntermediateField.extendScalars hKL)]

/-- `combRD_BinfRel K L` is a Dedekind domain. -/
instance combRD_BinfRel_isDedekind : IsDedekindDomain ↥(combRD_BinfRel K L hKL) :=
  integralClosure.isDedekindDomain ↥(combRD_Binf ↥K) ↥K ↥(IntermediateField.extendScalars hKL)

/-- **The relative different exponent at infinity** of `L/K`: the different exponent of
`combRD_BinfRel K L` over `combRD_Binf K` at the places above `∞` (the maximum over them). -/
def combRD_relDeltaInf : ℕ :=
  ⨆ P : HeightOneSpectrum ↥(combRD_BinfRel K L hKL),
    combRD_diffExp ↥(combRD_Binf ↥K) ↥(combRD_BinfRel K L hKL) P.asIdeal

/-- **The relative ramification index at infinity** of `L/K` (the maximum over the places of `L`
above `∞`; there is exactly one for the fields of the manuscript). -/
def combRD_relEInf : ℕ :=
  ⨆ P : HeightOneSpectrum ↥(combRD_BinfRel K L hKL),
    P.asIdeal.ramificationIdx ↥(combRD_Binf ↥K)

end Relative

/-! ## Local objects for `lem:local` -/

/-- The coordinate `x = w⁻¹ ∈ 𝔽₂((w))`, `w = 1/x` (the series variable of `𝕃`). -/
def combRD_xw : 𝕃 := HahnSeries.single (-1 : ℤ) (1 : ZMod 2)

/-- The uniformiser `w = 1/x ∈ 𝔽₂((w))` of the base field of `lem:local`. -/
def combRD_ww : 𝕃 := HahnSeries.single (1 : ℤ) (1 : ZMod 2)

/-- The termwise Hasse derivative `D_x^{[j]}` on `𝔽₂((1/x))`: since `D_x^{[j]} x^{-k} =
binom(-k, j) x^{-k-j}`, the coefficient of `w^m` in `D_x^{[j]} f` is
`binom(-(m - j), j) f_{m-j}`. -/
def combRD_hasseW (j : ℕ) (f : 𝕃) : 𝕃 :=
  HahnSeries.ofSuppBddBelow
    (fun m : ℤ ↦ ((Ring.choose (-(m - j)) j : ℤ) : ZMod 2) * f.coeff (m - j))
    ⟨f.order + j, fun m hm ↦ by
      have h2 : f.coeff (m - j) ≠ 0 := right_ne_zero_of_mul hm
      have := HahnSeries.order_le_of_coeff_ne_zero h2
      omega⟩

section Local

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]

/-- The valuation ring of a finite extension `E` of `𝔽₂((w))`: the integral closure of
`𝔽₂[[w]]` in `E`. -/
abbrev combRD_OE : Subalgebra 𝕆 E := integralClosure 𝕆 E

/-- `E` is a torsion-free `𝔽₂[[w]]`-module. -/
instance combRD_torsionFree_loc : Module.IsTorsionFree 𝕆 E :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq 𝕆 𝕃 E]
    exact (algebraMap 𝕃 E).injective.comp (IsFractionRing.injective 𝕆 𝕃))

/-- `combRD_OE E` is a torsion-free `𝔽₂[[w]]`-module. -/
instance combRD_OE_torsionFree : Module.IsTorsionFree 𝕆 ↥(combRD_OE E) :=
  Subalgebra.instIsTorsionFree _

variable [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- `combRD_OE E` is a Dedekind domain (a DVR, `combRD_loc_unique_place`). -/
instance combRD_OE_isDedekind : IsDedekindDomain ↥(combRD_OE E) :=
  integralClosure.isDedekindDomain 𝕆 𝕃 E

/-- `E` is the fraction field of `combRD_OE E`. -/
instance combRD_OE_isFractionRing : IsFractionRing ↥(combRD_OE E) E :=
  integralClosure.isFractionRing_of_finite_extension 𝕃 E

/-- The ramification index `e` of `E/𝔽₂((1/x))` at the place `P`. -/
def combRD_locE (P : HeightOneSpectrum ↥(combRD_OE E)) : ℕ := P.asIdeal.ramificationIdx 𝕆

/-- The different exponent `δ` of `E/𝔽₂((1/x))` at the place `P`. -/
def combRD_locDelta (P : HeightOneSpectrum ↥(combRD_OE E)) : ℕ :=
  combRD_diffExp 𝕆 ↥(combRD_OE E) P.asIdeal

/-- The offset `η = δ + 1 - e` of `lem:local` (l.1902). -/
def combRD_locEta (P : HeightOneSpectrum ↥(combRD_OE E)) : ℤ :=
  (combRD_locDelta E P : ℤ) + 1 - combRD_locE E P

end Local

/-- A **Taylor homomorphism for the coordinate `x`** on a `𝔽₂((1/x))`-algebra `E`: a ring
homomorphism `τ : E → E⟦Z⟧` with `τ h ≡ h (mod Z)` and `τ x = x + Z`. Its coefficients are the
Hasse derivatives `D_x^{[j]}` extended to `E` (`τ h = Σ_j D_x^{[j]} h Z^j`, i.e. `h(x + Z)`). -/
def combRD_IsTaylor (E : Type*) [Field E] [Algebra 𝕃 E] (τ : E →+* PowerSeries E) : Prop :=
  (∀ h : E, PowerSeries.constantCoeff (τ h) = h) ∧
    τ (algebraMap 𝕃 E combRD_xw) = PowerSeries.C (algebraMap 𝕃 E combRD_xw) + PowerSeries.X

/-! ## The fields of the manuscript as finite separable extensions -/

/-- `K_d = thetaTowerField combI2_q0 n` is finite over `𝔽₂(x)` (`combR_Kx_finrank`). -/
instance combRD_Kx_finiteDimensional (n : ℕ) :
    FiniteDimensional 𝔽 ↥(thetaTowerField combI2_q0 n) :=
  FiniteDimensional.of_finrank_pos (by rw [combR_Kx_finrank]; positivity)

/-- `K_d/𝔽₂(x)` is separable (Galois, `combR_Kx_galois`). -/
instance combRD_Kx_isSeparable (n : ℕ) : Algebra.IsSeparable 𝔽 ↥(thetaTowerField combI2_q0 n) :=
  (combR_Kx_galois n).1.to_isSeparable

/-- `L_d = artTower_Ly n` is separable over `𝔽₂(y)` (Galois, `artTowerC4I_isGalois`). -/
instance combRD_Ly_isSeparable (n : ℕ) : Algebra.IsSeparable 𝔽 ↥(artTower_Ly n) :=
  (artTowerC4I_isGalois n).to_isSeparable

end

end Ising3D
