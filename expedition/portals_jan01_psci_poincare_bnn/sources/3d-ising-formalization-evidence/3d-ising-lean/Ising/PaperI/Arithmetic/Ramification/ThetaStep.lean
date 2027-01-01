import Ising.PaperI.Arithmetic.Ramification.Artin

/-!
# Quadratic Artin–Schreier steps at infinity: the tower `O_∞ ⊂ B_∞(F) ⊂ B_∞(F')`

Helper file for `CombRDTheta.lean` (Appendix D.2 of the combined manuscript). For fields
`F → F'` finite separable over `𝔽₂(x)` (abstract types, which keeps instance search fast), the
ring `B_∞(F')` of elements integral at the places above `∞` is the integral closure of `B_∞(F)`
in `F'`, and the transitivity of the different gives, at a place `Q | P` above `∞`,
`δ(Q) = δ(Q|P) + e(Q|P) δ(P)` (`combRD_theta_trans`). With `[F' : F] = 2` we have `e(Q|P) ≤ 2`
(`combRD_theta_e_le`), and Hasse's bound `δ(Q|P) ≤ h + 1` (`combRD_AS_diff_le`) gives the
generic step `δ∞(F') ≤ 2 δ∞(F) + h + 1` (`combRD_theta_step_gen`); for an odd pole `m` and a
unique totally ramified place of `F`, `combRD_AS_odd` gives `δ∞(F') = 2 δ∞(F) + m + 1`
(`combRD_theta_step_odd_gen`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "𝔽" => RatFunc (ZMod 2)

open IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-! ## Multiplicities in Dedekind domains -/

/-- The multiplicities of the height-one primes of a Dedekind domain in a nonzero ideal are
bounded (only finitely many primes divide it). -/
theorem combRD_theta_bddAbove {R : Type*} [CommRing R] [IsDedekindDomain R] {I : Ideal R}
    (hI : I ≠ ⊥) :
    BddAbove (Set.range fun v : HeightOneSpectrum R ↦ multiplicity v.asIdeal I) := by
  obtain ⟨M, hM⟩ := ((Ideal.finite_factors hI).image
    fun v : HeightOneSpectrum R ↦ multiplicity v.asIdeal I).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨v, rfl⟩
  by_cases hv : v.asIdeal ∣ I
  · exact hM ⟨v, hv, rfl⟩
  · show multiplicity v.asIdeal I ≤ M
    rw [multiplicity_eq_zero_of_not_dvd hv]
    exact Nat.zero_le M

/-- A supremum over a type with a single element `i₀` is the value at `i₀`. -/
theorem combRD_theta_iSup_eq {ι : Type*} (f : ι → ℕ) (i₀ : ι) (h : ∀ i, i = i₀) :
    ⨆ i, f i = f i₀ :=
  le_antisymm (ciSup_le' fun i ↦ by rw [h i])
    (le_ciSup ⟨f i₀, by rintro _ ⟨i, rfl⟩; rw [h i]⟩ i₀)

/-- The multiplicity of a prime `Q` of `C` in the extension of a nonzero ideal `I` of `B` is
`e(Q|P) v_P(I)`, `P = Q ∩ B`. -/
theorem combRD_theta_mult_map {B C : Type*} [CommRing B] [CommRing C] [IsDedekindDomain B]
    [IsDedekindDomain C] [Algebra B C] [FaithfulSMul B C] (Q : Ideal C) [Q.IsPrime]
    (hQ : Q ≠ ⊥) (hP : Q.under B ≠ ⊥) {I : Ideal B} (hI : I ≠ ⊥) :
    multiplicity Q (I.map (algebraMap B C)) =
      Q.ramificationIdx B * multiplicity (Q.under B) I := by
  have hPp : (Q.under B).IsPrime := Ideal.IsPrime.under B Q
  have hPprime : Prime (Q.under B) := Ideal.prime_of_isPrime hP hPp
  have hQprime : Prime Q := Ideal.prime_of_isPrime hQ inferInstance
  obtain ⟨a, J, hPJ, rfl⟩ := WfDvdMonoid.max_power_factor hI hPprime.irreducible
  have hJ : J ≠ ⊥ := fun h ↦ hI (by rw [h, ← Ideal.zero_eq_bot, mul_zero])
  have hmapP : (Q.under B).map (algebraMap B C) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP
  have hmapJ : J.map (algebraMap B C) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hJ
  have hQJ : ¬ Q ∣ J.map (algebraMap B C) := by
    intro h
    apply hPJ
    rw [Ideal.dvd_iff_le] at h ⊢
    exact Ideal.map_le_iff_le_comap.mp h
  have he := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Q.under B) Q hmapP
  rw [Ideal.map_mul, Ideal.map_pow, multiplicity_mul hQprime
    (FiniteMultiplicity.of_not_isUnit hQprime.not_isUnit
      (mul_ne_zero (pow_ne_zero _ hmapP) hmapJ)),
    multiplicity_pow hQprime, ← he, multiplicity_eq_zero_of_not_dvd hQJ,
    multiplicity_mul hPprime (FiniteMultiplicity.of_not_isUnit hPprime.not_isUnit
      (mul_ne_zero (pow_ne_zero _ hP) hJ)), multiplicity_pow hPprime,
    multiplicity_self (FiniteMultiplicity.of_not_isUnit hPprime.not_isUnit hP),
    multiplicity_eq_zero_of_not_dvd hPJ]
  ring

/-- `O_∞ → B_∞(F)` is injective: `B_∞(F)` is a faithful `O_∞`-module. -/
theorem combRD_theta_faithfulOB (F : Type*) [Field F] [Algebra 𝔽 F] :
    FaithfulSMul ↥combRD_Oinf ↥(combRD_Binf F) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h ↦
    Subtype.ext ((algebraMap 𝔽 F).injective (congrArg Subtype.val h))

attribute [local instance] combRD_theta_faithfulOB

/-! ## The tower `O_∞ ⊂ B_∞(F) ⊂ B_∞(F')` -/

section Tower

variable (F F' : Type*) [Field F] [Field F'] [Algebra 𝔽 F] [Algebra 𝔽 F'] [Algebra F F']
  [IsScalarTower 𝔽 F F']

/-- The inclusion `B_∞(F) → B_∞(F')` (restriction of `F → F'` to the elements integral over
`O_∞`). -/
abbrev combRD_theta_algB : Algebra ↥(combRD_Binf F) ↥(combRD_Binf F') :=
  ((IsScalarTower.toAlgHom ↥combRD_Oinf F F').mapIntegralClosure).toRingHom.toAlgebra

attribute [local instance] combRD_theta_algB

/-- `B_∞(F) → B_∞(F')` is the restriction of `F → F'`. -/
theorem combRD_theta_algB_apply (b : ↥(combRD_Binf F)) :
    ((algebraMap ↥(combRD_Binf F) ↥(combRD_Binf F') b : ↥(combRD_Binf F')) : F') =
      algebraMap F F' (b : F) := rfl

/-- `O_∞ → B_∞(F) → B_∞(F')` is a scalar tower. -/
theorem combRD_theta_tower_ABC :
    IsScalarTower ↥combRD_Oinf ↥(combRD_Binf F) ↥(combRD_Binf F') :=
  IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply ↥combRD_Oinf F F' a)

/-- `B_∞(F) → B_∞(F') → F'` is a scalar tower. -/
theorem combRD_theta_tower_BCF :
    IsScalarTower ↥(combRD_Binf F) ↥(combRD_Binf F') F' :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

attribute [local instance] combRD_theta_tower_ABC combRD_theta_tower_BCF

/-- `B_∞(F) → B_∞(F')` is injective. -/
theorem combRD_theta_algB_injective :
    Function.Injective (algebraMap ↥(combRD_Binf F) ↥(combRD_Binf F')) := fun _ _ h ↦
  Subtype.ext ((algebraMap F F').injective (congrArg Subtype.val h))

/-- `B_∞(F')` is a faithful `B_∞(F)`-module. -/
theorem combRD_theta_faithful : FaithfulSMul ↥(combRD_Binf F) ↥(combRD_Binf F') :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (combRD_theta_algB_injective F F')

/-- `B_∞(F')` is a torsion-free `B_∞(F)`-module. -/
theorem combRD_theta_torsionFree : Module.IsTorsionFree ↥(combRD_Binf F) ↥(combRD_Binf F') :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (combRD_theta_algB_injective F F')

/-- `B_∞(F')` is integral over `B_∞(F)`. -/
theorem combRD_theta_isIntegral : Algebra.IsIntegral ↥(combRD_Binf F) ↥(combRD_Binf F') :=
  ⟨fun c ↦ (Algebra.IsIntegral.isIntegral (R := ↥combRD_Oinf) c).tower_top⟩

attribute [local instance] combRD_theta_faithful combRD_theta_torsionFree combRD_theta_isIntegral

variable [FiniteDimensional 𝔽 F'] [Algebra.IsSeparable 𝔽 F']

/-- `B_∞(F')` is the integral closure of `B_∞(F)` in `F'`. -/
theorem combRD_theta_isIntegralClosure :
    IsIntegralClosure ↥(combRD_Binf F') ↥(combRD_Binf F) F' :=
  IsIntegralClosure.of_isIntegrallyClosed _ _ _

attribute [local instance] combRD_theta_isIntegralClosure

variable [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F]

/-- **Transitivity of the different at a place above `∞`**: for a place `Q` of `F'` and
`P = Q ∩ B_∞(F)`, `δ(Q) = δ(Q|P) + e(Q|P) δ(P)`. -/
theorem combRD_theta_trans (Q : HeightOneSpectrum ↥(combRD_Binf F')) :
    combRD_diffExp ↥combRD_Oinf ↥(combRD_Binf F') Q.asIdeal =
      combRD_diffExp ↥(combRD_Binf F) ↥(combRD_Binf F') Q.asIdeal +
        Q.asIdeal.ramificationIdx ↥(combRD_Binf F) *
          combRD_diffExp ↥combRD_Oinf ↥(combRD_Binf F) (Q.asIdeal.under ↥(combRD_Binf F)) := by
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite 𝔽 F F'
  have : Algebra.IsSeparable F F' := Algebra.isSeparable_tower_top_of_isSeparable 𝔽 F F'
  have : Module.Finite ↥(combRD_Binf F) ↥(combRD_Binf F') :=
    IsIntegralClosure.finite ↥(combRD_Binf F) F F' ↥(combRD_Binf F')
  have : Algebra.IsSeparable (FractionRing ↥combRD_Oinf) (FractionRing ↥(combRD_Binf F')) :=
    combRD_artin_fractionRing_isSeparable (F := 𝔽) (F' := F')
  have hAC : differentIdeal ↥combRD_Oinf ↥(combRD_Binf F') ≠ ⊥ := differentIdeal_ne_bot
  have htr := differentIdeal_eq_differentIdeal_mul_differentIdeal ↥combRD_Oinf
    ↥(combRD_Binf F) ↥(combRD_Binf F')
  rw [htr] at hAC
  have hmap : (differentIdeal ↥combRD_Oinf ↥(combRD_Binf F)).map
      (algebraMap ↥(combRD_Binf F) ↥(combRD_Binf F')) ≠ ⊥ := right_ne_zero_of_mul hAC
  have hAB : differentIdeal ↥combRD_Oinf ↥(combRD_Binf F) ≠ ⊥ :=
    fun h ↦ hmap (by rw [h, Ideal.map_bot])
  have hQprime : Prime Q.asIdeal := Q.prime
  have hP : Q.asIdeal.under ↥(combRD_Binf F) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot Q.ne_bot
  unfold combRD_diffExp
  rw [htr, multiplicity_mul hQprime (FiniteMultiplicity.of_not_isUnit hQprime.not_isUnit hAC),
    combRD_theta_mult_map Q.asIdeal Q.ne_bot hP hAB]

/-- **The generic Artin–Schreier step at infinity**: if `F' = F(W)`, `[F' : F] = 2`,
`W² + W = c`, `W ∉ F` and `c` has pole order at most `h` at every place of `F` above `∞`, then
`δ∞(F') ≤ 2 δ∞(F) + h + 1`. -/
theorem combRD_theta_step_gen [CharP F 2] {W : F'} {c : F}
    (hWc : W ^ 2 + W = algebraMap F F' c) (hWF : W ∉ Set.range (algebraMap F F'))
    (hdeg : Module.finrank F F' = 2) (h : ℕ)
    (hpole : ∀ P : HeightOneSpectrum ↥(combRD_Binf F),
      P.valuation F c ≤ WithZero.exp (h : ℤ)) :
    combRD_deltaInf F' ≤ 2 * combRD_deltaInf F + h + 1 := by
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite 𝔽 F F'
  have : Algebra.IsSeparable F F' := Algebra.isSeparable_tower_top_of_isSeparable 𝔽 F F'
  have : Algebra.IsSeparable (FractionRing ↥combRD_Oinf) (FractionRing ↥(combRD_Binf F)) :=
    combRD_artin_fractionRing_isSeparable (F := 𝔽) (F' := F)
  have hAB : differentIdeal ↥combRD_Oinf ↥(combRD_Binf F) ≠ ⊥ := differentIdeal_ne_bot
  apply ciSup_le'
  intro Q
  let P : HeightOneSpectrum ↥(combRD_Binf F) := HeightOneSpectrum.under ↥(combRD_Binf F) Q
  have : Q.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  have h1 := combRD_AS_diff_le hWc hWF hdeg P h (hpole P) Q.asIdeal
  have h2 := combRD_artin_ramificationIdx_le (C := ↥(combRD_Binf F')) (F := F) (F' := F') hdeg
    P Q.asIdeal
  have h3 : combRD_diffExp ↥combRD_Oinf ↥(combRD_Binf F) (Q.asIdeal.under ↥(combRD_Binf F)) ≤
      combRD_deltaInf F := by
    unfold combRD_deltaInf
    exact le_ciSup (combRD_theta_bddAbove hAB) P
  rw [combRD_theta_trans F F' Q]
  have h4 := Nat.mul_le_mul h2 h3
  omega

/-- **The odd-pole Artin–Schreier step at infinity**: if moreover `F` has a unique, totally
ramified place above `∞` and `c` has odd pole order `m` there, then
`δ∞(F') = 2 δ∞(F) + m + 1`. -/
theorem combRD_theta_step_odd_gen [CharP F 2] {W : F'} {c : F}
    (hWc : W ^ 2 + W = algebraMap F F' c) (hdeg : Module.finrank F F' = 2)
    (hF : combRD_InftyUniqTotal F) (m : ℕ) (hm : Odd m)
    (hpole : ∀ P : HeightOneSpectrum ↥(combRD_Binf F),
      P.valuation F c = WithZero.exp (m : ℤ)) :
    combRD_deltaInf F' = 2 * combRD_deltaInf F + m + 1 := by
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite 𝔽 F F'
  obtain ⟨P₀, hP₀, -⟩ := hF
  have hδF : combRD_deltaInf F = combRD_diffExp ↥combRD_Oinf ↥(combRD_Binf F) P₀.asIdeal :=
    combRD_theta_iSup_eq (fun P : HeightOneSpectrum ↥(combRD_Binf F) ↦
      combRD_diffExp ↥combRD_Oinf ↥(combRD_Binf F) P.asIdeal) P₀ hP₀
  obtain ⟨Q, -, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := ↥(combRD_Binf F')) P₀.asIdeal ⊥ (by rw [Ideal.under_bot]; exact bot_le)
  have hQ0 : Q ≠ ⊥ := fun h ↦ P₀.ne_bot (by rw [← hQu, h, Ideal.under_bot])
  let Q₀ : HeightOneSpectrum ↥(combRD_Binf F') := ⟨Q, hQp, hQ0⟩
  have : Q₀.asIdeal.LiesOver P₀.asIdeal := ⟨hQu.symm⟩
  obtain ⟨huniq, he, hδ⟩ := combRD_AS_odd hWc hdeg P₀ m hm (hpole P₀) Q₀.asIdeal
  have hall : ∀ Q' : HeightOneSpectrum ↥(combRD_Binf F'), Q' = Q₀ := by
    intro Q'
    apply HeightOneSpectrum.ext
    have hu : HeightOneSpectrum.under ↥(combRD_Binf F) Q' = P₀ := hP₀ _
    have : Q'.asIdeal.LiesOver P₀.asIdeal := ⟨by rw [← hu]; rfl⟩
    exact huniq Q'.asIdeal Q'.isPrime inferInstance
  have hδF' : combRD_deltaInf F' = combRD_diffExp ↥combRD_Oinf ↥(combRD_Binf F') Q₀.asIdeal :=
    combRD_theta_iSup_eq (fun Q : HeightOneSpectrum ↥(combRD_Binf F') ↦
      combRD_diffExp ↥combRD_Oinf ↥(combRD_Binf F') Q.asIdeal) Q₀ hall
  have hQu' : Q₀.asIdeal.under ↥(combRD_Binf F) = P₀.asIdeal := hQu
  rw [hδF', combRD_theta_trans F F' Q₀, hδ, he, hQu', ← hδF]
  ring

end Tower

/-- **`δ∞ = 0` for `F = 𝔽₂(x)`**: if `[F : 𝔽₂(x)] = 1`, the different of `B_∞(F)/O_∞` is the
unit ideal (`1` is a generator with minimal polynomial `T - 1`), so every different exponent
at infinity vanishes. -/
theorem combRD_theta_deltaInf_of_finrank_one (F : Type*) [Field F] [Algebra 𝔽 F]
    [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F] (hF : Module.finrank 𝔽 F = 1) :
    combRD_deltaInf F = 0 := by
  have hinj : Function.Injective (algebraMap ↥combRD_Oinf ↥(combRD_Binf F)) :=
    FaithfulSMul.algebraMap_injective _ _
  have htop : differentIdeal ↥combRD_Oinf ↥(combRD_Binf F) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h := aeval_derivative_mem_differentIdeal ↥combRD_Oinf 𝔽 F (1 : ↥(combRD_Binf F))
      (by rw [map_one, Algebra.adjoin_singleton_one, Subalgebra.bot_eq_top_of_finrank_eq_one hF])
    rwa [← map_one (algebraMap ↥combRD_Oinf ↥(combRD_Binf F)),
      minpoly.eq_X_sub_C_of_algebraMap_inj _ hinj, Polynomial.derivative_X_sub_C,
      map_one] at h
  refine Nat.eq_zero_of_le_zero (ciSup_le' fun P ↦ ?_)
  unfold combRD_diffExp
  rw [htop, ← Ideal.one_eq_top, multiplicity_one_right]

end

end Ising3D
