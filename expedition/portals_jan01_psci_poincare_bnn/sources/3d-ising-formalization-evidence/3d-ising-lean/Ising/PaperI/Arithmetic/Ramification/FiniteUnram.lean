import Ising.PaperI.Arithmetic.Ramification.Artin

/-!
# Unramified finite places from a radical criterion (helper for `CombRDFinite.lean`)

Let `F` be a finite separable extension of `𝔽₂(x)`, `B = combRD_Bfin F` the integral closure of
`𝔽₂[x]` in `F`, and `t ∈ 𝔽₂[x]` a prime polynomial. If `tB` is a radical ideal of `B`
(`b² ∈ tB ⇒ b ∈ tB`), then every height-one prime `P ∋ t` of `B` has ramification index
`e(P | t) = 1`, hence is unramified in Mathlib's sense (`Algebra.IsUnramifiedAt`; the residue
fields are finite, hence perfect).

* `combRD_finite_quot_finite`: `𝔽₂[x]/(t)` is finite for `t ≠ 0`;
* `combRD_finite_unram_of_radical`: the criterion above (`tB = P·J` with `P ∣ J` would give
  `J² ⊆ tB`, so `J ⊆ tB = PJ`, i.e. `P = (1)`);
* `combRD_finite_radical`: `tB` is radical as soon as every `c ∈ F` with `tc` and `tc²` integral
  over `𝔽₂[x]` is itself integral (take `c = b/t`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

open IsDedekindDomain

/-- A quotient of `𝔽₂[x]` by a nonzero principal ideal is finite. -/
theorem combRD_finite_quot_finite {t : 𝔸} (ht : t ≠ 0) : Finite (𝔸 ⧸ Ideal.span {t}) := by
  have : Module.Finite (ZMod 2) (AdjoinRoot t) := (AdjoinRoot.powerBasis ht).finite
  exact (Module.finite_of_finite (ZMod 2) : Finite (AdjoinRoot t))

variable {F : Type*} [Field F] [Algebra 𝔽 F] [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F]
  [Algebra 𝔸 F] [IsScalarTower 𝔸 𝔽 F]

/-- **Radical criterion for unramifiedness.** If `t` is a prime polynomial, `t ∈ P` and `tB` is a
radical ideal of `B = combRD_Bfin F`, then `P` is unramified over `𝔽₂[x]`. -/
theorem combRD_finite_unram_of_radical (P : HeightOneSpectrum ↥(combRD_Bfin F)) {t : 𝔸}
    (ht : Prime t) (htP : algebraMap 𝔸 ↥(combRD_Bfin F) t ∈ P.asIdeal)
    (hrad : ∀ b : ↥(combRD_Bfin F), b * b ∈ Ideal.span {algebraMap 𝔸 ↥(combRD_Bfin F) t} →
      b ∈ Ideal.span {algebraMap 𝔸 ↥(combRD_Bfin F) t}) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal := by
  have ht0 : t ≠ 0 := ht.ne_zero
  have hmax : (Ideal.span {t} : Ideal 𝔸).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible ht.irreducible
  have hunder : P.asIdeal.under 𝔸 = Ideal.span {t} := by
    refine (hmax.eq_of_le ?_ ?_).symm
    · exact (Ideal.IsPrime.under 𝔸 P.asIdeal).ne_top
    · rw [Ideal.span_singleton_le_iff_mem]
      exact htP
  have : P.asIdeal.LiesOver (Ideal.span {t}) := ⟨hunder.symm⟩
  have : Module.Finite 𝔸 ↥(combRD_Bfin F) := IsIntegralClosure.finite 𝔸 𝔽 F _
  have : Algebra.EssFiniteType 𝔸 ↥(combRD_Bfin F) := inferInstance
  have : Finite (𝔸 ⧸ P.asIdeal.under 𝔸) := hunder ▸ combRD_finite_quot_finite ht0
  have : PerfectField (P.asIdeal.under 𝔸).ResidueField := inferInstance
  have hinj : Function.Injective (algebraMap 𝔸 ↥(combRD_Bfin F)) :=
    FaithfulSMul.algebraMap_injective _ _
  set I : Ideal ↥(combRD_Bfin F) := Ideal.span {algebraMap 𝔸 ↥(combRD_Bfin F) t} with hIdef
  have hmap : Ideal.map (algebraMap 𝔸 ↥(combRD_Bfin F)) (Ideal.span {t}) = I := by
    rw [Ideal.map_span, Set.image_singleton]
  have hI0 : I ≠ ⊥ := by
    rw [hIdef, Ne, Ideal.span_singleton_eq_bot]
    exact fun h ↦ ht0 (hinj (h.trans (map_zero _).symm))
  rw [← Ideal.ramificationIdx_eq_one_iff,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {t}) P.asIdeal
      (by rw [hmap]; exact hI0), hmap]
  have hdvd : P.asIdeal ∣ I := Ideal.dvd_iff_le.mpr (by
    rw [hIdef, Ideal.span_singleton_le_iff_mem]
    exact htP)
  have hndvd : ¬ P.asIdeal ^ 2 ∣ I := by
    intro h2
    obtain ⟨J, hJ⟩ := hdvd
    have hP0 : P.asIdeal ≠ 0 := P.ne_bot
    have hPJ : P.asIdeal ∣ J := by
      rw [hJ, pow_two] at h2
      exact (mul_dvd_mul_iff_left hP0).mp h2
    have hJle : J ≤ P.asIdeal := Ideal.le_of_dvd hPJ
    have hJI : J ≤ I := by
      intro b hb
      apply hrad
      rw [hJ]
      exact Ideal.mul_mem_mul (hJle hb) hb
    have hJ0 : J ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hJ
      exact hI0 hJ
    have hPJJ : P.asIdeal * J = 1 * J := by
      rw [one_mul]
      exact le_antisymm Ideal.mul_le_right (hJ ▸ hJI)
    have h1 : P.asIdeal = 1 := mul_right_cancel₀ hJ0 hPJJ
    exact P.isPrime.ne_top (h1.trans Ideal.one_eq_top)
  have he : emultiplicity P.asIdeal I = (1 : ℕ) := by
    rw [emultiplicity_eq_coe]
    exact ⟨by rwa [pow_one], hndvd⟩
  exact multiplicity_eq_of_emultiplicity_eq_some he

omit [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F] in
/-- **`tB` is radical** when every `c ∈ F` with `tc` and `tc²` integral over `𝔽₂[x]` is
integral (applied to `c = b/t` for `b² ∈ tB`). -/
theorem combRD_finite_radical {t : 𝔸} (ht : t ≠ 0)
    (hc : ∀ c : F, IsIntegral 𝔸 (algebraMap 𝔸 F t * c) →
      IsIntegral 𝔸 (algebraMap 𝔸 F t * c ^ 2) → IsIntegral 𝔸 c)
    (b : ↥(combRD_Bfin F)) (hb : b * b ∈ Ideal.span {algebraMap 𝔸 ↥(combRD_Bfin F) t}) :
    b ∈ Ideal.span {algebraMap 𝔸 ↥(combRD_Bfin F) t} := by
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.mp hb
  have htF : algebraMap 𝔸 F t ≠ 0 := fun h ↦
    ht ((FaithfulSMul.algebraMap_injective 𝔸 F) (h.trans (map_zero _).symm))
  have hcoe : ((algebraMap 𝔸 ↥(combRD_Bfin F) t : ↥(combRD_Bfin F)) : F) =
      algebraMap 𝔸 F t := rfl
  have hb'F : (b' : F) * algebraMap 𝔸 F t = (b : F) * (b : F) := by
    rw [← hcoe, ← Subalgebra.coe_mul, ← Subalgebra.coe_mul, hb']
  set c : F := (b : F) / algebraMap 𝔸 F t with hcdef
  have h1 : algebraMap 𝔸 F t * c = b := by
    rw [hcdef]
    field_simp
  have h2 : algebraMap 𝔸 F t * c ^ 2 = b' := by
    rw [hcdef]
    field_simp
    linear_combination -hb'F
  have hcint : IsIntegral 𝔸 c := hc c (h1 ▸ b.2) (h2 ▸ b'.2)
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨c, hcint⟩, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, hcoe, mul_comm]
  exact h1

end

end Ising3D
