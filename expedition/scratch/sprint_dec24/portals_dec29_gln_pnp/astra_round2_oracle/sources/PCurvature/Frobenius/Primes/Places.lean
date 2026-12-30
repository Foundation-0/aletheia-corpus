import PCurvature.Frobenius.Divisibility
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Adjoin.PowerBasis

namespace PCurvatureTheory.Frob.Primes
open Polynomial Filter NumberField
variable {F : Type} [Field F] [NumberField F] {p M : ℕ}

theorem exists_hom (O : Type) {L : Type} [CommRing O] [Field L] [Algebra O L] [IsFractionRing O L] [IsIntegrallyClosed O] (e : F →+* L)
    (u : IsUnit (M : O)) : ∃ f : away F M →+* O, (algebraMap O L).comp f = e.comp (away F M).subtype := by
  have (x : away F M) : ∃ y, algebraMap O L y = e x := by
    obtain ⟨n, h⟩ := x.2
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O)).1 (h.map e.toIntAlgHom).tower_top
    obtain ⟨y, rfl⟩ := (u.pow n).dvd (a := y)
    exact ⟨y, ((u.pow n).map (algebraMap O L)).mul_left_cancel (by rw [← map_mul, hy]; simp)⟩
  choose f hf using this
  refine ⟨⟨⟨⟨f, ?_⟩, fun x y => ?_⟩, ?_, fun x y => ?_⟩, RingHom.ext hf⟩ <;> apply IsFractionRing.injective O L <;> simp [hf]

theorem exists_isFrob (hp : p.Prime) (hM : ¬p ∣ M) (hd : ¬(p : ℤ) ∣ discr F) (P : Ideal (𝓞 F)) [P.IsPrime] (m : ↑p ∈ P) {φ : F ≃ₐ[ℚ] F}
    (h : ∀ x, φ • x - x ^ p ∈ P) : ∃ (O : Type) (_ : CommRing O) (f : away F M →+* O), Adic O p ∧ IsFrob p f φ := by
  have := Fact.mk hp
  let O := Localization.AtPrime P
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) (P := P) (P.ne_bot_iff.2 ⟨_, m, mod_cast hp.ne_zero⟩) O
  have max : IsLocalRing.maximalIdeal O = .span {(p : O)} := by
    have : P.LiesOver (.span {(p : ℤ)}) := ⟨Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' (by simpa)⟩
    let := Localization.AtPrime.algebraOfLiesOver (.span {(p : ℤ)}) P
    simpa [Ideal.map_span] using ((Algebra.isUnramifiedAt_iff_map_eq ℤ (.span {(p : ℤ)}) P).1
      ((not_dvd_discr_iff_forall_mem F (𝓞 F) (Nat.prime_iff_prime_int.1 hp)).1 hd P ‹_› (by simpa))).2.symm
  have : CharZero O := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (𝓞 F) O)
  have adic : Adic O p := ⟨hp, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 max⟩
  let : Algebra O F := (Localization.mapToFractionRing F _ O P.primeCompl_le_nonZeroDivisors).toAlgebra
  have : IsScalarTower (𝓞 F) O F := .of_algHom (Localization.mapToFractionRing F _ O P.primeCompl_le_nonZeroDivisors)
  have : IsFractionRing O F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl O F
  obtain ⟨f, hf⟩ := exists_hom O (.id F) (adic.isUnit_natCast hM)
  replace hf (x) : algebraMap O F (f x) = x := congr($hf x)
  have int (x : away F M) (i : IsIntegral ℤ x.1) : (p : O) ∣ f (conj φ x) - f x ^ p := by
    have e (x : away F M) (y : 𝓞 F) (e : x.1 = y) : f x = algebraMap _ O y :=
      IsFractionRing.injective O F (by rw [hf, e, ← IsScalarTower.algebraMap_apply])
    let y : 𝓞 F := ⟨x, i⟩
    rw [e x y rfl, e (conj φ x) (φ • y) rfl, ← map_pow, ← map_sub, ← Ideal.mem_span_singleton, ← max]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff O P _).2 (h y)
  refine ⟨O, _, f, adic, fun x => ?_⟩
  obtain ⟨n, i⟩ := x.2
  rw [← ((adic.isUnit_natCast hM).pow n).dvd_mul_left]
  convert (int (M ^ n * x) i).sub ((int (M ^ n) ((M : 𝓞 F).2.pow n)).mul_right (f x ^ p)) using 1
  simp only [map_mul, map_pow, map_natCast]; ring

variable (F) in
theorem eventually_embeds : ∀ᶠ p in atTop, ∀ [Fact p.Prime] (P : Ideal (𝓞 F)), P.absNorm = p → Nonempty (F →+* ℚ_[p]) := by
  obtain ⟨B, i⟩ : ∃ B : PowerBasis ℚ F, IsIntegral ℤ B.gen := by
    let B := Field.powerBasisOfFiniteOfSeparable ℚ F
    obtain ⟨c, c0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic B.gen)).exists_integral_multiple
    refine ⟨.ofAdjoinEqTop (x := c • B.gen) (.of_finite ..) (B.adjoin_eq_top_of_gen_mem_adjoin ?_), by simpa using i⟩
    simpa [Rat.smul_def, c0] using Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ (c • B.gen)) (c : ℚ)⁻¹
  let a : 𝓞 F := ⟨B.gen, i⟩
  let g := minpoly ℤ B.gen
  have eq : minpoly ℚ B.gen = g.map (algebraMap ℤ ℚ) := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have zero (g : ℤ[X]) : aeval a g = 0 ↔ aeval B.gen g = 0 := (aeval_algebraMap_eq_zero_iff F a g).symm
  have sep : aeval a (derivative g) ≠ 0 := by
    simpa only [ne_eq, zero, eq, derivative_map, aeval_map_algebraMap] using
      (Algebra.IsSeparable.isSeparable ℚ B.gen).aeval_derivative_ne_zero (minpoly.aeval ℚ B.gen)
  filter_upwards [eventually_gt_atTop (Ideal.span {aeval a (derivative g)}).absNorm] with p l hp P hP
  have card : Nat.card (𝓞 F ⧸ P) = p := hP
  have : Fintype (𝓞 F ⧸ P) := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (card ▸ hp.1.ne_zero))
  let e := ZMod.ringEquivOfPrime (𝓞 F ⧸ P) hp.1 (by simpa using card)
  obtain ⟨n, hn⟩ := (e.surjective.comp ZMod.intCast_surjective) (Ideal.Quotient.mk P a)
  have mem (g : ℤ[X]) : ‖aeval (n : ℤ_[p]) g‖ < 1 ↔ aeval a g ∈ P := by
    have cast (R : Type) [CommRing R] [Algebra ℤ R] : aeval (n : R) g = (g.eval n : ℤ) := by
      simpa only [eq_intCast] using aeval_algebraMap_apply_eq_algebraMap_eval (A := R) n g
    have := aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ P) a g
    rw [Ideal.Quotient.mkₐ_eq_mk, ← hn, Function.comp_apply, map_intCast, cast] at this
    rw [cast, PadicInt.norm_int_lt_one_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← e.map_eq_zero_iff, map_intCast, this, Ideal.Quotient.eq_zero_iff_mem]
  have unit : ‖aeval (n : ℤ_[p]) (derivative g)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun h =>
    l.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa)) (hP ▸ Ideal.absNorm_dvd_absNorm_of_le (P.span_singleton_le_iff_mem.2 ((mem _).1 h))))
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := g) (a := (n : ℤ_[p])) (by rw [unit, one_pow, mem, (zero g).2 (minpoly.aeval ..)]; simp)
  exact ⟨(B.lift (algebraMap _ ℚ_[p] z) (by rw [eq, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero])).toRingHom⟩

end PCurvatureTheory.Frob.Primes
