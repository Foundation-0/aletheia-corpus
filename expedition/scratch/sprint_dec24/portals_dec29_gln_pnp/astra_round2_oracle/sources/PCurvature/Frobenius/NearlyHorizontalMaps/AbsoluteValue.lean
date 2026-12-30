import PCurvature.Frobenius.Divisibility
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Int.WithZero
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
namespace PCurvatureTheory.Frob.Near
open NumberField WithZeroMulInt
open scoped NNReal
variable {F K O : Type} [Field F] [NumberField F] [Field K] [CharZero K] [CommRing O] {p M : ℕ}

theorem exists_valuation (hO : Adic O p) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra O K) (v : Valuation K ℝ≥0),
    v.Integers O ∧ v p = (p : ℝ≥0)⁻¹ ∧ ∀ n : ℕ, n ≠ 0 → 1 ≤ n * v n := by
  obtain ⟨hp, irred⟩ := id hO
  have lt : (1 : ℝ≥0) < p := mod_cast hp.one_lt
  let K := FractionRing O
  let m := IsDiscreteValuationRing.maximalIdeal O
  let v : Valuation K ℝ≥0 := ⟨(toNNReal (ne_zero_of_lt lt)).comp (m.valuation K).toMonoidWithZeroHom, fun x y =>
    have mono := (toNNReal_strictMono lt).monotone
    (mono ((m.valuation K).map_add x y)).trans_eq mono.map_max⟩
  have hv : v.Integers O := ⟨IsFractionRing.injective O K, fun x => (toNNReal_le_one_iff lt).2 (m.valuation_le_one x),
    fun x h => IsDiscreteValuationRing.exists_lift_of_le_one ((toNNReal_le_one_iff lt).1 h)⟩
  have e : v p = (p : ℝ≥0)⁻¹ := by
    change toNNReal (ne_zero_of_lt lt) (m.valuation K p) = _
    rw [← map_natCast (algebraMap O K), m.valuation_of_algebraMap, m.intValuation_singleton irred.ne_zero irred.maximalIdeal_eq,
      toNNReal_neg_apply _ WithZero.exp_ne_zero]
    exact zpow_neg_one _
  refine ⟨K, _, inferInstance, _, v, hv, e, fun n hn => le_trans ?_
    (mul_le_mul' (Nat.cast_le.2 (Nat.le_of_dvd (by omega) (pow_padicValNat_dvd (p := p))))
      ((hv.le_of_dvd (hO.associated hn).symm.dvd).trans_eq (by rw [map_natCast])))⟩
  simp [e, hp.ne_zero]

variable (F M) in
def toAway : 𝓞 F →+* away F M := (algebraMap (𝓞 F) F).codRestrict _ fun x => ⟨0, by simpa using x.isIntegral_coe⟩

theorem exists_extension (hM : 0 < M) (f : away F M →+* K) : ∃ j : F →+* K, ∀ x : away F M, j x = f x := by
  have inj : Function.Injective (f.comp (toAway F M)) := by
    rw [RingHom.injective_iff_ker_eq_bot, ← Ideal.absNorm_eq_zero_iff]
    simpa only [RingHom.mem_ker, map_natCast, Nat.cast_eq_zero] using (RingHom.ker (f.comp (toAway F M))).absNorm_mem
  refine ⟨IsFractionRing.lift inj, fun x => ?_⟩
  obtain ⟨n, h⟩ := x.2
  have : IsFractionRing.lift inj ((M : F) ^ n * x) = f (M ^ n * x) := IsFractionRing.lift_algebraMap (K := F) inj ⟨_, h⟩
  simpa [hM.ne'] using this

end PCurvatureTheory.Frob.Near
