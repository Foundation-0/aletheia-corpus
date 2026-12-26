/- Reading edition
Proves the filtration properties of lifts from power-series lift and bounded fiber witness
inputs, using monotonicity and level estimates.
-/

import P.PureShimura.E.EvaluationsSeparatingLevelSubrings
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : IsRegularCoweight e) {d j : ℕ} {y : r.O}
theorem lift_filtration_properties_of_bounds (hOrderAux : PowerSeriesLiftProperties) (wt : boundedFiberWitnesses) : LiftFiltrationProperties := fun _ => ⟨2, two_pos, fun p e _ p2 r => ⟨mono r, iota_mem r, fun _ => exists_eq_of_mem_zero r hOrderAux, fun d j l => by
  have := hermitianDomain2 r
  haveI := Fact.mk e.v.hp.1
  obtain ⟨k, rfl⟩ : ∃ k, d = j + k := ⟨d - j, by omega⟩
  let u : r.A (j + k) := ⟨_, hFixed8 r _⟩
  let τ : r.A (j + k) := ⟨r.τ.1, pow_one r.τ.1 ▸ tau_pow_mem r _ 1⟩
  have a : u * τ ^ (j + k) = p := Subtype.ext (up r _)
  have p0 : (p : r.A (j + k)) ≠ 0 := fun z => r.of_boundedStrip.1.1.ne_zero (congrArg Subtype.val z)
  have : ∀ n : ℕ, ∃ q, (n + 1).factorial • q = (u * τ ^ k) ^ n ∧ u ^ (n - n / 2) ∣ q := fun n => by
    obtain ⟨v, m, c, w⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n + 1).factorial_ne_zero p e.v.hp.1.ne_one
    have b := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := n + 1) n.succ_ne_zero
    have b' := Nat.mul_le_mul (show 2 ≤ p - 1 by omega) ((padicValNat_dvd_iff_le (n + 1).factorial_ne_zero).1 ⟨m, w⟩)
    obtain ⟨s, rfl⟩ : ∃ s, n = v + (v + s) := ⟨n - 2 * v, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = j + k' := ⟨k - j, by omega⟩
    obtain ⟨z, hz⟩ := (isUnit_natCast_of_coprime_adic (isAdicComplete_span_upperUnit r _) e.v.hp.1 ⟨_, a.symm⟩ c).exists_right_inv
    refine ⟨u ^ (v + s) * (z * τ ^ (k' * v + (j + k') * s)), ?_, (pow_dvd_pow u (by omega)).mul_right _⟩
    rw [w, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, ← a]
    linear_combination (u * τ ^ (j + k')) ^ (v + (v + s)) * hz
  choose q cartanForm_map_one complement_mul_add using this
  refine ⟨u, u * τ ^ k, rfl, upperUnit_add_mul_pow r j k, ⟨.of_ne_zero p0, .of_ne_zero fun z => p0 (by rw [← a, pow_add, mul_left_comm, z, mul_zero]),
    isAdicComplete_span_upperUnit r _, Ideal.mem_span_singleton.2 ⟨_, a.symm⟩, Ideal.mem_span_singleton.2 ⟨_, rfl⟩, q, cartanForm_map_one, fun n => Ideal.mem_span_singleton.2
      ((dvd_pow_self u (by omega)).trans (complement_mul_add _)), fun s => Filter.eventually_atTop.2 ⟨2 * s, fun n b => ?_⟩⟩, exists_evaluation_of_small_valuation r hOrderAux wt, sector_and_auxiliary_inputs r hOrderAux wt⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow u (by omega)).trans (complement_mul_add n)⟩⟩
end PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts
