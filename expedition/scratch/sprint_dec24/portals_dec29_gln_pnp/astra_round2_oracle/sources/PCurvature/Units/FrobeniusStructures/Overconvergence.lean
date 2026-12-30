import PCurvature.Frobenius.Divisibility
import PCurvature.Units.FrobeniusStructures.Taylor
import PCurvature.Units.TameSeries.Main
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

noncomputable section
namespace PCurvatureTheory.Diag.Lift
open Polynomial PowerSeries.WithPiTopology Frob Filter Topology Finset
open scoped PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {Q : ℤ_[p][X]} {c : ℤ_[p]} {α : ℂ_[p]} {F : ℂ_[p]⟦X⟧}

theorem inside_iff : Inside Q (algebraMap _ _ c) ↔ IsUnit (Q.eval c) := by
  rw [PadicInt.isUnit_iff, ← norm_algebraMap_int, ← aeval_algebraMap_apply_eq_algebraMap_eval]
  exact ⟨(·.norm), fun h => ⟨(norm_algebraMap_int c).trans_le c.norm_le_one, h⟩⟩

theorem isUnit_around (I : Inside Q α) : IsUnit (around α Q) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_around, isUnit_iff_ne_zero, ← norm_ne_zero_iff, I.norm]; simp

theorem tendsto_pow : Tendsto (‖(p : ℂ_[p])‖ ^ ·) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt

variable [two : Fact (p ≠ 2)]

theorem geoSeries_of_approx (I : Inside Q α) (e : algebraMap _ _ c = α) (C : ℕ)
    (h : ∀ j, ∃ k G, k ≤ C * j ∧ G.natDegree ≤ C * j ∧ NormLe (‖(p : ℂ_[p])‖ ^ j) (around α Q ^ k * F - around α G)) : GeoSeries F := by
  have a (P) : around α P = ((taylor c P : ℤ_[p][X]) : ℤ_[p]⟦X⟧).map (algebraMap _ _) := by
    rw [around_eq, ← e, ← map_taylor, polynomial_map_coe]
  have u : IsUnit ((taylor c Q).coeff 0) := by simpa using inside_iff.1 (e ▸ I)
  obtain ⟨w, hw⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := (taylor c Q : ℤ_[p]⟦X⟧))).2 (by simpa using u) |>.exists_right_inv
  choose k G hk hG h using h
  have r (n) : F.coeff n ∈ Set.range (algebraMap ℤ_[p] ℂ_[p]) := by
    refine (isCompact_range (AddMonoidHomClass.isometry_of_norm (algebraMap ℤ_[p] ℂ_[p]) norm_algebraMap_int).continuous).isClosed.mem_of_tendsto (b := atTop)
      (tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (tendsto_pow (p := p)))
      (.of_forall fun j => Set.mem_range_self ((w ^ k j * (taylor c (G j) : ℤ_[p][X])).coeff n))
    rw [norm_sub_rev, ← PowerSeries.coeff_map, ← map_sub]
    refine Inside.cancel (q := Q ^ k j) ⟨I.le, by simp [I.norm]⟩ ?_ n
    convert h j using 1
    rw [mul_sub, map_pow, a, a, ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, hw, one_pow, one_mul]
  choose f hf using r
  obtain rfl : F = (PowerSeries.mk f).map (algebraMap _ _) := by ext; simp [hf]
  refine geoSeries_overconvergent u ⟨C, fun j => ⟨k j, taylor c (G j), hk j, by simpa using hG j, pow_dvd_series.2 fun n => ?_⟩⟩
  have l := h j n
  rw [a, a, ← map_pow, ← map_mul, ← map_sub, PowerSeries.coeff_map, ← map_natCast (algebraMap ℤ_[p] ℂ_[p]), norm_algebraMap_int, norm_algebraMap_int] at l
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (l.trans_eq (by simp)))

theorem geoSeries_expansion (I : Inside Q α) (e : algebraMap _ _ c = α) {f} (h : Overconvergent Q f) : GeoSeries (expansion α f) :=
  h.elim fun C d => geoSeries_of_approx I e C fun j =>
    have ⟨k, G, a, b, d⟩ := d j
    ⟨k, G, a, b, by simpa using I.expansion_spec (P := Q ^ k) h (by simpa using d)⟩

theorem exists_sum (I : Inside Q α) (e : algebraMap _ _ c = α) (D : ℤ_[p][X]) (H : ℕ → ℤ_[p][X]) :
    ∃ F, HasSum (fun n => dp ((p : ℂ_[p]⟦X⟧) * around α D) n * (Ring.inverse (around α Q) ^ n * around α (H n))) F ∧
      NormLe ‖(p : ℂ_[p])‖ (F - around α (H 0)) ∧ ∀ d, (∀ n, (H n).natDegree ≤ n * d) → GeoSeries F := by
  have hw := Ring.mul_inverse_cancel _ (isUnit_around I)
  generalize Ring.inverse (around α Q) = w at hw ⊢
  choose γ hγ using fun n : ℕ => ((Adic.mk hp.out PadicInt.irreducible_p).factorial_dvd n).trans <|
    pow_dvd_pow (p : ℤ_[p]) (Nat.div_le_div_left (a := n) (c := 2) (by have := hp.out.two_le; have := two.out; omega) two_pos)
  set t := fun n => dp ((p : ℂ_[p]⟦X⟧) * around α D) n * (w ^ n * around α (H n)) with ht
  have a (n) : t n = p ^ ((n + 1) / 2) * (w ^ n * around α (C (γ n) * (D ^ n * H n))) := by
    have : (p : ℂ_[p]⟦X⟧) ^ n = p ^ ((n + 1) / 2) * (n.factorial * around α (C (γ n))) := by
      have := congr(around α (C $(hγ n)))
      simp only [map_pow, map_mul, map_natCast] at this
      rw [← this, ← pow_add]; congr 1; omega
    simp only [ht, dp, map_mul, map_pow]
    rw [smul_mul_assoc, inv_smul_eq_iff₀ (by positivity), Nat.cast_smul_eq_nsmul, mul_pow, this]; ring
  have b (n) : NormLe (‖(p : ℂ_[p])‖ ^ ((n + 1) / 2)) (t n) := by
    rw [a, ← mul_one (‖_‖ ^ _), ← map_natCast (PowerSeries.C (R := ℂ_[p])), ← map_pow]
    exact (NormLe.C (norm_pow _ _).le).mul (((I.cancel (hw ▸ .one)).pow n).mul' (normLe_around I.le _))
  obtain ⟨F, s⟩ : Summable t := (summable_iff_summable_coeff _).2 fun k => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    Nat.cofinite_eq_atTop ▸ squeeze_zero_norm (b · k) (tendsto_pow.comp (tendsto_atTop_atTop.2 fun m => ⟨2 * m, by omega⟩))
  have tail (m) : NormLe (‖(p : ℂ_[p])‖ ^ ((m + 1) / 2)) (F - ∑ n ∈ range m, t n) := fun k => by
    have s := (hasSum_iff_hasSum_coeff ℂ_[p]).1 s k
    rw [← hasSum_nat_add_iff' m] at s
    rw [map_sub, map_sum, ← s.tsum_eq]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (b _ k).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le (by omega))
  refine ⟨F, s, by simpa [ht, dp] using tail 1, fun d hd => geoSeries_of_approx I e (2 * (Q.natDegree + D.natDegree + d + 1)) fun j =>
    ⟨2 * j, ∑ n ∈ range (2 * j), C (p ^ ((n + 1) / 2) * γ n) * (Q ^ (2 * j - n) * (D ^ n * H n)), by gcongr; omega,
      natDegree_sum_le_of_forall_le _ _ fun n hn => ?_, ?_⟩⟩
  · grw [natDegree_C_mul_le, natDegree_mul_le, natDegree_mul_le, natDegree_pow_le, natDegree_pow_le, hd, Nat.sub_le, (mem_range.1 hn).le]; nlinarith
  · convert ((normLe_around I.le Q).pow (2 * j)).mul' (tail (2 * j)) using 1
    · congr 1; omega
    rw [mul_sub, mul_sum, map_sum]
    congr! 2 with n hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (mem_range.1 hn).le
    simp only [a, hm, Nat.add_sub_cancel_left, map_mul, map_pow, map_natCast]
    linear_combination (-p ^ ((n + 1) / 2) * around α (C (γ n)) * around α Q ^ m * around α D ^ n * around α (H n)) * pow_mul_pow_eq_one n hw

end PCurvatureTheory.Diag.Lift
