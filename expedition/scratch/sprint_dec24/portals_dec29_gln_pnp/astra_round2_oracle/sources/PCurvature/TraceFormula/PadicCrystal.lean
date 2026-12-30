import PCurvature.Basic.BaseChange
import PCurvature.Basic.FundamentalMatrix
import PCurvature.Frobenius.Defs
import PCurvature.TraceFormula.PoleReduction.Main
import PCurvature.TraceFormula.OverconvergentSeries.Main
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace PCurvatureTheory.Trace.Padic
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℤ_[p][X]} {f : ℤ_[p]⟦X⟧}

abbrev incl : ℤ_[p] →+* ℂ_[p] := algebraMap _ _

theorem incl_eq (x : ℤ_[p]) : incl x = algebraMap ℚ_[p] ℂ_[p] x := rfl

@[simp] theorem norm_incl (x : ℤ_[p]) : ‖incl x‖ = ‖x‖ := PadicComplex.norm_extends' p x

theorem norm_prime : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (incl (p := p)), norm_incl, PadicInt.norm_p]

theorem norm_prime_lt : ‖(p : ℂ_[p])‖ < 1 := norm_prime (p := p) ▸ inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)

theorem stable (hq : IsUnit (q.coeff 0)) : Stable (q.map incl) p where
  le_one k := by simpa only [coeff_map, norm_incl] using PadicInt.norm_le_one _
  zero := by simpa only [coeff_map, norm_incl] using PadicInt.isUnit_iff.1 hq
  one_lt := hp.out.one_lt
  small := norm_prime_lt
  frob k := by
    rw [← map_expand, ← Polynomial.map_pow, ← Polynomial.map_sub, coeff_map, norm_incl, ← PadicInt.mem_nonunits,
      ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, ← coeff_map]
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self, coeff_zero]

theorem exists_dvd (h : Overconvergent q f) : ∃ C > 0, ∀ n k, (q.natDegree + 1) * n ≤ k →
    (p : ℤ_[p]) ^ (n / C) ∣ PowerSeries.coeff k ((q : ℤ_[p]⟦X⟧) ^ n * f) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C + 1, C.succ_pos, fun n k hk => ?_⟩
  have le := Nat.mul_div_le n (C + 1)
  generalize n / (C + 1) = j at le
  obtain rfl | pos := j.eq_zero_or_pos
  · simp
  obtain ⟨m, G, hm, hG, u, hu⟩ := h j
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by nlinarith)
  have e : (q : ℤ_[p]⟦X⟧) ^ (m + l) * f = (q ^ l * G : ℤ_[p][X]) + PowerSeries.C ((p : ℤ_[p]) ^ j) * ((q : ℤ_[p]⟦X⟧) ^ l * u) := by
    simp only [coe_mul, Polynomial.coe_pow, map_pow, map_natCast]
    linear_combination (q : ℤ_[p]⟦X⟧) ^ l * hu
  have deg : (q ^ l * G).natDegree < k := (natDegree_mul_le_of_le natDegree_pow_le hG).trans_lt (by nlinarith [Nat.zero_le (q.natDegree * m)])
  rw [e, map_add, coeff_coe, coeff_eq_zero_of_natDegree_lt deg, zero_add, PowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

theorem natDegree_incl (q : ℤ_[p][X]) : (q.map incl).natDegree = q.natDegree :=
  natDegree_map_eq_of_injective ((injective_iff_map_eq_zero _).2 fun x h => norm_eq_zero.1 (by rw [← norm_incl, h, norm_zero])) q

theorem pow_mul_map (n : ℕ) : (q.map incl : ℂ_[p]⟦X⟧) ^ n * f.map incl = ((q : ℤ_[p]⟦X⟧) ^ n * f).map incl := by
  rw [map_mul, map_pow, polynomial_map_coe]

theorem norm_le_of_dvd {x : ℤ_[p]} {j : ℕ} (h : (p : ℤ_[p]) ^ j ∣ x) : ‖x‖ ≤ (p : ℝ)⁻¹ ^ j := by
  obtain ⟨y, rfl⟩ := h
  simpa only [norm_mul, norm_pow, PadicInt.norm_p] using mul_le_of_le_one_right (by positivity) y.norm_le_one

theorem isOver (h : Overconvergent q f) : Over (q.map incl) (f.map incl) := by
  obtain ⟨C, hC, h⟩ := exists_dvd h
  have pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hlog : 0 < log p := log_pos (mod_cast hp.out.one_lt)
  refine ⟨log p / C, by positivity, exp (log p), fun n k hk => ?_⟩
  rw [natDegree_incl] at hk
  rw [pow_mul_map, PowerSeries.coeff_map, norm_incl, ← exp_add]
  refine (norm_le_of_dvd (h n k hk)).trans ((log_le_iff_le_exp (by positivity)).1 ?_)
  have : (n : ℝ) / C ≤ (n / C : ℕ) + 1 := (div_le_iff₀' (by positivity)).2 (mod_cast (Nat.lt_mul_div_succ n hC).le)
  rw [log_pow, log_inv]
  linear_combination log p * this

theorem value_eq (hq : IsUnit (q.coeff 0)) (h : Overconvergent q f) {α : ℂ_[p]} (hα : ‖α‖ ≤ 1) (hu : ‖aeval α q‖ = 1) :
    PCurvatureTheory.value q α f = Trace.value (q.map incl) α (f.map incl) := by
  have U := (stable hq).toUnital
  have hu' : ‖(q.map incl).eval α‖ = 1 := by rwa [eval_map_algebraMap]
  let P z := ∀ (j k : ℕ) (G : ℤ_[p][X]), (p : ℤ_[p]⟦X⟧) ^ j ∣ (q : ℤ_[p]⟦X⟧) ^ k * f - G → ‖aeval α q ^ k * z - aeval α G‖ ≤ ‖(p : ℂ_[p])‖ ^ j
  have ours : P (Trace.value (q.map incl) α (f.map incl)) := by
    rintro j k G ⟨u, e⟩
    have o := (over_coe U (q.map incl ^ k)).mul U (isOver h)
    have := norm_value_le U hα hu' (o.add (over_coe U (-G.map incl))) (b := ‖(p : ℂ_[p])‖ ^ j) fun l => by
      rw [Polynomial.coe_pow, pow_mul_map, Polynomial.coe_neg, polynomial_map_coe, ← sub_eq_add_neg, ← map_sub, e, PowerSeries.coeff_map, norm_incl, norm_prime,
        ← map_natCast PowerSeries.C, ← map_pow, PowerSeries.coeff_C_mul]
      exact norm_le_of_dvd (dvd_mul_right _ _)
    rwa [value_add U hα hu' o (over_coe U _), value_mul U hα hu' (over_coe U _) (isOver h), value_coe U hα hu', value_coe U hα hu', eval_pow, eval_neg,
      eval_map_algebraMap, eval_map_algebraMap, ← sub_eq_add_neg] at this
  have theirs : P (PCurvatureTheory.value q α f) := Classical.epsilon_spec (p := P) ⟨_, ours⟩
  obtain ⟨C, h⟩ := h
  refine eq_of_norm_sub_le_zero (ge_of_tendsto' (mul_zero (2 : ℝ) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt (p := p))).const_mul 2) fun j => ?_)
  obtain ⟨k, G, -, -, d⟩ := h j
  have := norm_sub_le_of_le (theirs j k G d) (ours j k G d)
  rwa [sub_sub_sub_cancel_right, ← mul_sub, norm_mul, norm_pow, hu, one_pow, one_mul, ← two_mul] at this

variable {T : Sys ℤ_[p] ι}

theorem mem_points_iff {n : ℕ} (hn : 0 < n) {α : ℂ_[p]} : α ∈ points (T.q.map incl) (p ^ n) ↔ α ∈ T.points n := by
  rw [mem_points (one_lt_pow₀ hp.out.one_lt hn.ne'), eval_map_algebraMap]; rfl

def lift (Φ : Crystal T) : Matrix ι ι ℂ_[p]⟦X⟧ := Φ.g.map (PowerSeries.map incl)

theorem frobAt_lift (Φ : Crystal T) {n : ℕ} (hn : 0 < n) {α : ℂ_[p]} (hα : α ∈ T.points n) : frobAt (T.q.map incl) p (lift Φ) α n = Φ.frob n α := by
  have le : ‖α‖ ≤ 1 := by
    by_contra! lt
    exact (lt_self_pow₀ lt (one_lt_pow₀ hp.out.one_lt hn.ne')).ne (by rw [← norm_pow, hα.1])
  have le' i : ‖α ^ p ^ i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) le
  have unit i : ‖aeval (α ^ p ^ i) T.q‖ = 1 := by
    induction i with
    | zero => simpa using hα.2
    | succ i ih => rwa [← eval_map_algebraMap, pow_succ, pow_mul, (stable T.unit).norm_eval_pow (le' i), eval_map_algebraMap]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  ext a b
  exact (value_eq T.unit (Φ.overconvergent a b) (le' i) (unit i)).symm

theorem lift_mul (Φ : Crystal T) : lift Φ * Φ.ginv.map (PowerSeries.map incl) = 1 := by
  rw [lift, ← Matrix.map_mul, Φ.mul_inverse₂]; simp

theorem det_lift (Φ : Crystal T) : ((lift Φ).map PowerSeries.constantCoeff).det ≠ 0 := by
  have := ((isUnit_det_of_right_inverse (lift_mul Φ)).map (PowerSeries.constantCoeff (R := ℂ_[p]))).ne_zero
  rwa [RingHom.map_det] at this

theorem isCrystal (Φ : Crystal T) (apart : Apart (T.q.map incl)) (tame : (T.map incl).Tame) : IsCrystal (T.map incl) p (lift Φ) := by
  have fund : Φ.Y.map (PowerSeries.map incl) = (T.map incl).fund := (Φ.solves.map incl).eq_fund (by
    rw [← Matrix.map_one (incl (p := p)) (map_zero _) (map_one _), ← Φ.initial]; rfl)
  have frob : IsFrobenius (T.map incl) p (lift Φ) := by
    refine ⟨stable T.unit, fun a b => isOver (Φ.overconvergent a b), ?_⟩
    have := congrArg (Matrix.map · (PowerSeries.map incl)) Φ.horizontal.symm
    simp only [Matrix.map_mul] at this
    rw [← fund]
    convert this using 2
    · ext1 a b
      simp only [lift, Matrix.map_apply, PowerSeries.map_C]; rfl
    · rfl
    · ext a b k
      simp [stretch, PowerSeries.coeff_expand, apply_ite (incl (p := p))]
  exact ⟨frob, apart, tame, frob.solvable (lift_mul Φ) ⟨1, fun a b k => by
    simpa only [Matrix.map_apply, PowerSeries.coeff_map, norm_incl] using PadicInt.norm_le_one _⟩⟩

theorem eventually_norm {F : Type*} [Field F] [NumberField F] {z : F} (hz : z ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : F →+* ℚ_[p]), ‖f z‖ = 1 := by
  have le (z : F) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : F →+* ℚ_[p]), ‖f z‖ ≤ 1 := by
    obtain ⟨M, hM, int⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
    filter_upwards [eventually_gt_atTop M.natAbs] with p hp _ f
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((int.map f.toIntAlgHom).tower_top (A := ℤ_[p]))
    have one : ‖(M : ℚ_[p])‖ = 1 := (Padic.norm_int_le_one M).eq_of_not_lt fun h =>
      hp.not_ge (Nat.le_of_dvd (by positivity) (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h)))
    have : ‖algebraMap ℤ_[p] ℚ_[p] y‖ ≤ 1 := y.2
    simpa [hy, one] using this
  filter_upwards [le z, le z⁻¹] with p h h' _ f
  exact (h f).antisymm ((inv_le_one₀ (by simpa using hz)).1 (by simpa using h' f))

theorem eventually_apart {F : Type*} [Field F] [NumberField F] {q : F[X]} (hq : q ≠ 0) (splits : q.Splits) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : F →+* ℚ_[p]), Apart (q.map ((algebraMap ℚ_[p] ℂ_[p]).comp f)) := by
  classical
  filter_upwards [eventually_norm (leadingCoeff_ne_zero.2 hq), (eventually_all_finset q.roots.toFinset.offDiag).2 fun x hx =>
    eventually_norm (sub_ne_zero.2 (Finset.mem_offDiag.1 hx).2.2)] with p lead diff _ f
  have norm x : ‖(algebraMap ℚ_[p] ℂ_[p]).comp f x‖ = ‖f x‖ := PadicComplex.norm_extends' p _
  refine ⟨by rw [leadingCoeff_map, norm, lead], fun s t hs ht ne => ?_⟩
  rw [← mem_roots (Polynomial.map_ne_zero hq), splits.roots_map, Multiset.mem_map] at hs ht
  obtain ⟨s, hs, rfl⟩ := hs
  obtain ⟨t, ht, rfl⟩ := ht
  rw [← map_sub, norm]
  exact diff (s, t) (Finset.mem_offDiag.2 ⟨Multiset.mem_toFinset.2 hs, Multiset.mem_toFinset.2 ht, fun e => ne (congrArg _ e)⟩) f

end PCurvatureTheory.Trace.Padic
