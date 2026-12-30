import PCurvature.Basic.GalochkinCondition
import PCurvature.Frobenius.NearlyHorizontalMaps.GaussNorm
import PCurvature.ZeroEstimate.Jets.Shidlovsky
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Valuation.Integral
namespace PCurvatureTheory.Frob.Near
open Polynomial Matrix Finset Filter NumberField
open scoped PowerSeries NNReal
variable {F K ι : Type} [Field F] [Field K] [Fintype ι] [DecidableEq ι] {v : Valuation K ℝ≥0}

def Usual (v : Valuation K ℝ≥0) : Prop := ∀ n : ℕ, n ≠ 0 → 1 ≤ n * v n

theorem le_one (j : F →+* K) {x : F} (h : IsIntegral ℤ x) : v (j x) ≤ 1 :=
  (Valuation.integer.integers v).mem_of_integral (h.map j.toIntAlgHom).tower_top

theorem exists_minor {α : Type} [Fintype α] {M : Matrix α ι F} (h : ∀ x, M *ᵥ x = 0 → x = 0) : ∃ ρ : ι → α, (M.submatrix ρ id).det ≠ 0 := by
  obtain ⟨κ, a, inj, span, free⟩ := exists_linearIndependent' F M.row
  have := Fintype.ofInjective a inj
  have e : ι ≃ κ := Fintype.equivOfCardEq (by
    rw [← finrank_span_eq_card free, span, ← rank_eq_finrank_span_row, Matrix.rank,
      LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero M.mulVecLin).2 h), Module.finrank_pi])
  exact ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (free.comp e e.injective))).ne_zero⟩

variable [NumberField F] {S : Sys F ι}

theorem Usual.liouville (hv : Usual v) (j : F →+* K) {x : F} (hx : IsIntegral ℤ x) (ne : x ≠ 0) {B : ℕ} (h : ∀ e : F →+* ℂ, ‖e x‖ ≤ B) :
    1 ≤ (B ^ Module.finrank ℚ F : ℕ) * v (j x) := by
  obtain ⟨x, rfl⟩ : ∃ y : 𝓞 F, y = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  refine (hv (Algebra.norm ℤ x).natAbs (by simpa using ne)).trans (mul_le_mul' (Nat.cast_le.2 ?_) ?_)
  · have := congr(‖$(Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F))‖)
    rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast, norm_prod] at this
    rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs, this, Nat.cast_pow, ← AlgHom.card ℚ F ℂ, ← card_univ, ← prod_const]
    gcongr with e
    exact h e
  · have := congr(j (algebraMap _ F $hy))
    simp only [map_natCast, map_mul] at this
    rw [this, map_mul]
    exact mul_le_of_le_one_right' (le_one j y.2)

theorem eventually_le (hG : S.IsG) : ∀ᶠ w : ℕ in atTop, ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0), Usual v → ∀ (j : F →+* K) W a b,
    InitialCoeffsLe v W (w ^ W) ((S.fund a b).map j) := by
  obtain ⟨C, h⟩ := SmallDenominators.exists_common fun i : ι × ι => hG.2 i.1 i.2
  filter_upwards [eventually_ge_atTop C] with w hw K _ v hv j W a b k hk
  obtain ⟨D, pos, le, h⟩ := h W
  have := le_one (v := v) j (h (a, b) k hk)
  simp only [map_mul, map_natCast] at this
  refine (le_mul_of_one_le_left' (hv D pos.ne')).trans ?_
  grw [PowerSeries.coeff_map, mul_assoc, this, mul_one, le, hw, Nat.cast_pow]

theorem exists_rows (hI : S.Irred) : ∃ w, ∀ n ≠ 0, ∃ ρ : (ι × ι) × Fin n → ℕ, (∀ s, ρ s < w * n) ∧ (jets (fun i => S.fund i.1 i.2) n ρ).det ≠ 0 := by
  obtain ⟨C, h⟩ := shidlovsky S.unit.ne_zero fun i : ι × ι => S.derivative_mem_span (S.fund_mem_span i.1 i.2)
  refine ⟨Fintype.card (ι × ι) + C, fun n hn => ?_⟩
  refine (exists_minor (M := jets (fun i : ι × ι => S.fund i.1 i.2) n (@Fin.val ((Fintype.card (ι × ι) + C) * n))) fun x hx => ?_).elim
    fun ρ hρ => ⟨fun s => ρ s, fun s => (ρ s).2, hρ⟩
  classical
  let g (i : ι × ι) : F[X] := ofFn n fun k => x (i, k)
  have deg (i : ι × ι) (k) (l : k ≥ n) : (g i).coeff k = 0 := ofFn_coeff_eq_zero_of_ge _ l
  have e : x = fun t => (g t.1 : F⟦X⟧).coeff t.2 := by simp [g]
  have := h n g (fun i => natDegree_le_iff_coeff_eq_zero.2 fun k l => deg i k l.le) (PowerSeries.X_pow_dvd_iff.2 fun k hk => by
    have := congrFun hx ⟨k, by nlinarith [Nat.pos_of_ne_zero hn]⟩
    rw [e] at this
    exact (jets_mulVec (h := fun i => (g i : F⟦X⟧)) _ (by simpa only [Polynomial.coeff_coe]) _ :).symm.trans this)
  have := Fintype.linearIndependent_iff.1 (S.irred_iff.1 hI) g (by simpa only [Fund.poly_smul])
  exact e.trans (by ext; simp [this])

theorem eventually_stable_bound (hG : S.IsG) (hI : S.Irred) : ∀ᶠ w : ℕ in atTop, ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0), Usual v → ∀ j : F →+* K, ∀ n ≠ 0,
    CoeffsBoundGaussNorm v n (w * n) (w ^ n) fun i : ι × ι => (S.fund i.1 i.2).map j := by
  obtain ⟨C, den⟩ := SmallDenominators.exists_common fun i : ι × ι => hG.2 i.1 i.2
  obtain ⟨w₀, rows⟩ := exists_rows hI
  have (e : F →+* ℂ) : ∀ᶠ A : ℕ in atTop, ∀ k a b, ‖e ((S.fund a b).coeff k)‖ ≤ A ^ k := by
    obtain ⟨A, _, h⟩ := (S.map e).exists_norm_fund_le
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with A' l k a b
    exact le_trans (by simpa [Sys.fund_map] using h k a b) (pow_le_pow_left₀ (by linarith) l k)
  obtain ⟨A, hA, size⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 this)).exists
  let r := Fintype.card (ι × ι)
  filter_upwards [eventually_ge_atTop (2 * w₀), eventually_ge_atTop ((2 ^ r * (C * A) ^ w₀) ^ (4 * r * Module.finrank ℚ F))]
    with w hw hw' K _ v hv j n hn
  obtain ⟨ρ, hρ, ne⟩ := rows (2 * n) (by omega)
  obtain ⟨D, pos, le, int⟩ := den (w₀ * (2 * n))
  let y (i : ι × ι) : F⟦X⟧ := .C (D : F) * S.fund i.1 i.2
  suffices CoeffsBoundGaussNorm v n (w₀ * (2 * n)) (w ^ n) fun i => (y i).map j from fun h c deg small => this h c deg (by
    simpa [y, mul_sum, mul_left_comm] using (small.C_mul D).mono (W' := w₀ * (2 * n)) (by nlinarith) (mul_le_of_le_one_left' (natCast_le v D)))
  refine firm_of_large_minor (fun i k l => by simpa only [y, PowerSeries.coeff_map, PowerSeries.coeff_C_mul] using le_one j (int i k l)) hρ hn ?_
  have eq : jets y (2 * n) ρ = (D : F) • jets (fun i => S.fund i.1 i.2) (2 * n) ρ := by ext; simp [jets, y, mul_left_comm _ (PowerSeries.C _), -map_natCast]
  have low (s t) : IsIntegral ℤ (jets y (2 * n) ρ s t) ∧ ∀ e : F →+* ℂ, ‖e (jets y (2 * n) ρ s t)‖ ≤ (C * A) ^ (w₀ * (2 * n)) := by
    simp only [jets, of_apply, PowerSeries.coeff_X_pow_mul', y, PowerSeries.coeff_C_mul]
    have := hρ s
    split_ifs
    · refine ⟨int _ _ (by omega), fun e => ?_⟩
      grw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, size, le, mul_pow, Nat.cast_pow]
      gcongr
      exacts [mod_cast hA, by omega]
    · exact ⟨isIntegral_zero, fun e => by rw [map_zero, norm_zero]; positivity⟩
  let m := r * (2 * n)
  refine (hv.liouville j (IsIntegral.det fun s t => (low s t).1) (by simp [eq, ne, pos.ne'])
    (B := (2 ^ m) ^ m * ((C * A) ^ (w₀ * (2 * n))) ^ m) fun e => ?_).trans (mul_le_mul' ?_ (le_of_eq ?_))
  · rw [e.map_det]
    refine (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (‖·‖ : ℂ → ℝ)) fun s t => (low s t).2 e).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (m.factorial_le_pow.trans (Nat.pow_le_pow_left m.lt_two_pow_self.le m))
  · norm_cast
    refine le_trans (le_of_eq ?_) (Nat.pow_le_pow_left (Nat.pow_le_pow_left hw' n) n)
    simp only [m, mul_pow, ← pow_mul]
    ring
  · rw [j.map_det]
    congr 2
    ext s t
    simp [jets, ← PowerSeries.coeff_map j, -PowerSeries.coeff_map]

end PCurvatureTheory.Frob.Near
