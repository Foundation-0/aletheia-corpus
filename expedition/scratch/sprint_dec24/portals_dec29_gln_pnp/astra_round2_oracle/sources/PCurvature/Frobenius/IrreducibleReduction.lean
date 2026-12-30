import PCurvature.Basic.FundamentalMatrix
import PCurvature.Frobenius.Divisibility

noncomputable section
namespace PCurvatureTheory.Frob
open Polynomial Matrix Filter
open scoped PowerSeries
variable {R K F ι μ : Type} [CommRing R] [CommRing K] [Field F] [Fintype ι] [DecidableEq ι]

namespace Below

def error (T : Sys R ι) (Y : Matrix ι ι R⟦X⟧) : Matrix ι ι R⟦X⟧ :=
  (T.q : R⟦X⟧) • Y.map (PowerSeries.derivative (R := R)) - T.A.map (fun a : R[X] => (a : R⟦X⟧)) * Y

variable {T : Sys R ι} {Y Z : Matrix ι ι R⟦X⟧}

theorem error_apply (i j) : error T Y i j = T.q * PowerSeries.derivative (Y i j) - ∑ a, (T.A i a : R⟦X⟧) * Y a j := rfl

theorem error_sub (i j) : error T (Y - Z) i j = error T Y i j - error T Z i j := by
  simp [error_apply, mul_sub]; ring

theorem error_mul (c : Matrix ι ι R) : error T (Y * c.map PowerSeries.C) = error T Y * c.map PowerSeries.C := by
  have : (Y * c.map PowerSeries.C).map (PowerSeries.derivative (R := R)) = Y.map (PowerSeries.derivative (R := R)) * c.map PowerSeries.C := by
    ext1 i j; simp [mul_apply, mul_comm]
  simp only [error, this, sub_mul, Matrix.smul_mul, Matrix.mul_assoc]

theorem error_map (f : R →+* K) (i j) : error (T.map f) (Y.map (PowerSeries.map f)) i j = (error T Y i j).map f := by
  have (y : R⟦X⟧) : PowerSeries.derivative (y.map f) = (PowerSeries.derivative y).map f := by ext; simp [PowerSeries.coeff_derivative]
  simp [error_apply, Sys.map, this]

theorem exists_cut {f : R →+* K} (inj : Function.Injective f) {Y : Matrix ι ι K⟦X⟧} (h : (T.map f).Solves Y) {L : ℕ}
    (int : ∀ i j, ∀ n ≤ L, ∃ r, f r = (Y i j).coeff n) :
    ∃ Z : Matrix ι ι R⟦X⟧, (∀ i j, ∀ n ≤ L, f ((Z i j).coeff n) = (Y i j).coeff n) ∧ ∀ i j, .X ^ L ∣ error T Z i j := by
  choose! r hr using int
  let Z : Matrix ι ι R⟦X⟧ := .of fun i j => .mk (r i j)
  refine ⟨Z, by simpa [Z] using hr, fun i j => ?_⟩
  have d (i j) : .X ^ (L + 1) ∣ (Z.map (PowerSeries.map f) - Y) i j := PowerSeries.X_pow_dvd_iff.2 fun n l => by simp [Z, hr i j n (by omega)]
  have : .X ^ L ∣ error (T.map f) (Z.map (PowerSeries.map f) - Y) i j := by
    rw [error_apply]
    refine dvd_sub (.mul_left (PowerSeries.X_pow_dvd_iff.2 fun n l => ?_) _)
      (Finset.dvd_sum fun a _ => ((pow_dvd_pow _ L.le_succ).trans (d a j)).mul_left _)
    rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_dvd_iff.1 (d i j) _ (by omega), zero_mul]
  rw [error_sub, error_map, show error (T.map f) Y = 0 from sub_eq_zero.2 h] at this
  simpa [PowerSeries.X_pow_dvd_iff, map_eq_zero_iff f inj] using this

theorem dvd_of_error {W : ℕ} (u : ∀ n, n + 1 < W → IsUnit (n + 1 : R)) (h : ∀ i j, .X ^ W ∣ error T Y i j)
    (z : ∀ i j, (Y i j).constantCoeff = 0) : ∀ n ≤ W, ∀ i j, .X ^ n ∣ Y i j
  | 0, _, _, _ => by simp
  | 1, _, i, j => by simpa [PowerSeries.X_dvd_iff] using z i j
  | n + 2, l, i, j => by
    have ih := dvd_of_error u h z (n + 1) (by omega)
    have d := (pow_dvd_pow _ (show n + 1 ≤ W by omega)).trans (h i j)
    have q : IsUnit (T.q : R⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using T.unit)
    rw [error_apply, dvd_sub_left (Finset.dvd_sum fun a _ => (ih a j).mul_left _), q.dvd_mul_left] at d
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    obtain c | rfl := Nat.lt_succ_iff_lt_or_eq.1 hk
    · exact PowerSeries.X_pow_dvd_iff.1 (ih i j) k c
    · simpa [PowerSeries.coeff_derivative, (u n l).mul_left_eq_zero] using PowerSeries.X_pow_dvd_iff.1 d n n.lt_succ_self

theorem exists_minor [Fintype μ] [DecidableEq μ] {v : μ → ℕ → F} (h : LinearIndependent F v) :
    ∃ w : μ → ℕ, (of fun a b => v b (w a)).det ≠ 0 := by
  have top := (span_flip_eq_top_iff_linearIndependent.2 h).ge
  let B := Module.Basis.ofSpan top
  let e := (Pi.basisFun F μ).indexEquiv B
  choose w hw using fun a => Module.Basis.ofSpan_subset top ⟨e a, rfl⟩
  refine ⟨w, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
  rw [show (of fun a b => v b (w a)).row = B ∘ e from funext hw]
  exact B.linearIndependent.comp e e.injective

variable {D W : ℕ}

def minor (w : Fin (D + 1) × ι × ι → ℕ) (Y : Matrix ι ι R⟦X⟧) : Matrix (Fin (D + 1) × ι × ι) (Fin (D + 1) × ι × ι) R :=
  of fun a b => (.X ^ b.1.1 * Y b.2.2 b.2.1).coeff (w a)

theorem trace_eq {h : Matrix ι ι R[X]} (d : ∀ i j, (h i j).natDegree ≤ D) : (h.map (fun a : R[X] => (a : R⟦X⟧)) * Y).trace =
    ∑ b : Fin (D + 1) × ι × ι, (h b.2.1 b.2.2).coeff b.1 • (.X ^ b.1.1 * Y b.2.2 b.2.1) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := congrArg (coeToPowerSeries.ringHom · * Y j i) (as_sum_range_C_mul_X_pow' (h i j) (Nat.lt_succ_of_le (d i j)))
  rw [map_sum, Finset.sum_range, Finset.sum_mul] at this
  simpa [PowerSeries.smul_eq_C_mul, mul_assoc] using this

theorem irredBelow_of_minor {T : Sys F ι} {Z : Matrix ι ι F⟦X⟧} {w : Fin (D + 1) × ι × ι → ℕ} {N : F} (hN : N ≠ 0)
    (u : ∀ n, n + 1 < W → IsUnit (n + 1 : F)) (hZ : ∀ i j, .X ^ W ∣ error T Z i j) (z : ∀ i j, (Z i j).constantCoeff = if i = j then N else 0)
    (hw : ∀ a, w a < W) (det : (minor w Z).det ≠ 0) : IrredBelow T D W := fun h Y d hY tr => by
  let c := N⁻¹ • Y.map PowerSeries.constantCoeff
  have near := dvd_of_error (T := T) (Y := Y - Z * c.map PowerSeries.C) u (fun i j => by
    rw [error_sub, error_mul]; exact (hY i j).sub (Finset.dvd_sum fun a _ => (hZ i a).mul_right _))
    (by simp [mul_apply, z, c, hN]) W le_rfl
  have d' (i j) : ((c.map C * h) i j).natDegree ≤ D := natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_C_mul_le _ _).trans (d a j)
  have t : .X ^ W ∣ (h.map (fun a : F[X] => (a : F⟦X⟧)) * (Y - Z * c.map PowerSeries.C)).trace :=
    Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => (near j i).mul_left _
  have e : c.map PowerSeries.C * h.map (fun a : F[X] => (a : F⟦X⟧)) = (c.map C * h).map fun a : F[X] => (a : F⟦X⟧) := by
    ext; simp [mul_apply]
  rw [mul_sub, trace_sub, dvd_sub_right tr, ← Matrix.mul_assoc, trace_mul_cycle, e, trace_eq d', PowerSeries.X_pow_dvd_iff] at t
  have := eq_zero_of_mulVec_eq_zero det (v := fun b => ((c.map C * h) b.2.1 b.2.2).coeff b.1) (funext fun a => by
    simpa [mulVec, dotProduct, minor, mul_comm (coeff _ _)] using t _ (hw a))
  ext i j n
  have : ((c.map C * h) i j).coeff n = 0 := if l : n < D + 1 then congr($this (⟨n, l⟩, i, j)) else coeff_eq_zero_of_natDegree_lt ((d' i j).trans_lt (by omega))
  simpa [mul_apply, c, mul_assoc, ← Finset.mul_sum, hN] using this

theorem eventually_ne_zero [IsDomain R] {a : R} (h : IsAlgebraic ℤ a) (ne : a ≠ 0) :
    ∀ᶠ p in atTop, ∀ (k : Type) [Field k] [CharP k p] (f : R →+* k), f a ≠ 0 := by
  obtain ⟨n, hn, d⟩ := h.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
  filter_upwards [eventually_gt_atTop n.natAbs] with p l k _ _ f e
  have : (n : k) = 0 := by simpa [e] using _root_.map_dvd f d
  exact l.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero ((CharP.intCast_eq_zero_iff k p n).1 this) hn)

theorem independent [CharZero F] {S : Sys F ι} (h : S.Irred) :
    LinearIndependent F fun (b : Fin (D + 1) × ι × ι) n => (.X ^ b.1.1 * S.fund b.2.2 b.2.1).coeff n := by
  refine Fintype.linearIndependent_iff.2 fun c e ⟨n, j, i⟩ => ?_
  have := h (.of fun i j => ∑ n : Fin (D + 1), C (c (n, j, i)) * X ^ n.1) (by
    ext k
    have := congr($e k)
    simp only [← coeToPowerSeries.ringHom_apply, of_apply, map_sum, Finset.sum_mul]
    simpa [Fintype.sum_prod_type_right, mul_assoc] using this)
  simpa [Fin.val_inj] using congr(($this i j).coeff n)

end Below
open Below

theorem eventually_irredBelow [NumberField F] {M : ℕ} {T : Sys (away F M) ι} (h : (T.map (away F M).subtype).Irred) (D : ℕ) :
    ∃ W, ∀ᶠ p in atTop, ∀ (k : Type) [Field k] [CharP k p] (f : away F M →+* k), IrredBelow (T.map f) D W := by
  classical
  set S := T.map (away F M).subtype
  obtain ⟨w, det⟩ := exists_minor (independent (D := D) h)
  obtain ⟨W, hW⟩ := Finite.exists_le (w · + 1)
  obtain ⟨N, hN, int⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun b : Fin (W + 1) × ι × ι => (S.fund b.2.1 b.2.2).coeff b.1)
  let Y := S.fund * (diagonal fun _ : ι => (N : F)).map PowerSeries.C
  have co (i j n) : (Y i j).coeff n = N * (S.fund i j).coeff n := by simp [Y, -map_intCast, mul_comm]
  obtain ⟨Z, eq, hZ⟩ := exists_cut (T := T) (Y := Y) (away F M).subtype_injective (S.solves_fund.mul_const _) (L := W) fun i j n l =>
    ⟨⟨(Y i j).coeff n, 0, by simpa [co] using int _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨n, by omega⟩, i, j)))⟩, rfl⟩
  have ne : (minor w Z).det ≠ 0 := fun e => by
    have : (away F M).subtype.mapMatrix (minor w Z) = (N : F) • minor w S.fund := by
      ext a b
      have := eq b.2.2 b.2.1 (w a - b.1) (by have := hW a; omega)
      simp only [RingHom.mapMatrix_apply, map_apply, minor, of_apply, Matrix.smul_apply, PowerSeries.coeff_X_pow_mul']
      split <;> simp only [this, co, smul_eq_mul, map_zero, mul_zero]
    have := congr(Matrix.det $this)
    rw [← RingHom.map_det, e] at this
    exact det (show (minor w S.fund).det = 0 by simpa [hN] using this)
  refine ⟨W, ?_⟩
  have alg (a : away F M) : IsAlgebraic ℤ a :=
    (isAlgebraic_algebraMap_iff (A := F) Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (.of_finite _ _))
  filter_upwards [eventually_ne_zero (alg _) ne, eventually_ne_zero (alg N) (by simpa), eventually_ge_atTop W] with p h₁ h₂ l k _ _ f
  refine irredBelow_of_minor (Z := Z.map (PowerSeries.map f)) (w := w) (h₂ k f) (fun n hn => Ne.isUnit fun e => ?_) (fun i j => ?_) (fun i j => ?_) hW ?_
  · have := Nat.le_of_dvd n.succ_pos ((CharP.cast_eq_zero_iff k p (n + 1)).1 (by simpa using e)); omega
  · simpa [error_map] using _root_.map_dvd (PowerSeries.map f) (hZ i j)
  · have : (Z i j).coeff 0 = if i = j then (N : away F M) else 0 := (away F M).subtype_injective (by
      have := congr($S.constantCoeff_fund i j)
      rw [eq i j 0 W.zero_le, co]; by_cases e : i = j <;> simp_all [one_apply])
    rw [map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, this, apply_ite f, map_zero]
  · convert h₁ k f
    rw [RingHom.map_det]; congr; ext a b; simp [minor, PowerSeries.coeff_X_pow_mul', apply_ite f]

end PCurvatureTheory.Frob
