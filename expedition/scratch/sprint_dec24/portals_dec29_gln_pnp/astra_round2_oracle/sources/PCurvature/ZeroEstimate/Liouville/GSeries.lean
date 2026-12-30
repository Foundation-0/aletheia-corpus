import PCurvature.ZeroEstimate.Liouville.Tempered
import PCurvature.ZeroEstimate.Basic
import PCurvature.Basic.GalochkinCondition

namespace PCurvatureTheory.Zero
open NumberField Polynomial Finset
open scoped PowerSeries
variable {F ι τ : Type*} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype τ] {y z : F⟦X⟧} {S : Sys F ι}

def GSeries (y : F⟦X⟧) : Prop := Tempered id fun n => PowerSeries.coeff n y

namespace GSeries

theorem small (h : GSeries y) : SmallDenominators y :=
  Exists.imp (fun _ h n => (h n).imp fun _ h => ⟨h.1, h.2.1, fun k hk => (h.2.2 k hk).1⟩) h

theorem sum {μ : Type*} {s : Finset μ} {y : μ → F⟦X⟧} (h : ∀ m, GSeries (y m)) : GSeries (∑ m ∈ s, y m) := by
  simpa only [GSeries, map_sum] using Tempered.sum s h

theorem mul (hy : GSeries y) (hz : GSeries z) : GSeries (y * z) := by
  simp only [GSeries, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
  exact .sigma 2 (fun n => by simpa using (n + 1).lt_two_pow_self.le)
    ((Tempered.comp hy (fun p : Σ n : ℕ, Fin (n + 1) => p.2) 1 fun p => by simpa using p.2.2).mul
      (Tempered.comp hz (fun p : Σ n : ℕ, Fin (n + 1) => p.1 - p.2) 1 fun p => by dsimp; omega))

theorem coe (f : F[X]) : GSeries (f : F⟦X⟧) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa [GSeries] using Tempered.add hf hg
  | monomial n a => simpa only [GSeries, coeff_coe, coeff_monomial] using (Tempered.const a).ite (n = ·)

theorem of_derivative (h : GSeries (PowerSeries.derivative y)) : GSeries y := by
  have := h.small.of_derivative ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic _))
  obtain ⟨C, h⟩ := h
  choose D _ _ h using h
  have h0 := house_nonneg (PowerSeries.coeff 0 y)
  refine Tempered.mk this (r := C + house (PowerSeries.coeff 0 y)) (by positivity) fun n => ?_
  cases n with
  | zero => simp
  | succ n =>
    have := (h (n + 2) n (by simp)).2
    dsimp only at this
    rw [PowerSeries.coeff_derivative, mul_comm, ← Nat.cast_succ, house_nat_mul] at this
    exact ((le_mul_of_one_le_left (house_nonneg _) (by simp)).trans this).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem fund {a b : ι} (h : SmallDenominators (S.fund a b)) : GSeries (S.fund a b) := by
  choose C hC le using fun φ : F →+* ℂ => (S.map φ).exists_norm_fund_le
  obtain ⟨ψ, hψ⟩ := Finite.exists_max C
  have pos (φ) := zero_le_one.trans (hC φ)
  refine Tempered.mk h (pos ψ) fun n => (pi_norm_le_iff_of_nonneg (pow_nonneg (pos ψ) _)).2 fun φ => ?_
  have := le φ n a b
  rw [Sys.fund_map, Matrix.map_apply, PowerSeries.coeff_map] at this
  exact (this.trans (pow_le_pow_left₀ (pos φ) (hψ φ) n)).trans (pow_le_pow_right₀ (hC ψ) n.le_succ)

theorem of_q_mul (h : GSeries ((S.q : F⟦X⟧) * y)) : GSeries y := by
  let T : Sys F Unit := ⟨S.q, .of fun _ _ => -derivative S.q, S.unit⟩
  have e : (S.q : F⟦X⟧) * T.fund () () = (C (S.q.coeff 0) : F[X]) := by
    have : (S.q : F⟦X⟧) * PowerSeries.derivative (T.fund () ()) = ∑ _k : Unit, ((-derivative S.q : F[X]) : F⟦X⟧) * T.fund () () :=
      Sys.solves_iff.1 T.solves_fund () ()
    refine PowerSeries.derivative.ext ?_ (by simp [Sys.constantCoeff_fund_apply])
    simp [this, PowerSeries.derivative_coe, mul_comm]
  have hT : GSeries (T.fund () ()) := fund (.of_coe_mul S.q_ne_zero (fun k => (S.arithmetic k).1) (e ▸ (coe _).small))
  convert ((coe (C (S.q.coeff 0)⁻¹)).mul hT).mul h using 1
  rw [← mul_assoc, mul_right_comm _ (T.fund () ()), mul_assoc _ _ (T.fund () ()), e, ← Polynomial.coe_mul, ← C_mul,
    inv_mul_cancel₀ S.unit.ne_zero]
  simp

theorem of_solves (hS : S.IsG) {y : ι → F⟦X⟧} (h : ∀ a, GSeries ((S.q : F⟦X⟧) * PowerSeries.derivative (y a) - ∑ b, (S.A a b : F⟦X⟧) * y b)) (a : ι) :
    GSeries (y a) := by
  have e : y = S.fund.mulVec (Matrix.vecMul y S.dual.fund) := by
    rw [Sys.fund_dual, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 S.isUnit_fund),
      Matrix.one_mulVec]
  rw [e]
  refine sum fun j => (fund (hS.2 a j)).mul (of_derivative (of_q_mul (S := S) ?_))
  convert sum (s := univ) fun a => (fund (hS.dual.2 a j)).mul (h a) using 1
  have (a : ι) : (S.q : F⟦X⟧) * PowerSeries.derivative (y a * S.dual.fund a j) =
      S.dual.fund a j * ((S.q : F⟦X⟧) * PowerSeries.derivative (y a)) - ∑ b, S.dual.fund b j * ((S.A b a : F⟦X⟧) * y a) := by
    have : (S.q : F⟦X⟧) * PowerSeries.derivative (S.dual.fund a j) = ∑ b, ((-S.A b a : F[X]) : F⟦X⟧) * S.dual.fund b j :=
      Sys.solves_iff.1 S.dual.solves_fund a j
    simp only [Polynomial.coe_neg, neg_mul, sum_neg_distrib, mul_comm (S.A _ a : F⟦X⟧)] at this
    simp only [Derivation.leibniz, smul_eq_mul, ← mul_assoc, ← sum_mul]
    linear_combination y a * this
  simp only [Matrix.vecMul, dotProduct, map_sum, mul_sum, this, mul_sub, sum_sub_distrib]
  rw [sum_comm]

theorem family (hS : S.IsG) (B : τ → Matrix ι ι F[X]) (α : τ →₀ ℕ) (a b : ι) :
    GSeries (termwise (fun v : MvPolynomial τ F => v.coeff α) ((family S B).fund a b)) := by
  classical
  let π (α : τ →₀ ℕ) : (MvPolynomial τ F)⟦X⟧ →+ F⟦X⟧ := .mk' (termwise fun v => v.coeff α) fun y z => by ext; simp [termwise]
  have hπ (α y n) : PowerSeries.coeff n (π α y) = (PowerSeries.coeff n y).coeff α := by simp [π, termwise]
  have hm (α) (f : F[X]) (y) : π α ((f.map MvPolynomial.C : (MvPolynomial τ F)[X]) * y) = f * π α y := by
    ext; simp [hπ, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
  have hd (α y) : π α (PowerSeries.derivative y) = PowerSeries.derivative (π α y) := by
    ext n
    rw [hπ, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hπ, mul_comm, mul_comm _ (n + 1 : F), ← MvPolynomial.coeff_C_mul]
    simp
  have hX (α t y) : π α (PowerSeries.C (MvPolynomial.X t) * y) = if t ∈ α.support then π (α - .single t 1) y else 0 := by
    ext; rw [hπ, PowerSeries.coeff_C_mul, MvPolynomial.coeff_X_mul']; split_ifs <;> simp [hπ]
  have hA (a c) : ((Zero.family S B).A a c : (MvPolynomial τ F)⟦X⟧) = ((S.A a c).map MvPolynomial.C : (MvPolynomial τ F)[X]) +
      ∑ t, PowerSeries.C (MvPolynomial.X t : MvPolynomial τ F) * ((B t a c).map MvPolynomial.C : (MvPolynomial τ F)[X]) := by
    refine PowerSeries.ext fun n => ?_
    simp [Zero.family, Matrix.sum_apply]
  change GSeries (π α ((Zero.family S B).fund a b))
  induction α using WellFoundedLT.induction generalizing a with | _ α ih
  refine of_solves hS (y := fun a => π α ((Zero.family S B).fund a b)) (fun a => ?_) a
  have := Sys.solves_iff.1 (Zero.family S B).solves_fund a b
  rw [← hd, ← hm, show S.q.map MvPolynomial.C = (Zero.family S B).q from rfl, this]
  simp only [hA, add_mul, sum_mul, map_sum, map_add, hm, sum_add_distrib, add_sub_cancel_left, mul_assoc, hX]
  refine sum fun c => sum fun t => ?_
  split_ifs with ht
  · refine (coe _).mul (ih _ (tsub_le_self.lt_of_ne fun e => ?_) c)
    have := congr($e t)
    simp at this ht
    omega
  · simpa using coe (0 : F[X])

end GSeries
end PCurvatureTheory.Zero
