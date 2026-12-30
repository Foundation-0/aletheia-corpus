import PCurvature.Frobenius.Overconvergent.Ring

noncomputable section
namespace PCurvatureTheory.Frob
open Polynomial IsUltrametricDist
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime] {q P : ℤ_[p][X]} {α : ℂ_[p]} {j : ℕ}

theorem norm_algebraMap_int (c : ℤ_[p]) : ‖algebraMap ℤ_[p] ℂ_[p] c‖ = ‖c‖ := PadicComplex.norm_extends' p c

theorem norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℤ_[p] ℂ_[p]), norm_algebraMap_int, PadicInt.norm_lt_one_iff_dvd]

theorem eq_zero_of_norm_le_pow {z : ℂ_[p]} (h : ∀ j, ‖z‖ ≤ ‖(p : ℂ_[p])‖ ^ j) : z = 0 :=
  norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt) h)

def NormLe (r : ℝ) (z : ℂ_[p]⟦X⟧) : Prop := ∀ k, ‖z.coeff k‖ ≤ r

namespace NormLe
variable {r s : ℝ} {u y z : ℂ_[p]⟦X⟧}

theorem nonneg (h : NormLe r y) : 0 ≤ r := (norm_nonneg _).trans (h 0)
theorem const (h : NormLe r y) : ‖y.constantCoeff‖ ≤ r := by simpa using h 0
theorem mono (h : NormLe r y) (l : r ≤ s) : NormLe s y := fun k => (h k).trans l
theorem add (hy : NormLe r y) (hz : NormLe r z) : NormLe r (y + z) := fun k => by
  rw [map_add]; exact (norm_add_le_max _ _).trans (max_le (hy k) (hz k))
theorem neg (hy : NormLe r y) : NormLe r (-y) := fun k => by simpa using hy k
theorem sub (hy : NormLe r y) (hz : NormLe r z) : NormLe r (y - z) := sub_eq_add_neg y z ▸ hy.add hz.neg

theorem sum {κ : Type*} {t : Finset κ} {y : κ → ℂ_[p]⟦X⟧} (r0 : 0 ≤ r) (h : ∀ i ∈ t, NormLe r (y i)) : NormLe r (∑ i ∈ t, y i) := fun k => by
  rw [map_sum]; exact norm_sum_le_of_forall_le_of_nonneg r0 fun i m => h i m k

theorem coeff_mul_le {k : ℕ} (hy : NormLe r y) (hz : ∀ i ≤ k, ‖z.coeff i‖ ≤ s) : ‖(y * z).coeff k‖ ≤ r * s := by
  rw [PowerSeries.coeff_mul]
  exact norm_sum_le_of_forall_le_of_nonempty ⟨(0, k), by simp⟩ fun i m => norm_mul_le_of_le (hy _) (hz _ (by simp at m; omega))

theorem mul (hy : NormLe r y) (hz : NormLe s z) : NormLe (r * s) (y * z) := fun _ => hy.coeff_mul_le fun i _ => hz i
theorem mul' (hy : NormLe 1 y) (hz : NormLe s z) : NormLe s (y * z) := by simpa using hy.mul hz

protected theorem C (h : ‖α‖ ≤ r) : NormLe r (.C α) := fun k => by
  rw [PowerSeries.coeff_C]; split <;> simp [h, (norm_nonneg _).trans h]
protected theorem X : NormLe 1 (.X : ℂ_[p]⟦X⟧) := fun k => by rw [PowerSeries.coeff_X]; split <;> simp
theorem zero (h : 0 ≤ r) : NormLe r (0 : ℂ_[p]⟦X⟧) := fun k => by simpa
theorem one : NormLe 1 (1 : ℂ_[p]⟦X⟧) := by simpa using NormLe.C (p := p) norm_one.le
theorem pow (h : NormLe 1 y) (n : ℕ) : NormLe 1 (y ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul' h

protected theorem derivative (h : NormLe r y) : NormLe r (PowerSeries.derivative y) := fun k => by
  simpa [PowerSeries.coeff_derivative] using norm_mul_le_of_le (h (k + 1)) (norm_natCast_le_one ℂ_[p] (k + 1))

theorem cancel (hu : NormLe 1 u) (e : ‖u.constantCoeff‖ = 1) (h : NormLe r (u * y)) : NormLe r y := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih
  cases k with
  | zero => simpa [e] using h.const
  | succ k =>
    have a := PowerSeries.coeff_mul (k + 1) u y
    rw [Finset.Nat.sum_antidiagonal_succ, ← add_neg_eq_iff_eq_add] at a
    have := a ▸ (norm_add_le_max _ _).trans (max_le (h (k + 1)) ((norm_neg _).trans_le (norm_sum_le_of_forall_le_of_nonneg
      (s := Finset.HasAntidiagonal.antidiagonal k) (f := fun i => u.coeff (i.1 + 1) * y.coeff i.2) h.nonneg
      fun i m => by simpa using norm_mul_le_of_le (hu (i.1 + 1)) (ih i.2 (by simp at m; omega)))))
    simpa [e] using this

end NormLe

variable (α) in
def around : ℤ_[p][X] →ₐ[ℤ_[p]] ℂ_[p]⟦X⟧ := aeval (PowerSeries.C α + PowerSeries.X)

theorem around_C (α : ℂ_[p]) (c : ℤ_[p]) : around α (C c) = .C (algebraMap ℤ_[p] ℂ_[p] c) := by rw [around, aeval_C, PowerSeries.algebraMap_apply]
theorem around_X (α : ℂ_[p]) : around α X = .C α + .X := aeval_X _

theorem around_eq (α : ℂ_[p]) (P : ℤ_[p][X]) : around α P = (taylor α (P.map (algebraMap ℤ_[p] ℂ_[p])) : ℂ_[p][X]) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial n c => simp [← C_mul_X_pow_eq_monomial, around_C, around_X, add_comm]

theorem constantCoeff_around (α : ℂ_[p]) (P : ℤ_[p][X]) : (around α P).constantCoeff = aeval α P := by simp [around_eq]

theorem derivative_around (α : ℂ_[p]) (P : ℤ_[p][X]) : PowerSeries.derivative (around α P) = around α (derivative P) := by
  simp [around_eq, PowerSeries.derivative_coe, taylor_apply, derivative_comp]

theorem normLe_around_of_le {r : ℝ} (h : ‖α‖ ≤ 1) (l : ∀ k, ‖P.coeff k‖ ≤ r) : NormLe r (around α P) := by
  rw [P.as_sum_support_C_mul_X_pow, map_sum]
  refine .sum ((norm_nonneg _).trans (l 0)) fun k _ => ?_
  rw [mul_comm, map_mul, map_pow, around_C, around_X]
  exact (((NormLe.C h).add .X).pow k).mul' (.C ((norm_algebraMap_int _).trans_le (l k)))

theorem normLe_around (h : ‖α‖ ≤ 1) (P : ℤ_[p][X]) : NormLe 1 (around α P) := normLe_around_of_le h fun _ => PadicInt.norm_le_one _

theorem normLe_around_of_dvd (h : ‖α‖ ≤ 1) (d : (p : ℤ_[p]⟦X⟧) ^ j ∣ P) : NormLe (‖(p : ℂ_[p])‖ ^ j) (around α P) :=
  normLe_around_of_le h fun k => by
    obtain ⟨c, e⟩ := pow_dvd_series.1 d k
    rw [← coeff_coe, e, ← map_natCast (algebraMap ℤ_[p] ℂ_[p]), norm_algebraMap_int, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) c.norm_le_one

theorem norm_aeval_le (h : ‖α‖ ≤ 1) (P : ℤ_[p][X]) : ‖aeval α P‖ ≤ 1 := constantCoeff_around α P ▸ (normLe_around h P).const

def powerMap (α : ℂ_[p]) (Q : ℕ) : ℂ_[p]⟦X⟧ := (.C α + .X) ^ Q - .C (α ^ Q)

theorem constantCoeff_powerMap (α : ℂ_[p]) (Q : ℕ) : (powerMap α Q).constantCoeff = 0 := by simp [powerMap]
theorem hasSubst_powerMap (α : ℂ_[p]) (Q : ℕ) : PowerSeries.HasSubst (powerMap α Q) := .of_constantCoeff_zero' (constantCoeff_powerMap α Q)
theorem derivative_powerMap (α : ℂ_[p]) (Q : ℕ) : PowerSeries.derivative (powerMap α Q) = Q * (.C α + .X) ^ (Q - 1) := by
  simp [powerMap]
theorem normLe_powerMap (h : ‖α‖ ≤ 1) (Q : ℕ) : NormLe 1 (powerMap α Q) :=
  (((NormLe.C h).add .X).pow Q).sub (by simpa using (NormLe.C h).pow Q)

def powerPull (α : ℂ_[p]) (Q : ℕ) : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ := PowerSeries.substAlgHom (hasSubst_powerMap α Q)

theorem powerPull_apply (α : ℂ_[p]) (Q : ℕ) (y : ℂ_[p]⟦X⟧) : powerPull α Q y = y.subst (powerMap α Q) :=
  congrFun (PowerSeries.coe_substAlgHom _) y

theorem powerPull_around (α : ℂ_[p]) (Q : ℕ) (P : ℤ_[p][X]) : powerPull α Q (around (α ^ Q) P) = around α (expand ℤ_[p] Q P) := by
  have c (c) : powerPull α Q (.C c) = .C c := (powerPull α Q).commutes c
  have x : powerPull α Q .X = powerMap α Q := PowerSeries.substAlgHom_X _
  have : (powerPull α Q).toRingHom.comp (around (α ^ Q)).toRingHom = (around α).toRingHom.comp (expand ℤ_[p] Q).toRingHom :=
    Polynomial.ringHom_ext (by simp [around_C, c]) (by simp [around_X, c, x, powerMap])
  exact congr($this P)

theorem constantCoeff_powerPull (α : ℂ_[p]) (Q : ℕ) (y : ℂ_[p]⟦X⟧) : (powerPull α Q y).constantCoeff = y.constantCoeff := by
  rw [powerPull_apply]
  exact PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_powerMap α Q) y

theorem derivative_powerPull (α : ℂ_[p]) (Q : ℕ) (y : ℂ_[p]⟦X⟧) :
    PowerSeries.derivative (powerPull α Q y) = Q * (.C α + .X) ^ (Q - 1) * powerPull α Q (PowerSeries.derivative y) := by
  rw [powerPull_apply, powerPull_apply, PowerSeries.derivative_subst (hasSubst_powerMap α Q), derivative_powerMap, mul_comm]

theorem norm_coeff_powerPull_le {Q k : ℕ} {y : ℂ_[p]⟦X⟧} {r : ℝ} (h : ∀ d, ‖y.coeff d * (powerMap α Q ^ d).coeff k‖ ≤ r) :
    ‖(powerPull α Q y).coeff k‖ ≤ r := by
  rw [powerPull_apply, PowerSeries.coeff_subst' (hasSubst_powerMap α Q)]
  exact finsum_induction (fun z : ℂ_[p] => ‖z‖ ≤ r) (by simpa using (norm_nonneg _).trans (h 0)) (fun _ _ a b => (norm_add_le_max _ _).trans (max_le a b)) h

theorem NormLe.pull {r : ℝ} {y : ℂ_[p]⟦X⟧} (hy : NormLe r y) (h : ‖α‖ ≤ 1) (Q : ℕ) : NormLe r (powerPull α Q y) := fun k =>
  norm_coeff_powerPull_le fun d => (norm_mul_le_of_le (hy d) ((normLe_powerMap h Q).pow d k)).trans_eq (mul_one r)

variable (q α) in
structure Inside : Prop where
  le : ‖α‖ ≤ 1
  norm : ‖aeval α q‖ = 1

theorem inside_zero (h : IsUnit (q.coeff 0)) : Inside q 0 :=
  ⟨by simp, by rw [← coeff_zero_eq_aeval_zero', norm_algebraMap_int, PadicInt.isUnit_iff.1 h]⟩

theorem Inside.frob (h : Inside q α) : Inside q (α ^ p) := by
  refine ⟨by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.le, ?_⟩
  obtain ⟨r, e⟩ := dvd_pow_sub_expand q
  have a : ‖aeval α q ^ p‖ = 1 := by simp [h.norm]
  have b : ‖p * aeval α (-r)‖ < 1 := (norm_mul_le_of_le le_rfl (norm_aeval_le h.le _)).trans_lt (by simpa using norm_p_lt)
  rw [← expand_aeval, show expand ℤ_[p] p q = q ^ p + p * -r by linear_combination -e, map_add, map_mul, map_pow, map_natCast,
    norm_add_eq_max_of_norm_ne_norm (a ▸ b.ne'), a, max_eq_left b.le]

theorem Inside.pow (h : Inside q α) (n : ℕ) : Inside q (α ^ p ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ, pow_mul]; exact ih.frob

end PCurvatureTheory.Frob
