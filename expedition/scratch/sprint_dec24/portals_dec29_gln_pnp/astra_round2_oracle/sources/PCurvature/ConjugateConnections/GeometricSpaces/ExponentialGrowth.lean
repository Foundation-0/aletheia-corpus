import PCurvature.Basic.GalochkinCondition

noncomputable section
namespace PCurvatureTheory.Conjugate.Geometric
open Polynomial Matrix Filter Real Finset
open scoped PowerSeries

def HasExponentialGrowth (f : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, |f N| ≤ exp (C * N)

namespace HasExponentialGrowth
variable {f g : ℕ → ℝ}

theorem abs_le (h : HasExponentialGrowth f) : ∀ᶠ C : ℝ in atTop, ∀ᶠ N : ℕ in atTop, |f N| ≤ exp (C * N) := by
  obtain ⟨C, h⟩ := h
  exact (eventually_ge_atTop C).mono fun D hD => h.mono fun N h => h.trans (by gcongr)

theorem le (h : HasExponentialGrowth f) : ∀ᶠ C : ℝ in atTop, ∀ᶠ N : ℕ in atTop, f N ≤ exp (C * N) :=
  h.abs_le.mono fun _ h => h.mono fun _ => (le_abs_self _).trans

theorem mono (h : HasExponentialGrowth f) (le : ∀ N, |g N| ≤ f N) : HasExponentialGrowth g := h.le.exists.imp fun _ h => h.mono fun N => (le N).trans

theorem pow (c : ℝ) : HasExponentialGrowth (c ^ ·) := ⟨|c|, .of_forall fun N => by
  rw [abs_pow, mul_comm, exp_nat_mul]; gcongr; linarith [add_one_le_exp |c|]⟩

theorem cast : HasExponentialGrowth fun N => N := ⟨1, .of_forall fun N => by simp; linarith [add_one_le_exp (N : ℝ)]⟩

theorem const (c : ℝ) : HasExponentialGrowth fun _ => c :=
  ⟨1, (tendsto_natCast_atTop_atTop.eventually_ge_atTop |c|).mono fun N h => by simp; linarith [add_one_le_exp (N : ℝ)]⟩

theorem mul (hf : HasExponentialGrowth f) (hg : HasExponentialGrowth g) : HasExponentialGrowth fun N => f N * g N := by
  obtain ⟨C, hf, hg⟩ := (hf.abs_le.and hg.abs_le).exists
  exact ⟨C + C, (hf.and hg).mono fun N ⟨hf, hg⟩ => by rw [abs_mul, add_mul, exp_add]; gcongr⟩

theorem add (hf : HasExponentialGrowth f) (hg : HasExponentialGrowth g) : HasExponentialGrowth fun N => f N + g N := by
  obtain ⟨C, hf, hg, h⟩ := (hf.abs_le.and (hg.abs_le.and (const 2).le)).exists
  refine ⟨C + C, ?_⟩
  filter_upwards [hf, hg, h] with N hf hg h
  rw [add_mul, exp_add]
  nlinarith [abs_add_le (f N) (g N)]

theorem sum {I : Type} [Fintype I] {f : I → ℕ → ℝ} (h : ∀ i, HasExponentialGrowth (f i)) : HasExponentialGrowth fun N => ∑ i, f i N := by
  rw [← Finset.sum_fn]
  exact sum_induction _ HasExponentialGrowth (fun _ _ => add) (const 0) fun i _ => h i

theorem comp (h : HasExponentialGrowth f) (w : ℕ) : HasExponentialGrowth fun N => f (w * N) := by
  obtain rfl | hw := w.eq_zero_or_pos
  · simpa using const _
  obtain ⟨C, h⟩ := h
  exact ⟨C * w, ((tendsto_id.const_mul_atTop' hw).eventually h).mono fun N h => by simpa [mul_assoc] using h⟩

end HasExponentialGrowth

variable {μ m : Type} [Fintype μ] [Fintype m] {W k : ℕ} {y z : ℂ⟦X⟧} {r : ℝ}

def mass (W : ℕ) (y : ℂ⟦X⟧) : ℝ := ∑ k ∈ range W, ‖PowerSeries.coeff k y‖

theorem mass_nonneg (W y) : 0 ≤ mass W y := by unfold mass; positivity

theorem le_mass (hk : k < W) : ‖PowerSeries.coeff k y‖ ≤ mass W y :=
  single_le_sum (f := fun k => ‖PowerSeries.coeff k y‖) (by simp) (mem_range.2 hk)

theorem mass_le (h : ∀ k < W, ‖PowerSeries.coeff k y‖ ≤ r) : mass W y ≤ W * r :=
  (sum_le_sum fun k hk => h k (mem_range.1 hk)).trans (by simp)

theorem norm_coeff_mul (hk : k < W) (h : ∀ l < W, ‖PowerSeries.coeff l y‖ ≤ r) : ‖PowerSeries.coeff k (y * z)‖ ≤ r * mass W z := by
  have := (norm_nonneg _).trans (h k hk)
  rw [mul_comm y, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mass, mul_sum]
  refine (norm_sum_le_of_le _ fun l _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => by positivity)
  rw [norm_mul, mul_comm]
  gcongr
  exact h _ (by omega)

def Converges (y : ℂ⟦X⟧) : Prop := HasExponentialGrowth (mass · y)

theorem HasExponentialGrowth.converges {B : ℕ → ℝ} (hB : HasExponentialGrowth B) (h : ∀ W, ∀ k < W, ‖PowerSeries.coeff k y‖ ≤ B W) : Converges y :=
  (HasExponentialGrowth.cast.mul hB).mono fun W => (abs_of_nonneg (mass_nonneg ..)).trans_le (mass_le (h W))

theorem converges_fund [DecidableEq μ] (S : Sys ℂ μ) (i j) : Converges (S.fund i j) := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_fund_le
  exact (HasExponentialGrowth.pow C).converges fun W k hk => (h ..).trans (pow_le_pow_right₀ hC hk.le)

theorem exists_mass_inv {q : ℂ[X]} (hq : q.eval 0 ≠ 0) (w : ℕ) : ∃ B, HasExponentialGrowth B ∧ ∀ N, ∀ n ≤ N, mass (w * N) ((q : ℂ⟦X⟧) ^ n)⁻¹ ≤ B N := by
  rw [← coeff_zero_eq_eval_zero] at hq
  let S : Sys ℂ Unit := ⟨q, .of fun _ _ => -derivative q, hq.isUnit⟩
  have hS : S.Solves (.of fun _ (_ : Unit) => (q : ℂ⟦X⟧)⁻¹) := Sys.solves_iff.2 fun _ _ => by
    have := PowerSeries.mul_inv_cancel (q : ℂ⟦X⟧) (by simpa)
    simp [S, PowerSeries.derivative_coe, sq]
    linear_combination ((q : ℂ⟦X⟧)⁻¹ * (derivative q : ℂ[X])) * this
  obtain ⟨C, hC, h⟩ := S.exists_norm_fund_le
  obtain ⟨A, h1, hA⟩ := exists_ge_ge 1 ‖(q.coeff 0)⁻¹‖
  have one (k) : ‖PowerSeries.coeff k (q : ℂ⟦X⟧)⁻¹‖ ≤ C ^ k * A := by
    have := congr($(hS.eq_fund_mul) () ())
    simp [Matrix.mul_apply] at this
    rw [this, PowerSeries.coeff_mul_C, norm_mul]
    gcongr
    apply h
  have all (n) : ∀ k, ‖PowerSeries.coeff k ((q : ℂ⟦X⟧) ^ n)⁻¹‖ ≤ (2 * C) ^ k * (2 * A) ^ n := by
    induction n with
    | zero => rintro (_ | k) <;> simp [PowerSeries.coeff_one]; positivity
    | succ n ih =>
      intro k
      rw [pow_succ, PowerSeries.mul_inv_rev, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      calc _ ≤ ∑ l ∈ range (k + 1), (1 / 2) ^ l * ((2 * C) ^ k * (2 * A) ^ n * A) := norm_sum_le_of_le _ fun l hl => by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hl)
            refine (norm_mul_le_of_le (one _) (ih _)).trans_eq ?_
            simp [pow_add, mul_pow]
            field_simp
        _ ≤ 2 * ((2 * C) ^ k * (2 * A) ^ n * A) := by rw [← sum_mul]; gcongr; exact sum_geometric_two_le _
        _ = _ := by ring
  refine ⟨_, (HasExponentialGrowth.cast.comp w).mul (((HasExponentialGrowth.pow (2 * C)).comp w).mul (.pow (2 * A))), fun N n hn => mass_le fun k hk => (all n k).trans ?_⟩
  gcongr <;> linarith

def gSeries (F : Type) [Field F] [CharZero F] : Subring F⟦X⟧ where
  carrier := {y | SmallDenominators y ∧ ∀ φ : F →+* ℂ, Converges (PowerSeries.map φ y)}
  zero_mem' := ⟨⟨1, fun _ => ⟨1, by simp [isIntegral_zero]⟩⟩, fun _ => (HasExponentialGrowth.const 0).converges (by simp)⟩
  one_mem' := ⟨⟨1, fun _ => ⟨1, by simp [PowerSeries.coeff_one, apply_ite, isIntegral_zero, isIntegral_one]⟩⟩,
    fun _ => (HasExponentialGrowth.const 1).converges (by rintro _ (_ | k) <;> simp [PowerSeries.coeff_one])⟩
  neg_mem' h := ⟨h.1.neg, by simpa [Converges, mass] using h.2⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun φ => (HasExponentialGrowth.add (h.2 φ) (h'.2 φ)).converges fun W k hk => by
    rw [map_add, map_add]; exact norm_add_le_of_le (le_mass hk) (le_mass hk)⟩
  mul_mem' h h' := ⟨h.1.mul h'.1, fun φ => (HasExponentialGrowth.mul (h.2 φ) (h'.2 φ)).converges fun W k hk => by
    rw [map_mul]; exact norm_coeff_mul hk fun _ => le_mass⟩

theorem fund_mem {F : Type} [Field F] [CharZero F] [DecidableEq μ] {S : Sys F μ} (h : S.IsG) (i j) : S.fund i j ∈ gSeries F :=
  ⟨h.2 i j, fun φ => by simpa [Sys.fund_map] using converges_fund (S.map φ) i j⟩

end PCurvatureTheory.Conjugate.Geometric
