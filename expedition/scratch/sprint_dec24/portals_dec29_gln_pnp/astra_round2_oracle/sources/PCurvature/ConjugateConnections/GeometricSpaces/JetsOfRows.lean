import PCurvature.ConjugateConnections.GeometricSpaces.ExponentialGrowth

noncomputable section
namespace PCurvatureTheory.Conjugate.Geometric
open Polynomial Matrix Finset
open scoped PowerSeries

variable {R R' μ m κ : Type} [Field R] [Field R'] [Fintype μ] [Fintype κ] {N W : ℕ}

def rowAt (α : R) (A : Matrix μ m R⟦X⟧) : (μ → R[X]) →ₗ[R] m → R⟦X⟧ where
  toFun h := (fun i => ((taylor α (h i) : R[X]) : R⟦X⟧)) ᵥ* A
  map_add' _ _ := by ext1; simp [vecMul, dotProduct, add_mul, sum_add_distrib]
  map_smul' _ _ := by ext1; simp [vecMul, dotProduct, Finset.smul_sum]

def cut (W : ℕ) : (m → R⟦X⟧) →ₗ[R] m × Fin W → R := .pi fun k => PowerSeries.coeff k.2 ∘ₗ .proj k.1

def back (α : R) (N : ℕ) : (m × Fin N → R) →ₗ[R] m → R[X] where
  toFun v i := ∑ k : Fin N, v (i, k) • (X + C (-α)) ^ (k : ℕ)
  map_add' _ _ := by ext1; simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by ext1; simp [mul_smul, Finset.smul_sum]

def gen (α : R) (K : Matrix μ μ R⟦X⟧) (N : ℕ) (x : μ × Fin N) : μ → R[X] := back α N (cut N ((PowerSeries.X ^ (x.2 : ℕ) : R⟦X⟧) • K x.1))

section
variable {α : R} {A : Matrix μ m R⟦X⟧} {h : μ → R[X]}

theorem rowAt_eq : rowAt α A h = (fun i => ((taylor α (h i) : R[X]) : R⟦X⟧)) ᵥ* A := rfl

theorem rowAt_apply (j) : rowAt α A h j = ∑ i, ((taylor α (h i) : R[X]) : R⟦X⟧) * A i j := rfl

@[simp] theorem cut_apply (y : m → R⟦X⟧) (k) : cut W y k = PowerSeries.coeff k.2 (y k.1) := rfl

theorem coeff_back (v) (i : m) (l) : (back α N v i).coeff l = ∑ k : Fin N, v (i, k) * ((-α) ^ (k - l) * (k : ℕ).choose l) := by
  simp only [back, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_smul, coeff_X_add_C_pow, smul_eq_mul]

theorem degree_back (v) (i : m) : (back α N v i).degree < N :=
  (degree_lt_iff_coeff_zero ..).2 fun l hl => (coeff_back ..).trans (sum_eq_zero fun k _ => by simp [Nat.choose_eq_zero_of_lt (k.2.trans_le hl)])

theorem taylor_back (v) (i : m) : taylor α (back α N v i) = ∑ k : Fin N, v (i, k) • X ^ (k : ℕ) := by simp [back, taylor_pow]

theorem sum_coeff_smul {p : R[X]} (hp : p.degree < N) : ∑ k : Fin N, p.coeff k • X ^ (k : ℕ) = p := by
  simpa [smul_X_eq_monomial] using (sum_fin (fun k a => monomial k a) (by simp) hp).trans (sum_monomial_eq p)

theorem cut_eq_zero {y : m → R⟦X⟧} : cut W y = 0 ↔ ∀ j, PowerSeries.X ^ W ∣ y j := by
  simp [funext_iff, PowerSeries.X_pow_dvd_iff, Fin.forall_iff]

theorem cut_vecMul {y : μ → R⟦X⟧} (h : cut W y = 0) (A : Matrix μ m R⟦X⟧) : cut W (y ᵥ* A) = 0 :=
  cut_eq_zero.2 fun _ => dvd_sum fun i _ => (cut_eq_zero.1 h i).mul_right _

theorem rowAt_mul {A : Matrix μ κ R⟦X⟧} (B : Matrix κ m R⟦X⟧) : rowAt α (A * B) h = rowAt α A h ᵥ* B := (vecMul_vecMul ..).symm

theorem rowAt_smul (p : R[X]) : rowAt α A (p • h) = ((taylor α p : R[X]) : R⟦X⟧) • rowAt α A h := by
  ext1; simp [rowAt_apply, mul_sum, mul_assoc]

theorem cut_rowAt_back (y) : cut N (rowAt α A (back α N (cut N y))) = cut N (y ᵥ* A) := by
  rw [← sub_eq_zero, ← map_sub, rowAt_eq, ← sub_vecMul]
  exact cut_vecMul (by ext; simp [taylor_back, coeff_X_pow, Fin.val_inj]) A

theorem cut_rowAt_map (f : R →+* R') : cut W (rowAt (f α) (A.map (PowerSeries.map f)) fun i => (h i).map f) = f ∘ cut W (rowAt α A h) := by
  ext; simp [rowAt_apply, PowerSeries.coeff_mul, ← map_taylor]

variable {K : Matrix μ μ R⟦X⟧} {J : Matrix μ κ R⟦X⟧} {J' : Matrix κ μ R⟦X⟧}

theorem gen_map (f : R →+* R') (x) : gen (f α) (K.map (PowerSeries.map f)) N x = fun i => (gen α K N x i).map f := by
  ext; simp [gen, coeff_back, PowerSeries.coeff_X_pow_mul', apply_ite f]

theorem cut_rowAt_gen (hK : K * J = 0) (x) : cut N (rowAt α J (gen α K N x)) = 0 := by
  rw [gen, cut_rowAt_back, smul_vecMul, show K x.1 ᵥ* J = 0 from congr_fun hK x.1, smul_zero, map_zero]

theorem mem_span_gen [DecidableEq μ] (hK : K = 1 - J * J') (deg : ∀ i, (h i).degree < N) (h0 : cut N (rowAt α J h) = 0) :
    h ∈ Submodule.span R (Set.range (gen α K N)) := by
  have eq (i) := sum_coeff_smul ((degree_taylor (h i) α).trans_lt (deg i))
  refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨fun x => (taylor α (h x.1)).coeff x.2, ?_⟩
  calc _ = back α N (cut N (rowAt α K h)) := by
        simp only [gen, ← map_smul, ← map_sum]
        congr 2
        ext1 j
        simp only [rowAt_apply, Finset.sum_apply, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        conv_rhs => rw [← eq, ← coeToPowerSeries.ringHom_apply, map_sum]
        simp [sum_mul]
    _ = back α N (cut N fun i => ((taylor α (h i) : R[X]) : R⟦X⟧)) := by
        rw [hK, rowAt_eq, vecMul_sub, vecMul_one, ← rowAt_eq, rowAt_mul, map_sub, cut_vecMul h0, sub_zero]
    _ = h := funext fun i => taylor_injective α (by simpa [taylor_back] using eq i)

end

variable [Fintype m] {α : ℂ} {A : Matrix μ m ℂ⟦X⟧}

def total (W : ℕ) (A : Matrix μ m ℂ⟦X⟧) : ℝ := ∑ i, ∑ j, mass W (A i j)

theorem total_nonneg (W) (A : Matrix μ m ℂ⟦X⟧) : 0 ≤ total W A := by unfold total mass; positivity

theorem exponential_total_of_converges (h : ∀ i j, Converges (A i j)) : HasExponentialGrowth (total · A) := .sum fun i => .sum (h i)

theorem sum_le_total (j) : ∑ i, mass W (A i j) ≤ total W A :=
  sum_le_sum fun i _ => single_le_sum (fun j _ => mass_nonneg W (A i j)) (mem_univ j)

theorem norm_cut_vecMul (y) : ‖cut W (y ᵥ* A)‖ ≤ ‖cut W y‖ * total W A := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (total_nonneg ..))).2 fun k => ?_
  grw [← sum_le_total k.1, mul_sum, cut_apply, vecMul, dotProduct, map_sum]
  exact norm_sum_le_of_le _ fun i _ => norm_coeff_mul k.2.2 fun l hl => norm_le_pi_norm (cut W y) (i, ⟨l, hl⟩)

theorem norm_cut_smul (u : ℂ⟦X⟧) (y : m → ℂ⟦X⟧) : ‖cut W (u • y)‖ ≤ ‖cut W y‖ * mass W u := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (mass_nonneg ..))).2 fun k => ?_
  rw [cut_apply, Pi.smul_apply, smul_eq_mul, mul_comm u]
  exact norm_coeff_mul k.2.2 fun l hl => norm_le_pi_norm (cut W y) (k.1, ⟨l, hl⟩)

def spread (α : ℂ) (N : ℕ) : ℝ := N * ((1 + ‖α‖) ^ N * 2 ^ N)

theorem spread_nonneg (α N) : 0 ≤ spread α N := by unfold spread; positivity

theorem exponential_spread (α) : HasExponentialGrowth (spread α) := HasExponentialGrowth.cast.mul ((HasExponentialGrowth.pow _).mul (.pow 2))

theorem norm_coeff_back (v) (i : m) (l) : ‖(back α N v i).coeff l‖ ≤ ‖v‖ * spread α N := by
  rw [coeff_back]
  refine (norm_sum_le_of_le _ (n := fun _ => ‖v‖ * ((1 + ‖α‖) ^ N * 2 ^ N)) fun k _ => ?_).trans_eq (by simp [spread]; ring)
  refine norm_mul_le_of_le (norm_le_pi_norm ..) (norm_mul_le_of_le ?_ ?_)
  · rw [norm_pow, norm_neg]
    exact (pow_le_pow_left₀ (norm_nonneg α) (by simp) _).trans (pow_le_pow_right₀ (by simp) (by omega))
  · exact_mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos k.2.le)

theorem norm_cut_rowAt {h : μ → ℂ[X]} {r} (hr : 0 ≤ r) (le : ∀ i l, ‖(h i).coeff l‖ ≤ r) : ‖cut W (rowAt 0 A h)‖ ≤ r * total W A :=
  (norm_cut_vecMul _).trans (mul_le_mul_of_nonneg_right ((pi_norm_le_iff_of_nonneg hr).2 fun k => by simp [le]) (total_nonneg ..))

theorem norm_coeff_gen (K : Matrix μ μ ℂ⟦X⟧) (x i l) : ‖(gen α K N x i).coeff l‖ ≤ total N K * spread α N := by
  refine (norm_coeff_back ..).trans (mul_le_mul_of_nonneg_right ((pi_norm_le_iff_of_nonneg (total_nonneg ..)).2 fun k => ?_) (spread_nonneg ..))
  grw [← sum_le_total k.1, ← single_le_sum (fun i _ => mass_nonneg N (K i k.1)) (mem_univ x.1)]
  simp only [cut_apply, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs
  exacts [le_mass (by omega), by simp [mass_nonneg]]

end PCurvatureTheory.Conjugate.Geometric
