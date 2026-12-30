module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCountDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace TernaryForms
open HarderNarasimhan MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem sum_mon (m : Mon n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : Mon n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def expo (m : Mon n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem exponent_apply₂ (m : Mon n) (i : Fin 3) : expo m i = m.1 i := rfl

theorem exponent_injective₂ : Function.Injective (expo : Mon n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem degree_exponent (m : Mon n) : (expo m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact sum_mon m

theorem sum_perm (σ : Equiv.Perm (Fin 3)) (m : Mon n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  have := sum_mon m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this

theorem eq_sum_mon {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : Mon n, monomial (expo m) (f.coeff (expo m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = n
  · let m : Mon n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm : expo m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (exponent_injective₂ (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, degree_exponent])]

def lin (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def col (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K := ∏ r, lin g r ^ a r

theorem ternarySymPowerMatrix_apply (g : Matrix (Fin 3) (Fin 3) K) (m m' : Mon n) :
    ternarySymPowerMatrix g n m m' = (col g m'.1).coeff (expo m) := rfl

theorem isHomogeneous_lin (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : (lin g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

theorem isHomogeneous_col (g : Matrix (Fin 3) (Fin 3) K) (m : Mon n) : (col g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => lin g r ^ m.1 r) m.1 fun r _ => by
    simpa using (isHomogeneous_lin g r).pow (m.1 r)
  rwa [sum_mon] at this

theorem lin_of_eq {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) : lin g r = X i := by
  rw [lin, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]

theorem prod_X_pow (m : Mon n) : (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (expo m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem ternarySymPowerMatrix_one : ternarySymPowerMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : ∀ r, lin (1 : Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    lin_of_eq (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [ternarySymPowerMatrix_apply, col, this, prod_X_pow, coeff_monomial, Matrix.one_apply, exponent_injective₂.eq_iff, eq_comm]

theorem aeval_lin (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : aeval (lin γ) (lin g r) = lin (g * γ) r := by
  simp only [lin, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

theorem ternarySymPowerMatrix_mul (g γ : Matrix (Fin 3) (Fin 3) K) : ternarySymPowerMatrix (g * γ) n = ternarySymPowerMatrix γ n * ternarySymPowerMatrix g n := by
  ext m m'
  have e : col (g * γ) m'.1 = aeval (lin γ) (col g m'.1) := by simp only [col, map_prod, map_pow, aeval_lin]
  rw [ternarySymPowerMatrix_apply, e, eq_sum_mon (isHomogeneous_col g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl

def up (i : Fin 3) (m : Mon n) : Mon (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, sum_mon])

theorem up_val (i : Fin 3) (m : Mon n) (k : Fin 3) : (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem up_injective (i : Fin 3) : Function.Injective (up i : Mon n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem exists_up {i : Fin 3} {m : Mon (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hs := sum_mon m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k - if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [up_val]
    by_cases hk : k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]

theorem ternarySymPowerMatrix_up {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) (m m' : Mon n) :
    ternarySymPowerMatrix g (n + 1) (up i m) (up r m') = ternarySymPowerMatrix g n m m' := by
  have e₁ : col g (up r m').1 = X i * col g m'.1 := by
    simp only [col, up_val, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, lin_of_eq h, mul_comm]
  have e₂ : expo (up i m) = Finsupp.single i 1 + expo m := Finsupp.ext fun k => by
    simp [up_val, Finsupp.single_apply, eq_comm, add_comm]
  rw [ternarySymPowerMatrix_apply, ternarySymPowerMatrix_apply, e₁, e₂, coeff_X_mul]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem act_ternarySymPowerMatrix_up {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) {y : Mon (n + 1) → W}
    (hy : ∀ m, m.1 r = 0 → y m = 0) : act W (ternarySymPowerMatrix g (n + 1)) y ∘ up i = act W (ternarySymPowerMatrix g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, act_apply, act_apply]
  refine (Fintype.sum_of_injective (up r) (up_injective r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (exists_up h)), smul_zero]
  · rw [ternarySymPowerMatrix_up h]; rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : Mon n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_zero : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_one : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_two : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem ext_perm (σ : Equiv.Perm (Fin 3)) {m m' : Mon n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have := sum_perm σ m
  have := sum_perm σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]

theorem slice_injective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) : Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← slice_zero σ hd r, h, slice_zero])

theorem exists_slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : Mon n} (h : m.1 (σ 2) = n - d) :
    ∃ r, slice σ hd r = m := by
  have := sum_perm σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, ext_perm σ (slice_zero ..) (by rw [slice_two, h])⟩

open Polynomial in
def dehomogenize₂ (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

theorem coeff_dehomogenize₂ (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) (m : Mon n) :
    ((dehomogenize₂ K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (expo m) := by
  have e : ∀ (a : Mon n) (c : K), dehomogenize₂ K τ (monomial (expo a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [dehomogenize₂, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [eq_sum_mon hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial, ite_eq_right fun h₀ => h (ext_perm τ h₀ h₂)]
    · rfl

def IsBlock (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3)) (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem IsBlock.dehomogenize_col (hg : IsBlock g σ τ h) (a : Fin 3 → ℕ) : dehomogenize₂ K τ (col g a) =
    Polynomial.monomial (a (σ 2)) (rowLinearForm h 0 ^ a (σ 0) * rowLinearForm h 1 ^ a (σ 1)) := by
  have e : ∀ r, dehomogenize₂ K τ (lin g (σ r)) = ![Polynomial.C (rowLinearForm h 0), Polynomial.C (rowLinearForm h 1), Polynomial.X] r := by
    intro r
    have hr : ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [lin, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [dehomogenize₂, rowLinearForm]
  rw [col, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem IsBlock.act_slice (hg : IsBlock g σ τ h) {d : ℕ} (hd : d ≤ n) (y : Mon n → W) :
    act W (ternarySymPowerMatrix g n) y ∘ slice τ hd = act W (formMat h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have e : ∀ m', ternarySymPowerMatrix g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (rowLinearForm h 0 ^ m'.1 (σ 0) * rowLinearForm h 1 ^ m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [ternarySymPowerMatrix_apply, ← coeff_dehomogenize₂ τ (isHomogeneous_col g m'), hg.dehomogenize_col, slice_zero, slice_two,
      Polynomial.coeff_monomial]
    split_ifs <;> rfl
  rw [Function.comp_apply, act_apply, act_apply]
  refine (Fintype.sum_of_injective (slice σ hd) (slice_injective σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (exists_slice σ hd h), zero_smul]
  · rw [e, ite_eq_left (slice_two ..), slice_zero, slice_one]
    rfl

end TernaryForms
end AbcFoundations.JetTheory
