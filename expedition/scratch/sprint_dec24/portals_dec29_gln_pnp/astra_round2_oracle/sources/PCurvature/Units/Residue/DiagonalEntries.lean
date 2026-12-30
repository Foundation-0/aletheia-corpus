import PCurvature.Units.Residue.PolynomialFunctions
import PCurvature.Units.Residue.Wiebe

noncomputable section
namespace PCurvatureTheory.Diag.Residue
open MvPolynomial Finset
open scoped Polynomial
variable {K ι : Type} [Field K] [Fintype ι]

def cf (b : ι → ℤ) : MvPolynomial ι K →ₗ[K] K := (basisMonomials ι K).constr K fun m => if ∀ i, (m i : ℤ) = b i then 1 else 0

theorem constr_monomial {E : Type} [AddCommGroup E] [Module K E] (F : (ι →₀ ℕ) → E) (m) (x : K) :
    (basisMonomials ι K).constr K F (monomial m x) = x • F m := by
  rw [← (basisMonomials ι K).constr_basis K F m, ← map_smul, coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]

theorem coe_scaled_integer_coord (m : ι → ℕ) (f : MvPolynomial ι K) : cf (fun i => m i) f = f.coeff (ex m) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial a x => rw [cf, constr_monomial]; simp [Finsupp.ext_iff]
  | add f g hf hg => simp [hf, hg]

theorem coeff_diffOp (b : ι → ℤ) (a c : ι →₀ ℕ) (f : MvPolynomial ι K) :
    cf (fun i => b i - c i + a i) (diffOp K a c f) = (∏ i, (descPochhammer K (c i)).eval (b i : K)) * cf b f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, mul_add]
  | monomial m x =>
    trans (∏ i, ((m i).descFactorial (c i) : K)) * cf b (monomial m x)
    all_goals simp only [cf, diffOp, constr_monomial, map_smul]
    · by_cases! h : ∀ i, c i ≤ m i
      · simp [h, mul_comm]
      · obtain ⟨i, hi⟩ := h
        rw [prod_eq_zero (mem_univ i)] <;> simp [Nat.descFactorial_of_lt hi]
    · split_ifs with h
      · simp [← h, descPochhammer_eval_eq_descFactorial]
      · simp

variable (u : ι → K) (ρ : MvPolynomial ι K →ₐ[K] Module.End K (MvPolynomial ι K))

def entry (δ : ι → ℤ) (a : ι → ℕ) : K := cf (fun i => a i + δ i) (ρ (∏ i, ((u i)⁻¹ • X i) ^ a i) 1)

variable {u ρ} [DecidableEq ι] {w : ι → ℕ} (hu : ∀ ν, u ν ≠ 0) (hρ : ∀ ν, Raises w ν (u ν) (ρ (X ν)))

def wz (w : ι → ℕ) (δ : ι → ℤ) : ℤ := ∑ i, δ i * w i

theorem intWeight_add (δ γ : ι → ℤ) : wz w (δ + γ) = wz w δ + wz w γ := by simp [wz, add_mul, sum_add_distrib]

include hu hρ

theorem step (ν : ι) : ∃ (n : ℕ) (x : Fin n → K) (γ : Fin n → ι → ℤ) (c : Fin n → ι → ℕ), (∀ t, 0 < wz w (γ t)) ∧ ∀ δ a,
    entry u ρ δ (a + Pi.single ν 1) - entry u ρ δ a =
      ∑ t, x t * ((∏ i, (descPochhammer K (c t i)).eval (a i + (δ + γ t) i : K)) * entry u ρ (δ + γ t) a) := by
  obtain ⟨n, x, T, h⟩ := Submodule.mem_span_set'.1 (hρ ν)
  choose b c hw hT using fun t => (T t).2
  let γ (t) (i) : ℤ := c t i + Finsupp.single ν 1 i - b t i
  refine ⟨n, fun t => (u ν)⁻¹ * x t, γ, fun t => c t, fun t => ?_, fun δ a => ?_⟩
  · have := hw t
    simp only [Finsupp.weight_eq_sum, smul_eq_mul] at this
    simp [wz, γ, sub_mul, add_mul, sum_add_distrib, Finsupp.single_apply]
    exact mod_cast this
  have e : ∏ i, ((u i)⁻¹ • X i : MvPolynomial ι K) ^ (a + Pi.single ν 1 : ι → ℕ) i = (u ν)⁻¹ • X ν * ∏ i, ((u i)⁻¹ • X i) ^ a i := by
    simp only [Pi.add_apply, pow_add, prod_mul_distrib]; simp [Pi.single_apply, mul_comm]
  simp only [entry, e, map_mul, map_smul, ← eq_sub_iff_add_eq.1 h, hT, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, map_add, map_sum, smul_eq_mul, mul_add, inv_mul_cancel_left₀ (hu ν), mul_sum, mul_assoc, sub_eq_iff_eq_add]
  generalize ρ _ 1 = f
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    congr 2
    convert coeff_diffOp (fun i => a i + (δ + γ t) i) (b t) (c t) f using 4 with i
    · simp [γ, Pi.single_apply, Finsupp.single_apply]; grind
    · simp
  · simpa [Pi.single_apply, Finsupp.single_apply, eq_comm, add_right_comm] using coeff_diffOp (fun i => a i + δ i) (.single ν 1) 0 f

theorem entry_top (a : ι → ℕ) (δ : ι → ℤ) (h : 0 ≤ wz w δ) : entry u ρ δ a = if δ = 0 then 1 else 0 := by
  induction a using WellFoundedLT.induction generalizing δ with | _ a ih
  by_cases! ha : ∀ i, a i = 0
  · simp only [entry, ha, pow_zero, prod_const_one, map_one, Module.End.one_apply]
    rw [cf, one_def, constr_monomial]; simp [funext_iff, eq_comm]
  obtain ⟨ν, hν⟩ := ha
  obtain ⟨a, rfl⟩ : ∃ b, a = b + Pi.single ν 1 := ⟨a - Pi.single ν 1, by ext i; simp [Pi.single_apply]; grind⟩
  replace ih := ih a (Pi.lt_def.2 ⟨by simp, ν, by simp⟩)
  obtain ⟨n, x, γ, c, hγ, e⟩ := step hu hρ ν
  rw [← ih δ h, ← sub_eq_zero, e]
  refine sum_eq_zero fun t _ => ?_
  have : 0 < wz w (δ + γ t) := by linarith [hγ t, intWeight_add (w := w) δ (γ t)]
  rw [ih _ this.le, ite_eq_right fun h => by rw [h] at this; simp [wz] at this]; simp

variable [CharZero K]

theorem entry_mem : ∃ C : ℕ, ∀ (n : ℕ) δ, -wz w δ < n → entry u ρ δ ∈ pol K ι (C * n) := by
  choose k x γ c hγ e using step hu hρ
  obtain ⟨C, hC⟩ := Finite.exists_le fun y : Σ ν, Fin (k ν) × ι => c y.1 y.2.1 y.2.2
  refine ⟨C + 1, fun n => ?_⟩
  induction n with intro δ h
  | zero => rw [funext fun a => entry_top hu hρ a δ (by omega)]; exact const_mem _
  | succ n ih =>
    refine mem_pol_succ (d := (C + 1) * n + C) fun ν => ?_
    convert Submodule.sum_mem _ fun t (_ : t ∈ univ) => Submodule.smul_mem _ (x ν t) <|
      prod_mul_mem (e := C) (ih (δ + γ ν t) (by have := hγ ν t; rw [intWeight_add]; omega))
        (fun i => (descPochhammer K (c ν t i)).taylor ((δ + γ ν t) i : K)) fun i => by simpa using hC ⟨ν, t, i⟩
    simp [e, Polynomial.taylor_eval]

theorem entry_line : ∃ C : ℕ, ∀ (n : ℕ) δ, -wz w δ < n → ∃ P ∈ Polynomial.degreeLT K (C * n), P.eval (-1) = (if δ = 0 then 1 else 0) ∧
    ∀ (N : ℕ) (a : ι → ℕ), (∀ i, a i = N + -δ i) → P.eval (N : K) = entry u ρ δ a := by
  obtain ⟨C, hC⟩ := entry_mem hu hρ
  refine ⟨Fintype.card ι * C + 1, fun n δ h => ?_⟩
  obtain rfl | hn := n.eq_zero_or_pos
  · have : δ ≠ 0 := fun e => by simp [e, wz] at h
    exact ⟨0, zero_mem _, by simp [this, entry_top hu hρ _ δ (by omega)]⟩
  have deg {P : K[X]} (h : P.natDegree ≤ Fintype.card ι * (C * n)) : P ∈ Polynomial.degreeLT K ((Fintype.card ι * C + 1) * n) :=
    Polynomial.mem_degreeLT.2 (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by linarith)))
  by_cases! hδ : ∀ i, 0 ≤ δ i
  · exact ⟨.C _, deg (by simp only [Polynomial.natDegree_C, zero_le]), Polynomial.eval_C, fun N a _ => by
      rw [entry_top hu hρ a δ (sum_nonneg fun i _ => mul_nonneg (hδ i) (by simp)), Polynomial.eval_C]⟩
  obtain ⟨i, hi⟩ := hδ
  obtain ⟨P, hd, h1, hP⟩ := line (hC n δ h) (fun i => -δ i) (neg_pos.2 hi) fun a ha => by
    have (m : ι →₀ ℕ) : ¬∀ i, (m i : ℤ) = a i + δ i := fun h => by have := h i; omega
    simp [entry, cf, this, Module.Basis.constr_apply]
  exact ⟨P, deg hd, by rw [h1, ite_eq_right fun h => by simp [h] at hi], hP⟩

theorem key : ∃ C : ℕ, ∀ (m : ι → ℕ) (n : ℕ) (g : MvPolynomial ι K), Low w (2 * wz w (m ·) + n - 1) g →
    ∃ P ∈ Polynomial.degreeLT K (C * n), P.eval (-1) = g.coeff (ex m) ∧ ∀ N : ℕ, (∀ i, m i ≤ N) →
      P.eval (N : K) = (∏ i, (u i)⁻¹ ^ N) * (ρ ((∏ i, X i ^ (N - m i)) * g) 1).coeff (ex fun _ => N) := by
  choose! C P hd h1 hP using entry_line hu hρ
  refine ⟨C, fun m n g hg => ?_⟩
  let δ (β : ι →₀ ℕ) (i) : ℤ := m i - β i
  have h (β) (hβ : β ∈ g.support) : -wz w (δ β) < n := by
    have := hg β hβ
    simp [wz, δ, sub_mul, Finsupp.weight_eq_sum] at this ⊢
    omega
  refine ⟨∑ β ∈ g.support, (g.coeff β * ∏ i, (u i)⁻¹ ^ δ β i) • P n (δ β), sum_mem fun β hβ => Submodule.smul_mem _ _ (hd _ _ (h β hβ)),
    ?_, fun N hN => ?_⟩
  all_goals
    conv_rhs => rw [g.as_sum]
    simp only [Polynomial.eval_finsetSum, mul_sum, map_sum, LinearMap.sum_apply, coeff_sum, Polynomial.eval_smul]
    refine sum_congr rfl fun β hβ => ?_
  · have : β = ex m ↔ δ β = 0 := by simp [δ, funext_iff, Finsupp.ext_iff]; grind
    by_cases e : δ β = 0 <;> rw [h1 _ _ (h β hβ)] <;> simp [this, e]
  · have e : (∏ i, X i ^ (N - m i)) * monomial β (g.coeff β) = g.coeff β • ∏ i, (X i : MvPolynomial ι K) ^ (N - m i + β i) := by
      simp [monomial_eq, pow_add, prod_mul_distrib, smul_eq_C_mul, mul_left_comm]
    have e' (i) : ((N - m i + β i : ℕ) : ℤ) + δ β i = N := by grind
    have e'' (i) : (u i)⁻¹ ^ N = (u i)⁻¹ ^ (N - m i + β i) * (u i)⁻¹ ^ δ β i := by
      simp only [← zpow_natCast, ← zpow_add₀ (inv_ne_zero (hu i)), e']
    rw [hP _ _ (h β hβ) N (fun i => N - m i + β i) (by grind)]
    simp only [e, e', e'', entry, coe_scaled_integer_coord, smul_pow, prod_smul, map_smul, LinearMap.smul_apply, coeff_smul, prod_mul_distrib, smul_eq_mul]
    ring

end PCurvatureTheory.Diag.Residue
