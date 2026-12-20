import Theorems.Abc
import Theorems.Bridge.Radical
import Theorems.Bridge.GeneralizedFermat

/-! Effective Fermat–Catalan and Beal bounds. Positive bases are allowed for
power triples. To bound the six coordinates we require each base to exceed one. -/

open Real
namespace FermatCatalanBeal

variable {x y z p q r : ℕ}

/-- The abc parameter n leaves margin 1/(n+1)² when the reciprocal sum is ≤ n/(n+1). -/
noncomputable def bound (n : ℕ) : ℕ :=
  ⌊exp (((n : ℝ) + 1)^2 * 2 ^ (2 ^ (12 * n + 89) : ℕ))⌋₊

/-- Clear the integer condition and apply the cached sharp unit-fraction theorem. -/
theorem hyperbolic_max (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : q*r + p*r + p*q < p*q*r) : (1/p + 1/q + 1/r : ℚ) ≤ 41/42 := by
  apply Theorems.Bridge.one_div_add_one_div_add_one_div_le (by omega) (by omega) (by omega)
  have hp' : (0 : ℚ) < p := by positivity
  have hq' : (0 : ℚ) < q := by positivity
  have hr' : (0 : ℚ) < r := by positivity
  have hc : (q : ℚ)*r + p*r + p*q < p*q*r := by exact_mod_cast h
  field_simp
  linarith

theorem beal_max (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hne : (p,q,r) ≠ (3,3,3)) : (1/p + 1/q + 1/r : ℚ) ≤ 11/12 := by
  have third {k : ℕ} (h : 3 ≤ k) : (1/k : ℚ) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  have fourth {k : ℕ} (h : 4 ≤ k) : (1/k : ℚ) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  simp only [ne_eq, Prod.mk.injEq] at hne
  obtain h | h | h : 4 ≤ p ∨ 4 ≤ q ∨ 4 ≤ r := by omega
  all_goals linarith only [third hp, third hq, third hr, fourth h]

private theorem log_base {a k M : ℕ} (ha : 0 < a) (hk : 0 < k) (h : a^k ≤ M) :
    log a ≤ (1 / (k : ℝ)) * log M := by
  have t := log_le_log (by positivity : (0 : ℝ) < (a : ℝ)^k)
    (show (a : ℝ)^k ≤ M by exact_mod_cast h)
  rw [log_pow] at t
  rw [one_div, le_inv_mul_iff₀ (by positivity)]
  exact t

private theorem height (n : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : (1/p + 1/q + 1/r : ℚ) ≤ n / ((n : ℚ) + 1))
    (hc : Nat.Coprime (x^p) (y^q)) (he : x^p + y^q = z^r) : z^r ≤ bound n := by
  let M := z^r
  let D : ℝ := 2 ^ (2 ^ (12 * n + 89) : ℕ)
  have hm : 0 < M := pow_pos hz _
  have hrad := Theorems.Bridge.radical_pow_mul_pow_mul_pow_le hx hy hz p q r
  have abc : (M : ℝ) ≤ exp D * ((x : ℝ) * y * z) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    (Theorems.abc_explicit n (pow_pos hx _) (pow_pos hy _) hc he).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hrad) (by positivity)) (exp_pos D).le)
  have l := log_le_log (by positivity) abc
  rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at l
  have hs' : (1/p + 1/q + 1/r : ℝ) ≤ n / ((n : ℝ) + 1) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hs
  have xyz : log x + log y + log z ≤ n / ((n : ℝ) + 1) * log M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs' (log_natCast_nonneg M))
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add (log_base hx hp (by unfold M; omega))
      (log_base hy hq (by unfold M; omega))) (log_base hz hr le_rfl)
  have t := l.trans (add_le_add_right (mul_le_mul_of_nonneg_left xyz (by positivity)) D)
  have final : log M ≤ ((n : ℝ) + 1)^2 * D := by
    field_simp at t
    linarith only [t]
  exact Nat.le_floor ((log_le_iff_le_exp (by positivity : (0 : ℝ) < M)).mp final)

/-- All positive power triples, including a unit summand. -/
theorem fermat_catalan_bound (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (h : q*r + p*r + p*q < p*q*r)
    (hc : Nat.Coprime (x^p) (y^q)) (he : x^p + y^q = z^r) : z^r ≤ bound 41 := by
  apply height 41 hx hy hz (by omega) (by omega) (by omega) _ hc he
  exact (hyperbolic_max hp hq hr h).trans (by norm_num)

/-- Euler's theorem removes the only case with reciprocal sum one. -/
theorem beal_bound (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hc : Nat.Coprime (x^p) (y^q)) (he : x^p + y^q = z^r) : z^r ≤ bound 11 := by
  have hne : (p,q,r) ≠ (3,3,3) := by
    rintro h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    exact fermatLastTheoremThree x y z (by omega) (by omega) (by omega) he
  apply height 11 hx hy hz (by omega) (by omega) (by omega) _ hc he
  exact (beal_max hp hq hr hne).trans (by norm_num)

private theorem power_box {a b c N : ℕ} (he : a + b = c) (h : c ≤ N) :
    (a,b,c) ≤ (N,N,N) := ⟨by change a ≤ N; omega, by change b ≤ N; omega, h⟩

theorem fermat_catalan_triples_finite :
    {(a,b,c) : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ q*r + p*r + p*q < p*q*r ∧ Nat.Coprime (x^p) (y^q) ∧
      a = x^p ∧ b = y^q ∧ c = z^r ∧ a + b = c}.Finite := by
  let N := bound 41
  refine (Set.finite_Iic (N,N,N)).subset ?_
  rintro ⟨a,b,c⟩ ⟨x,y,z,p,q,r,hx,hy,hz,hp,hq,hr,h,hc,rfl,rfl,rfl,he⟩
  exact power_box he (fermat_catalan_bound hx hy hz hp hq hr h hc he)

theorem beal_triples_finite :
    {(a,b,c) : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ Nat.Coprime (x^p) (y^q) ∧
      a = x^p ∧ b = y^q ∧ c = z^r ∧ a + b = c}.Finite := by
  let N := bound 11
  refine (Set.finite_Iic (N,N,N)).subset ?_
  rintro ⟨a,b,c⟩ ⟨x,y,z,p,q,r,hx,hy,hz,hp,hq,hr,hc,rfl,rfl,rfl,he⟩
  exact power_box he (beal_bound hx hy hz hp hq hr hc he)

/-- Both coordinates of a power are bounded by its value when the base is at least two. -/
private theorem coordinates {a k N : ℕ} (ha : 2 ≤ a) (hk : 0 < k) (h : a^k ≤ N) :
    a ≤ N ∧ k ≤ N :=
  ⟨(Nat.le_self_pow hk.ne' a).trans h,
   Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left ha k).trans h)⟩

theorem tuple_bound {N : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (he : x^p + y^q = z^r) (h : z^r ≤ N) :
    (x,y,z,p,q,r) ≤ (N,N,N,N,N,N) := by
  obtain ⟨bx,bp⟩ := coordinates hx hp (show x^p ≤ N by omega)
  obtain ⟨by',bq⟩ := coordinates hy hq (show y^q ≤ N by omega)
  obtain ⟨bz,br⟩ := coordinates hz hr h
  exact ⟨bx,by',bz,bp,bq,br⟩

theorem fermat_catalan_tuples_finite :
    {(x,y,z,p,q,r) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ | 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧
      2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ q*r + p*r + p*q < p*q*r ∧
      Nat.Coprime x y ∧ x^p + y^q = z^r}.Finite := by
  let N := bound 41
  refine (Set.finite_Iic (N,N,N,N,N,N)).subset ?_
  rintro ⟨x,y,z,p,q,r⟩ ⟨hx,hy,hz,hp,hq,hr,h,hc,he⟩
  exact tuple_bound hx hy hz (by omega) (by omega) (by omega) he
    (fermat_catalan_bound (by omega) (by omega) (by omega) hp hq hr h (hc.pow p q) he)

theorem beal_tuples_finite :
    {(x,y,z,p,q,r) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ | 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧
      3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ Nat.Coprime x y ∧ x^p + y^q = z^r}.Finite := by
  let N := bound 11
  refine (Set.finite_Iic (N,N,N,N,N,N)).subset ?_
  rintro ⟨x,y,z,p,q,r⟩ ⟨hx,hy,hz,hp,hq,hr,hc,he⟩
  exact tuple_bound hx hy hz (by omega) (by omega) (by omega) he
    (beal_bound (by omega) (by omega) (by omega) hp hq hr (hc.pow p q) he)

example : (1/2 + 1/3 + 1/7 : ℚ) = 41/42 := by norm_num
example : (1/3 + 1/3 + 1/4 : ℚ) = 11/12 := by norm_num
example : 3^2 ≤ bound 41 :=
  fermat_catalan_bound (x := 1) (y := 2) (p := 7) (q := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

#print axioms hyperbolic_max
#print axioms beal_max
#print axioms fermat_catalan_bound
#print axioms beal_bound
#print axioms fermat_catalan_triples_finite
#print axioms beal_triples_finite
#print axioms tuple_bound
#print axioms fermat_catalan_tuples_finite
#print axioms beal_tuples_finite
end FermatCatalanBeal
