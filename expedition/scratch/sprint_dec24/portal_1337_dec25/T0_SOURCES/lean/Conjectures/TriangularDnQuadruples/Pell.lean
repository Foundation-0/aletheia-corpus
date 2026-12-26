import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# The Pell sequences and the reduction to the Pell system

`Vx r + Uy r √8 = (3 + √8)^r`.  In the notation of the written proof `Uy r = P_{2r} / 2`,
`Sp r = Vx r + 2 Uy r = P_{2r+1}` and `Tp r = Vx r + 4 Uy r = Q_{2r+1}`.

* `pell_param`: every solution of `T² + 1 = 2 S²` is `(Sp m, Tp m)`;
* `gcd_Uy`: `gcd (Uy a) (Uy b) = Uy (gcd a b)`;
* `reduction`: Lemma 3.1 of the written proof;
* `dvd_prod_Uy`: Lemma 3.2(4) in divisibility form.
-/

namespace TriangularDnQuadruples

/-- The pair `(Vx r, Uy r)`. -/
def VU : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | r + 1 => (3 * (VU r).1 + 8 * (VU r).2, (VU r).1 + 3 * (VU r).2)

/-- `x`-coordinate of `(3 + √8)^r`. -/
def Vx (r : ℕ) : ℕ := (VU r).1

/-- `y`-coordinate of `(3 + √8)^r`; equals `P_{2r} / 2`. -/
def Uy (r : ℕ) : ℕ := (VU r).2

@[simp] theorem Vx_zero : Vx 0 = 1 := rfl
@[simp] theorem Uy_zero : Uy 0 = 0 := rfl
theorem Vx_succ (r : ℕ) : Vx (r + 1) = 3 * Vx r + 8 * Uy r := rfl
theorem Uy_succ (r : ℕ) : Uy (r + 1) = Vx r + 3 * Uy r := rfl
@[simp] theorem Uy_one : Uy 1 = 1 := rfl

theorem Vx_sq (r : ℕ) : Vx r ^ 2 = 8 * Uy r ^ 2 + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Vx_succ, Uy_succ]; nlinarith [ih]

theorem Vx_pos (r : ℕ) : 0 < Vx r := by
  have := Vx_sq r
  rcases Nat.eq_zero_or_pos (Vx r) with h | h
  · rw [h] at this; omega
  · exact h

theorem add_law (m n : ℕ) : Vx (m + n) = Vx m * Vx n + 8 * Uy m * Uy n ∧
    Uy (m + n) = Vx m * Uy n + Uy m * Vx n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Vx_succ, Uy_succ, Vx_succ, Uy_succ, ih.1, ih.2]
    constructor <;> ring

theorem Uy_add (m n : ℕ) : Uy (m + n) = Vx m * Uy n + Uy m * Vx n := (add_law m n).2

theorem coprime_Vx_Uy (r : ℕ) : Nat.Coprime (Vx r) (Uy r) := by
  rw [← Nat.isCoprime_iff_coprime]
  refine ⟨Vx r, -8 * Uy r, ?_⟩
  have := Vx_sq r
  have h : ((Vx r : ℤ)) ^ 2 = 8 * (Uy r : ℤ) ^ 2 + 1 := by exact_mod_cast this
  linear_combination h

theorem Uy_lt_succ (r : ℕ) : Uy r < Uy (r + 1) := by
  rw [Uy_succ]; have := Vx_pos r; omega

theorem Uy_strictMono : StrictMono Uy := strictMono_nat_of_lt_succ Uy_lt_succ

theorem Vx_lt_succ (r : ℕ) : Vx r < Vx (r + 1) := by
  rw [Vx_succ]; have := Vx_pos r; omega

theorem Vx_strictMono : StrictMono Vx := strictMono_nat_of_lt_succ Vx_lt_succ

/-- Every solution of `x² = 8 y² + 1` is `(Vx m, Uy m)`. -/
theorem pell_eq_solution : ∀ (y x : ℕ), x ^ 2 = 8 * y ^ 2 + 1 → ∃ m, x = Vx m ∧ y = Uy m := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x hxy
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · refine ⟨0, ?_, rfl⟩
      simp only [Vx_zero]
      have : x ^ 2 = 1 := by simpa using hxy
      simpa using this
    · have h1 : 2 * y < x := by nlinarith
      have h2 : x ≤ 3 * y := by nlinarith
      have h3 : 8 * y < 3 * x := by nlinarith
      obtain ⟨m, hm1, hm2⟩ := ih (3 * y - x) (by omega) (3 * x - 8 * y) (by
        have e1 : ((3 * x - 8 * y : ℕ) : ℤ) = 3 * x - 8 * y := by push_cast [h3.le]; ring
        have e2 : ((3 * y - x : ℕ) : ℤ) = 3 * y - x := by push_cast [h2]; ring
        have h : (x : ℤ) ^ 2 = 8 * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hxy
        have : ((3 * x - 8 * y : ℕ) : ℤ) ^ 2 = 8 * ((3 * y - x : ℕ) : ℤ) ^ 2 + 1 := by
          rw [e1, e2]; linear_combination h
        exact_mod_cast this)
      refine ⟨m + 1, ?_, ?_⟩
      · rw [Vx_succ, ← hm1, ← hm2]; omega
      · rw [Uy_succ, ← hm1, ← hm2]; omega

/-- `P_{2r+1}`. -/
def Sp (r : ℕ) : ℕ := Vx r + 2 * Uy r

/-- `Q_{2r+1}`. -/
def Tp (r : ℕ) : ℕ := Vx r + 4 * Uy r

theorem Tp_sq (r : ℕ) : Tp r ^ 2 + 1 = 2 * Sp r ^ 2 := by
  have := Vx_sq r; unfold Tp Sp; nlinarith

theorem Sp_sq (r : ℕ) : Sp r ^ 2 = 4 * Uy r * Uy (r + 1) + 1 := by
  have := Vx_sq r; unfold Sp; rw [Uy_succ]; nlinarith

theorem Sp_strictMono : StrictMono Sp := fun a b h => by
  have := Vx_strictMono h; have := Uy_strictMono h; unfold Sp; omega

theorem Sp_zero : Sp 0 = 1 := rfl

theorem odd_of_pell (S T : ℕ) (h : T ^ 2 + 1 = 2 * S ^ 2) : S % 2 = 1 ∧ T % 2 = 1 := by
  have h4 : ((T : ZMod 4)) ^ 2 + 1 = 2 * (S : ZMod 4) ^ 2 := by
    exact_mod_cast congrArg (Nat.cast (R := ZMod 4)) h
  have key : ∀ s t : ZMod 4, t ^ 2 + 1 = 2 * s ^ 2 → s.val % 2 = 1 ∧ t.val % 2 = 1 := by decide
  have := key _ _ h4
  rw [ZMod.val_natCast, ZMod.val_natCast] at this
  omega

/-- Every solution of `T² + 1 = 2 S²` is `(Sp m, Tp m)`. -/
theorem pell_param (S T : ℕ) (h : T ^ 2 + 1 = 2 * S ^ 2) : ∃ m, S = Sp m ∧ T = Tp m := by
  obtain ⟨hS, hT⟩ := odd_of_pell S T h
  have hST : S ≤ T := by nlinarith
  have hT2 : T ≤ 2 * S := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, T = S + 2 * y := ⟨(T - S) / 2, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, S = x + 2 * y := ⟨S - 2 * y, by omega⟩
  subst hy hx
  have hxy : x ^ 2 = 8 * y ^ 2 + 1 := by nlinarith
  obtain ⟨m, rfl, rfl⟩ := pell_eq_solution y x hxy
  exact ⟨m, rfl, by unfold Tp; ring⟩

/-! ### Strong divisibility -/

theorem gcd_Uy_add_self (m n : ℕ) : Nat.gcd (Uy m) (Uy (n + m)) = Nat.gcd (Uy m) (Uy n) := by
  rw [Uy_add, add_comm, Nat.gcd_add_mul_right_right (Uy m) _ (Vx n)]
  exact Nat.Coprime.gcd_mul_right_cancel_right (Uy n) (coprime_Vx_Uy m)

theorem gcd_Uy_add_mul_self (m n : ℕ) :
    ∀ k, Nat.gcd (Uy m) (Uy (n + k * m)) = Nat.gcd (Uy m) (Uy n)
  | 0 => by simp
  | k + 1 => by
    rw [← gcd_Uy_add_mul_self m n k, add_mul, ← add_assoc, one_mul, gcd_Uy_add_self _ _]

/-- `Uy` is a strong divisibility sequence. -/
theorem gcd_Uy (m n : ℕ) : Uy (Nat.gcd m n) = Nat.gcd (Uy m) (Uy n) := by
  induction m, n using Nat.gcd.induction with
  | H0 => simp
  | H1 m n _ h' =>
    rw [← Nat.gcd_rec m n] at h'
    conv_rhs => rw [← Nat.mod_add_div' n m]
    rwa [gcd_Uy_add_mul_self m (n % m) (n / m), Nat.gcd_comm (Uy m) _]

theorem coprime_Uy_succ (l : ℕ) : Nat.Coprime (Uy l) (Uy (l + 1)) := by
  unfold Nat.Coprime
  rw [← gcd_Uy]
  simp

/-- Lemma 3.2(4) in divisibility form. -/
theorem dvd_prod_Uy (n l j : ℕ) (hl : n ∣ Uy l * Uy (l + 1)) (hj : n ∣ Uy j * Uy (j + 1)) :
    n ∣ Uy (Nat.gcd l j) * Uy (Nat.gcd l (j + 1)) * Uy (Nat.gcd (l + 1) j) *
      Uy (Nat.gcd (l + 1) (j + 1)) := by
  have split : ∀ a b x : ℕ, Nat.Coprime a b → x ∣ a * b → x = Nat.gcd x a * Nat.gcd x b :=
    fun a b x hab hx => by
      rw [← Nat.Coprime.gcd_mul x hab]
      exact (Nat.gcd_eq_left hx).symm
  have hn := split _ _ _ (coprime_Uy_succ l) hl
  set u := Nat.gcd n (Uy l)
  set v := Nat.gcd n (Uy (l + 1))
  have hu : u ∣ Uy j * Uy (j + 1) := (Nat.gcd_dvd_left _ _).trans hj
  have hv : v ∣ Uy j * Uy (j + 1) := (Nat.gcd_dvd_left _ _).trans hj
  have hu' := split _ _ _ (coprime_Uy_succ j) hu
  have hv' := split _ _ _ (coprime_Uy_succ j) hv
  have d1 : Nat.gcd u (Uy j) ∣ Uy (Nat.gcd l j) := by
    rw [gcd_Uy]; exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)
  have d2 : Nat.gcd u (Uy (j + 1)) ∣ Uy (Nat.gcd l (j + 1)) := by
    rw [gcd_Uy]; exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)
  have d3 : Nat.gcd v (Uy j) ∣ Uy (Nat.gcd (l + 1) j) := by
    rw [gcd_Uy]; exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)
  have d4 : Nat.gcd v (Uy (j + 1)) ∣ Uy (Nat.gcd (l + 1) (j + 1)) := by
    rw [gcd_Uy]; exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)
  rw [hn, hu', hv', ← mul_assoc]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul d1 d2) d3) d4

/-! ### Lemma 3.1 -/

/-- `2` is not a square modulo `p` when `p ≡ 3, 5 (mod 8)`. -/
theorem dvd_of_sq_add_sq (p S T : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (h : T ^ 2 + p ^ 2 = 2 * S ^ 2) : p ∣ S := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hz : ((T : ZMod p)) ^ 2 = 2 * (S : ZMod p) ^ 2 := by
    have := congrArg (Nat.cast (R := ZMod p)) h
    push_cast at this
    rwa [ZMod.natCast_self, zero_pow two_ne_zero, add_zero] at this
  by_contra hS
  have hS' : (S : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have : IsSquare (2 : ZMod p) := ⟨T / S, by field_simp; rw [hz]⟩
  rw [ZMod.exists_sq_eq_two_iff hp2] at this
  omega

theorem coprime_eight_n (p n : ℕ) (hn : 8 * n + 1 = p ^ 2) :
    Nat.Coprime (8 * n) (p ^ 2) := by
  have : Nat.Coprime (8 * n) (8 * n + 1) := by
    simp [Nat.coprime_self_add_right]
  rwa [hn] at this

/-- Lemma 3.1 of the written proof. -/
theorem reduction (p n c d S T X Y Z : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hn : 8 * n + 1 = p ^ 2) (hc : 0 < c) (hcd : c < d)
    (h1 : 8 * n * c + p ^ 2 = S ^ 2) (h2 : 16 * n * c + p ^ 2 = T ^ 2)
    (h3 : 8 * n * d + p ^ 2 = X ^ 2) (h4 : 16 * n * d + p ^ 2 = Y ^ 2)
    (h5 : 8 * c * d + p ^ 2 = Z ^ 2) :
    ∃ c' d' Z' l j : ℕ, c = p ^ 2 * c' ∧ d = p ^ 2 * d' ∧ 1 ≤ l ∧ l < j ∧
      8 * n * c' + 1 = Sp l ^ 2 ∧ 16 * n * c' + 1 = Tp l ^ 2 ∧
      8 * n * d' + 1 = Sp j ^ 2 ∧ 16 * n * d' + 1 = Tp j ^ 2 ∧
      8 * p ^ 2 * c' * d' + 1 = Z' ^ 2 := by
  have hp0 : 0 < p := hp.pos
  have hn0 : 0 < n := by
    have : 3 ≤ p := by omega
    nlinarith
  -- one pair at a time
  have step : ∀ e U W : ℕ, 0 < e → 8 * n * e + p ^ 2 = U ^ 2 → 16 * n * e + p ^ 2 = W ^ 2 →
      ∃ e' U' W', e = p ^ 2 * e' ∧ U = p * U' ∧ W = p * W' ∧ 8 * n * e' + 1 = U' ^ 2 ∧
        16 * n * e' + 1 = W' ^ 2 := by
    intro e U W he hU hW
    have hpU : p ∣ U := dvd_of_sq_add_sq p U W hp hp8 (by nlinarith)
    obtain ⟨U', rfl⟩ := hpU
    have hpW : p ∣ W := by
      have e : W ^ 2 + p ^ 2 = 2 * (p * U') ^ 2 := by nlinarith
      have : p ^ 2 ∣ W ^ 2 := by
        refine (Nat.dvd_add_left (dvd_refl (p ^ 2))).mp ?_
        rw [e]; exact Dvd.intro (2 * U' ^ 2) (by ring)
      exact (Nat.pow_dvd_pow_iff two_ne_zero).mp this
    obtain ⟨W', rfl⟩ := hpW
    have hcop := coprime_eight_n p n hn
    have hdvd : p ^ 2 ∣ 8 * n * e := by
      refine (Nat.dvd_add_left (dvd_refl (p ^ 2))).mp ?_
      rw [hU]; exact Dvd.intro (U' ^ 2) (by ring)
    obtain ⟨e', rfl⟩ := (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd)
    refine ⟨e', U', W', rfl, rfl, rfl, ?_, ?_⟩
    · have : p ^ 2 * (8 * n * e' + 1) = p ^ 2 * U' ^ 2 := by rw [← mul_pow, ← hU]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    · have : p ^ 2 * (16 * n * e' + 1) = p ^ 2 * W' ^ 2 := by rw [← mul_pow, ← hW]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  obtain ⟨c', S', T', rfl, rfl, rfl, hS', hT'⟩ := step c S T hc h1 h2
  obtain ⟨d', X', Y', rfl, rfl, rfl, hX', hY'⟩ := step d X Y (by omega) h3 h4
  have hc' : 0 < c' := by rcases Nat.eq_zero_or_pos c' with h | h <;> simp_all
  have hcd' : c' < d' := by
    by_contra h; push Not at h
    exact absurd hcd (not_lt.mpr (Nat.mul_le_mul_left _ h))
  -- the fifth equation
  have hpZ : p ∣ Z := by
    have : p ^ 2 ∣ Z ^ 2 := ⟨8 * p ^ 2 * c' * d' + 1, by rw [← h5]; ring⟩
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp this
  obtain ⟨Z', rfl⟩ := hpZ
  have hZ' : 8 * p ^ 2 * c' * d' + 1 = Z' ^ 2 := by
    have : p ^ 2 * (8 * p ^ 2 * c' * d' + 1) = p ^ 2 * Z' ^ 2 := by rw [← mul_pow, ← h5]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  -- Pell parametrization
  obtain ⟨l, rfl, rfl⟩ := pell_param S' T' (by nlinarith)
  obtain ⟨j, rfl, rfl⟩ := pell_param X' Y' (by nlinarith)
  have hl : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; rw [Sp_zero] at hS'
      have := Nat.mul_pos (Nat.mul_pos (by norm_num : 0 < 8) hn0) hc'; omega
    · exact h
  have hlj : l < j := by
    have : Sp l < Sp j := by
      have : 8 * n * c' < 8 * n * d' := Nat.mul_lt_mul_of_pos_left hcd' (by omega)
      have : Sp l ^ 2 < Sp j ^ 2 := by omega
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
    exact Sp_strictMono.lt_iff_lt.mp this
  exact ⟨c', d', Z', l, j, rfl, rfl, hl, hlj, hS', hT', hX', hY', hZ'⟩

end TriangularDnQuadruples
