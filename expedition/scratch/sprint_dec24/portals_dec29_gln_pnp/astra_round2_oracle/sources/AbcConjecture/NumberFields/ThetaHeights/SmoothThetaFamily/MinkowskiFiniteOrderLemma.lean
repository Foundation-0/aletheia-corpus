module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Finset

private theorem natCast_mul_apply {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℕ)
    (Z : Matrix ι ι ℤ) (i j : ι) : ((c : Matrix ι ι ℤ) * Z) i j = (c : ℤ) * Z i j := by
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]

private theorem natCast_dvd_iff {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℕ)
    (M : Matrix ι ι ℤ) : (c : Matrix ι ι ℤ) ∣ M ↔ ∀ i j, (c : ℤ) ∣ M i j := by
  constructor
  · rintro ⟨Z, rfl⟩ i j
    exact ⟨Z i j, natCast_mul_apply c Z i j⟩
  · intro h
    refine ⟨Matrix.of fun i j => M i j / c, ?_⟩
    ext i j
    rw [natCast_mul_apply, Matrix.of_apply, Int.mul_ediv_cancel' (h i j)]

private theorem congruentOne_iff {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : CongruentOne n γ ↔ (n : Matrix ι ι ℤ) ∣ γ - 1 := by
  rw [natCast_dvd_iff]
  rfl

private theorem natCast_dvd_pow_sub_one {R : Type} [Ring R] (c : ℕ) (x : R)
    (h : (c : R) ∣ x - 1) (m : ℕ) : (c : R) ∣ x ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : x ^ (m + 1) - 1 = (x ^ m - 1) * x + (x - 1) := by
      rw [pow_succ, sub_mul, one_mul]
      abel
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left ih x) h

private theorem mul_natCast_eq_neg_sum {R : Type} [Ring R] (x : R) (l : ℕ)
    (h : (x + 1) ^ l = 1) : x * l = -∑ m ∈ Ico 2 (l + 1), x ^ m * (l.choose m : R) := by
  have hsum := (Commute.one_right x).add_pow l
  rw [h] at hsum
  simp only [one_pow, mul_one] at hsum
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ l + 1),
    ← range_eq_Ico, sum_range_succ, sum_range_succ, sum_range_zero] at hsum
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one,
    Nat.choose_one_right] at hsum
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← add_right_inj (1 : R), add_zero, ← add_assoc]
  exact hsum.symm

private theorem natCast_dvd_term {R : Type} [Ring R] (Z : R) (q N C m : ℕ)
    (hN : N ∣ q ^ m * C) : (N : R) ∣ ((q : R) * Z) ^ m * (C : R) := by
  obtain ⟨K, hK⟩ := hN
  refine ⟨K * Z ^ m, ?_⟩
  rw [(Nat.cast_commute q Z).mul_pow, mul_assoc, ← (Nat.cast_commute C (Z ^ m)).eq, ← mul_assoc,
    ← Nat.cast_pow, ← Nat.cast_mul, hK, Nat.cast_mul, mul_assoc]

private theorem natCast_dvd_mul_of_pow_eq_one {R : Type} [Ring R] (Z : R) (q l N : ℕ)
    (h : ((q : R) * Z + 1) ^ l = 1) (hN : ∀ m, 2 ≤ m → m ≤ l → N ∣ q ^ m * l.choose m) :
    (N : R) ∣ ((q * l : ℕ) : R) * Z := by
  have key := mul_natCast_eq_neg_sum _ l h
  have e : ((q * l : ℕ) : R) * Z = (q : R) * Z * l := by
    rw [Nat.cast_mul, mul_assoc, mul_assoc, (Nat.cast_commute l Z).eq]
  rw [e, key, dvd_neg]
  refine Finset.dvd_sum fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  exact natCast_dvd_term Z q N _ m (hN m hm.1 (by omega))

private theorem pow_succ_dvd_sub_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {δ : Matrix ι ι ℤ} {p l b : ℕ} (hp : p.Prime) (hl : l.Prime) (hδ : δ ^ l = 1) (hb : 1 ≤ b)
    (h2 : p = 2 → 2 ≤ b) (hdvd : ∀ i j, ((p ^ b : ℕ) : ℤ) ∣ (δ - 1) i j) :
    ∀ i j, ((p ^ (b + 1) : ℕ) : ℤ) ∣ (δ - 1) i j := by
  obtain ⟨Z, hZ⟩ := (natCast_dvd_iff _ _).2 hdvd
  have hδ' : (((p ^ b : ℕ) : Matrix ι ι ℤ) * Z + 1) ^ l = 1 := by rw [← hZ, sub_add_cancel, hδ]
  suffices hZp : ∀ i j, (p : ℤ) ∣ Z i j by
    intro i j
    rw [hZ, natCast_mul_apply, pow_succ, Nat.cast_mul]
    exact mul_dvd_mul_left _ (hZp i j)
  have hpb : ((p : ℤ) ^ b) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hlp : l = p
  · subst hlp
    have hN := natCast_dvd_mul_of_pow_eq_one Z (l ^ b) l (l ^ (b + 2)) hδ' ?_
    · intro i j
      have hij := (natCast_dvd_iff _ _).1 hN i j
      rw [natCast_mul_apply] at hij
      have e1 : ((l ^ (b + 2) : ℕ) : ℤ) = (l : ℤ) ^ b * ((l : ℤ) * l) := by push_cast; ring
      have e2 : ((l ^ b * l : ℕ) : ℤ) * Z i j = (l : ℤ) ^ b * ((l : ℤ) * Z i j) := by
        push_cast; ring
      rw [e1, e2, mul_dvd_mul_iff_left hpb, mul_dvd_mul_iff_left hp0] at hij
      exact hij
    · intro m hm2 hml
      rw [← pow_mul]
      rcases lt_or_eq_of_le hml with hlt | rfl
      · have hbm : b * 2 ≤ b * m := Nat.mul_le_mul_left b hm2
        refine (pow_dvd_pow l (by omega : b + 2 ≤ b * m + 1)).trans ?_
        rw [pow_succ]
        exact mul_dvd_mul_left _ (hl.dvd_choose_self (by omega) hlt)
      · rw [Nat.choose_self, mul_one]
        refine pow_dvd_pow m ?_
        by_cases hm : m = 2
        · subst hm
          have := h2 rfl
          omega
        · have hm3 : b * 3 ≤ b * m := Nat.mul_le_mul_left b (by omega)
          omega
  · have hN := natCast_dvd_mul_of_pow_eq_one Z (p ^ b) l (p ^ (b + 1)) hδ' ?_
    · intro i j
      have hij := (natCast_dvd_iff _ _).1 hN i j
      rw [natCast_mul_apply] at hij
      have e1 : ((p ^ (b + 1) : ℕ) : ℤ) = (p : ℤ) ^ b * p := by push_cast; ring
      have e2 : ((p ^ b * l : ℕ) : ℤ) * Z i j = (p : ℤ) ^ b * ((l : ℤ) * Z i j) := by
        push_cast; ring
      rw [e1, e2, mul_dvd_mul_iff_left hpb] at hij
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hij with hpl | hpz
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hl).1 (Int.natCast_dvd_natCast.1 hpl)).symm
          hlp
      · exact hpz
    · intro m hm2 _
      rw [← pow_mul]
      have hbm : b * 2 ≤ b * m := Nat.mul_le_mul_left b hm2
      exact (pow_dvd_pow p (by omega : b + 1 ≤ b * m)).trans (dvd_mul_right _ _)

private theorem exists_prime_pow_dvd {n : ℕ} (hn : 3 ≤ n) :
    ∃ p a, p.Prime ∧ 1 ≤ a ∧ (p = 2 → 2 ≤ a) ∧ p ^ a ∣ n := by
  by_cases hodd : ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ 2
  · obtain ⟨p, hp, hpn, hp2⟩ := hodd
    exact ⟨p, 1, hp, le_rfl, fun h => absurd h hp2, by simpa using hpn⟩
  · push Not at hodd
    have h := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n ≠ 0)
      (fun hd hdn => hodd _ hd hdn)
    set k := n.primeFactorsList.length
    refine ⟨2, 2, Nat.prime_two, by omega, fun _ => le_rfl, ?_⟩
    rw [h]
    refine pow_dvd_pow 2 ?_
    by_contra hk
    have hle : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← h] at hle
    omega

private theorem eq_one_of_pow_prime_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {δ : Matrix ι ι ℤ} {n l : ℕ} (hn : 3 ≤ n) (hl : l.Prime) (hδ : δ ^ l = 1)
    (hc : CongruentOne n δ) : δ = 1 := by
  obtain ⟨p, a, hp, ha, h2, hpa⟩ := exists_prime_pow_dvd hn
  have hdvd : ∀ b, a ≤ b → ∀ i j, ((p ^ b : ℕ) : ℤ) ∣ (δ - 1) i j := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => exact fun i j => (Int.natCast_dvd_natCast.2 hpa).trans (hc i j)
    | succ b hab ih =>
      exact pow_succ_dvd_sub_one hp hl hδ (by omega) (fun h => (h2 h).trans hab) ih
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  rw [Matrix.zero_apply]
  set y := (δ - 1) i j
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd (a + y.natAbs) (by omega) i j) ?_
  rw [Int.natAbs_natCast]
  exact (Nat.lt_pow_self hp.one_lt).trans_le (Nat.pow_le_pow_right hp.pos (by omega))

theorem finiteOrderCongruentOne_holds : FiniteOrderCongruentOne := by
  intro ι _ _ γ n k hn hk hγ hc
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simpa using hγ
    obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd hk1
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    have hδ : (γ ^ m) ^ l = 1 := by rw [← pow_mul, mul_comm, hγ]
    have hcm : CongruentOne n (γ ^ m) :=
      (congruentOne_iff _ _).2 (natCast_dvd_pow_sub_one _ _ ((congruentOne_iff _ _).1 hc) m)
    have hlt : m < l * m := by
      have := hl.two_le
      nlinarith
    exact ih m hlt hm (eq_one_of_pow_prime_eq_one hn hl hδ hcm)

end AbcNumberFields.ThetaHeights
