import Init

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-
  Pure Init certificate, classified N0, for the two-step variance-preserving
  coordinate downdate on a 2x2 Gram.

  The live gain is the product of the downdate pivot ratios. On coordinate k
  the pivot is `beta + scale^2 M_kk`, and the matrix is replaced by
  `M_ij - scale^2 M_ik M_kj / pivot`. The frozen gain reuses the original Gram
  on both coordinates and still updates the conditional covariance `s1^2 I`.
  The symbolic block works in the polynomial ring with `s1^2 = 1 - a1^2` and
  `s2^2 = 1 - a2^2`, `scale^2 = a2^2 / a1^2`, `beta = 1 - scale^2`, and
  `rho = a2^2 / s2^2`. Sign hypotheses keep `beta` positive; they are not steps
  in the cancellation. The quotients assume the denominators `a1` and `s2`, and
  every pivot, are not the zero polynomial.

  (a) `beta I + scale^2 C = s2^2 I + a2^2 P`, so the intermediate link cancels.
  Both conditional pivots equal `s2^2`. Both live orders equal `det(I + rho P)`.
  (b) The frozen product equals `(1 + rho a)(1 + rho b)`. The excess of that
  product over either live scan equals `scale^4 (a1^2 c)^2 / s2^4`, which is
  the same rational as `rho^2 c^2`. The numerator of `rho^2 c^2` is the monomial
  `c^2 a2^4`. For a nonzero `a2` that monomial vanishes if and only if `c = 0`.
  The excess is the difference of the two scan gains. It is not introduced by
  defining the live value as the frozen value minus the defect.
  (c) Each rational orthogonal family is `[[u, -v], [v, u]]` or
  `[[u, v], [v, -u]]`. Imposing `u^2 + v^2 = 1` leaves
  `det(I + rho R P R^T)` equal to `det(I + rho P)`. The `(0,0)` entry moves by
  `(b - a) v^2 - 2 c u v` or `(b - a) v^2 + 2 c u v`, and neither polynomial is
  identically zero.

  Beside the scan, elimination pivots multiply to the determinant for a
  symbolic 2x2 and a symbolic 3x3. For a symmetric 3x3,
  `h00 * (h00*h11*h22 - det H)` equals the sum of four squares displayed in
  `hadamard_n3_sos`. Inequality signs are not claimed. There is no general-n
  induction in this file.

  The PR #10 anchor is one rational point of the same scan: links `(3/5, 4/5)`
  and `(5/13, 12/13)`, cross `1/5`, `rho = 25/144`, live `32761/20736`, frozen
  `16393/10368`, excess `25/20736`, cleared `2 * 16393 - 32761 = 25`.
-/

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_two_mul_af (n : Nat) : 2 * n = n + n := by
  rw [Nat.succ_mul, Nat.one_mul]

theorem nat_add_sq_af (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [nat_add_mul_af, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a,
      Nat.add_assoc (a * a) (a * b) (a * b + b * b),
      ← Nat.add_assoc (a * b) (a * b) (b * b),
      ← nat_two_mul_af (a * b),
      ← Nat.add_assoc (a * a) (2 * (a * b)) (b * b)]

theorem nat_mul_four_swap_af (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc_af a b (c * d), ← nat_mul_assoc_af b c d, Nat.mul_comm b c,
      nat_mul_assoc_af c b d, ← nat_mul_assoc_af a c (b * d)]

theorem nat_add_sub_of_le_af {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_add_sub_cancel_left_af (a b : Nat) : (a + b) - a = b := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih =>
      rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
      exact ih

theorem nat_add_left_cancel_af {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem variance_completion (p k : Nat) (h : k ≤ p) :
    (p + k) * (p + k) = 4 * (p * k) + (p - k) * (p - k) := by
  have hp : p = k + (p - k) := (nat_add_sub_of_le_af h).symm
  rw [hp]
  have hshift : (k + (p - k)) + k = (k + k) + (p - k) := by
    rw [Nat.add_assoc, Nat.add_comm (p - k) k, ← Nat.add_assoc]
  rw [hshift, nat_add_sq_af (k + k) (p - k)]
  have hkk : (k + k) * (k + k) = 4 * (k * k) := by
    rw [← nat_two_mul_af k, nat_mul_four_swap_af 2 k 2 k]
  have hcross : 2 * ((k + k) * (p - k)) = 4 * (k * (p - k)) := by
    rw [← nat_two_mul_af k, nat_mul_assoc_af 2 k (p - k), ← nat_mul_assoc_af 2 2 (k * (p - k))]
  have h4 : 4 * ((k + (p - k)) * k) = 4 * (k * k) + 4 * (k * (p - k)) := by
    rw [nat_add_mul_af k (p - k) k, Nat.mul_add, Nat.mul_comm (p - k) k]
  rw [hkk, hcross, h4, nat_add_sub_cancel_left_af k (p - k)]

theorem nat_mul_le_mul_left_af (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero =>
      rw [Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
  | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_right ih a) (Nat.add_le_add_left h (k * b))

theorem nat_lt_or_ge_af (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.zero_lt_succ b)
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_lt_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_mul_lt_mul_left_af {q a b : Nat} (hq : 0 < q) (hab : a < b) : q * a < q * b := by
  cases q with
  | zero => exact False.elim (Nat.lt_irrefl 0 hq)
  | succ k =>
      have h1 : k * a ≤ k * b := nat_mul_le_mul_left_af k (Nat.le_of_lt hab)
      rw [Nat.succ_mul, Nat.succ_mul]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 a) (Nat.add_lt_add_left hab (k * b))

theorem nat_le_of_mul_le_mul_left_af {q a b : Nat} (hq : 0 < q) (h : q * a ≤ q * b) : a ≤ b := by
  cases nat_lt_or_ge_af b a with
  | inl hba =>
      have hlt : q * b < q * a := nat_mul_lt_mul_left_af hq hba
      exact False.elim (Nat.lt_irrefl (q * a) (Nat.lt_of_le_of_lt h hlt))
  | inr hab => exact hab

theorem variance_floor (p n : Nat) (h : p ≤ n) : 4 * p * (n - p) ≤ n * n := by
  have hn : p + (n - p) = n := nat_add_sub_of_le_af h
  cases nat_lt_or_ge_af p (n - p) with
  | inr hle =>
      have hc := variance_completion p (n - p) hle
      rw [hn] at hc
      have h4 : 4 * p * (n - p) = 4 * (p * (n - p)) := nat_mul_assoc_af 4 p (n - p)
      rw [← h4] at hc
      rw [hc]
      exact Nat.le_add_right _ _
  | inl hlt =>
      have hc := variance_completion (n - p) p (Nat.le_of_lt hlt)
      rw [Nat.add_comm (n - p) p, hn] at hc
      rw [Nat.mul_comm (n - p) p] at hc
      have h4 : 4 * p * (n - p) = 4 * (p * (n - p)) := nat_mul_assoc_af 4 p (n - p)
      rw [← h4] at hc
      rw [hc]
      exact Nat.le_add_right _ _

theorem succ_ne_zero_af (n : Nat) : n.succ ≠ 0 :=
  fun h => Nat.not_lt_zero n (h ▸ Nat.lt_succ_self n)

theorem no_bernoulli_matches_posterior (a b : Nat) (hb : 0 < b) (ha : a ≤ b)
    (h : 17 * (a * (b - a)) = 16 * (b * b)) : False := by
  have hfloor : 4 * a * (b - a) ≤ b * b := variance_floor a b ha
  have ht : 4 * a * (b - a) = 4 * (a * (b - a)) := nat_mul_assoc_af 4 a (b - a)
  have hmul : 17 * (4 * (a * (b - a))) ≤ 17 * (b * b) := by
    rw [← ht]
    exact nat_mul_le_mul_left_af 17 hfloor
  have h64 : 17 * (4 * (a * (b - a))) = 64 * (b * b) := by
    rw [← nat_mul_assoc_af 17 4 (a * (b - a)), show 17 * 4 = 4 * 17 from Nat.mul_comm 17 4,
        nat_mul_assoc_af 4 17 (a * (b - a)), h, ← nat_mul_assoc_af 4 16 (b * b)]
  have hle : 64 * (b * b) ≤ 17 * (b * b) := by
    rw [← h64]
    exact hmul
  have h17 : 17 < 64 := by
    rw [show 64 = 17 + 47 from rfl]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 46)
  have hpos : 0 < b * b := Nat.mul_pos hb hb
  have hlt : 17 * (b * b) < 64 * (b * b) := by
    rw [Nat.mul_comm 17 (b * b), Nat.mul_comm 64 (b * b)]
    exact nat_mul_lt_mul_left_af hpos h17
  exact Nat.lt_irrefl (64 * (b * b)) (Nat.lt_of_le_of_lt hle hlt)

theorem rot5_af (p q r s t : Nat) : p * q * r * s * t = t * r * s * p * q := by
  rw [Nat.mul_comm (p * q * r * s) t, ← nat_mul_assoc_af t ((p * q) * r) s,
      ← nat_mul_assoc_af t (p * q) r, ← nat_mul_assoc_af t p q,
      nat_mul_assoc_af ((t * p) * q) r s, nat_mul_assoc_af t p q,
      nat_mul_assoc_af t (p * q) (r * s), Nat.mul_comm (p * q) (r * s),
      ← nat_mul_assoc_af t (r * s) (p * q), ← nat_mul_assoc_af t r s,
      nat_mul_assoc_af ((t * r) * s) p q]

theorem add_regroup_af (A B C D : Nat) : A + B + (C + D) = A + (B + C) + D := by
  rw [← Nat.add_assoc (A + B) C D, ← Nat.add_assoc A B C]

theorem det_transport_add (a b c s2 β : Nat) :
    (a * β) * (c * (β + s2 * a)) + (b * b) * (β * (β + s2 * a))
      = (a * c) * (β * (β + s2 * a)) + (a * β) * (s2 * (b * b)) + (b * b) * (β * β) := by
  rw [Nat.mul_add c β (s2 * a), Nat.mul_add β β (s2 * a), Nat.mul_add (a * β),
      Nat.mul_add (b * b), Nat.mul_add (a * c)]
  have t1 : (a * β) * (c * β) = (a * c) * (β * β) := nat_mul_four_swap_af a β c β
  have t2 : (a * β) * (c * (s2 * a)) = (a * c) * (β * (s2 * a)) := by
    rw [← nat_mul_assoc_af c s2 a, ← nat_mul_assoc_af β s2 a,
        ← nat_mul_assoc_af (a * β) (c * s2) a, ← nat_mul_assoc_af (a * c) (β * s2) a,
        nat_mul_four_swap_af a β c s2]
  have t3 : (b * b) * (β * (s2 * a)) = (a * β) * (s2 * (b * b)) := by
    rw [← nat_mul_assoc_af β s2 a, ← nat_mul_assoc_af (b * b) (β * s2) a,
        ← nat_mul_assoc_af (b * b) β s2, rot5_af b b β s2 a,
        nat_mul_assoc_af ((a * β) * s2) b b, nat_mul_assoc_af (a * β) s2 (b * b)]
  rw [t1, t2, t3]
  rw [show (b * b) * (β * β) + (a * β) * (s2 * (b * b))
      = (a * β) * (s2 * (b * b)) + (b * b) * (β * β) from Nat.add_comm _ _]
  rw [← Nat.add_assoc ((a * c) * (β * β) + (a * c) * (β * (s2 * a)))
      ((a * β) * (s2 * (b * b))) ((b * b) * (β * β))]

theorem channel_det_expand (a c α2 σ2 : Nat) :
    (α2 * a + σ2) * (α2 * c + σ2)
      = (α2 * α2) * (a * c) + (α2 * σ2) * (a + c) + σ2 * σ2 := by
  rw [nat_add_mul_af, Nat.mul_add, Nat.mul_add]
  have h1 : (α2 * a) * (α2 * c) = (α2 * α2) * (a * c) := nat_mul_four_swap_af α2 a α2 c
  have h2 : (α2 * a) * σ2 = (α2 * σ2) * a := by
    rw [nat_mul_assoc_af α2 a σ2, Nat.mul_comm a σ2, ← nat_mul_assoc_af α2 σ2 a]
  have h3 : σ2 * (α2 * c) = (α2 * σ2) * c := by
    rw [Nat.mul_comm σ2 (α2 * c), nat_mul_assoc_af α2 c σ2, Nat.mul_comm c σ2,
        ← nat_mul_assoc_af α2 σ2 c]
  rw [h1, h2, h3, add_regroup_af, Nat.mul_add]

theorem nat_mul_three_mid_af (s p q : Nat) : (s * p) * q = (s * q) * p := by
  rw [nat_mul_assoc_af s p q, Nat.mul_comm p q, ← nat_mul_assoc_af s q p]

theorem posterior_monotone_step (s lam δ : Nat) :
    (s * lam) * (s + (lam + δ)) + (s * s) * δ = (s * (lam + δ)) * (s + lam) := by
  rw [Nat.mul_add (s * lam) s (lam + δ), Nat.mul_add (s * lam) lam δ]
  have hpush : s * (lam + δ) = s * lam + s * δ := Nat.mul_add s lam δ
  rw [hpush, nat_add_mul_af (s * lam) (s * δ) (s + lam), Nat.mul_add (s * lam) s lam,
      Nat.mul_add (s * δ) s lam]
  have h1 : (s * lam) * δ = (s * δ) * lam := nat_mul_three_mid_af s lam δ
  have h2 : (s * s) * δ = (s * δ) * s := nat_mul_three_mid_af s s δ
  rw [h1, h2]
  rw [← Nat.add_assoc ((s * lam) * s) ((s * lam) * lam) ((s * δ) * lam)]
  rw [Nat.add_assoc ((s * lam) * s + (s * lam) * lam) ((s * δ) * lam) ((s * δ) * s)]
  rw [Nat.add_comm ((s * δ) * lam) ((s * δ) * s)]

theorem nat_zero_mul_af (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, ih, Nat.add_zero]

theorem semigroup_square (m : Nat) : (1 + m) * (1 + m) = 1 + 2 * m + m * m := by
  rw [nat_add_sq_af, Nat.mul_one, Nat.one_mul]

theorem semigroup_collapses_iff (m : Nat) : (1 + m) * (1 + m) = 1 + 2 * m ↔ m = 0 := by
  constructor
  · intro h
    have hs := semigroup_square m
    rw [hs] at h
    rw [← Nat.add_zero (1 + 2 * m)] at h
    have hz : m * m = 0 := nat_add_left_cancel_af h
    cases (Nat.mul_eq_zero).mp hz with
    | inl hm => exact hm
    | inr hm => exact hm
  · intro hm
    rw [hm]

theorem fermi_ceiling (u : Nat) (hu : 1 ≤ u) :
    (1 + u) * (1 + u) = 4 * u + (u - 1) * (u - 1) := by
  cases u with
  | zero => exact False.elim (Nat.not_lt_zero 0 hu)
  | succ k =>
      have hsub : (k + 1) - 1 = k := by
        rw [Nat.add_comm k 1]
        exact nat_add_sub_cancel_left_af 1 k
      rw [hsub]
      have h1 : 1 + (k + 1) = k + 2 := by
        rw [← Nat.add_assoc, Nat.add_comm 1 k]
      rw [h1, nat_add_sq_af k 2]
      have hcross : 2 * (k * 2) = 4 * k := by
        rw [Nat.mul_comm k 2, ← nat_mul_assoc_af 2 2 k]
      rw [hcross]
      have h22 : 2 * 2 = 4 := rfl
      rw [h22, Nat.mul_add, Nat.mul_one]
      rw [Nat.add_assoc (k * k) (4 * k) 4, Nat.add_comm (k * k) (4 * k + 4)]

theorem fermi_ceiling_unique (u : Nat) (hu : 1 ≤ u)
    (h : (1 + u) * (1 + u) = 4 * u) : u = 1 := by
  have hc := fermi_ceiling u hu
  rw [h] at hc
  have hc1 : 4 * u + (u - 1) * (u - 1) = 4 * u := hc.symm
  have hz : (u - 1) * (u - 1) = 0 := by
    have hc2 : 4 * u + (u - 1) * (u - 1) = 4 * u + 0 := by
      rw [Nat.add_zero]
      exact hc1
    exact nat_add_left_cancel_af hc2
  cases (Nat.mul_eq_zero).mp hz with
  | inl hk =>
      have step : (u - 1) + 1 = 0 + 1 := congrArg (fun n => n + 1) hk
      rw [Nat.add_comm (u - 1) 1, nat_add_sub_of_le_af hu, Nat.zero_add] at step
      exact step
  | inr hk =>
      have step : (u - 1) + 1 = 0 + 1 := congrArg (fun n => n + 1) hk
      rw [Nat.add_comm (u - 1) 1, nat_add_sub_of_le_af hu, Nat.zero_add] at step
      exact step

theorem vp_pythagoras : 3 * 3 + 4 * 4 = 5 * 5 ∧ 5 * 5 + 12 * 12 = 13 * 13 :=
  ⟨rfl, rfl⟩

theorem cumulative_gain_rises : 169 * 9 < 25 * 144 := by
  rw [show 25 * 144 = 169 * 9 + 2079 from rfl]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos 2078)

theorem extra_read_falls : 34 * 169 < 313 * 25 := by
  rw [show 313 * 25 = 34 * 169 + 2079 from rfl]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos 2078)

theorem schedule_gaps_match : 25 * 144 - 169 * 9 = 313 * 25 - 34 * 169 := rfl

theorem resolvent_normalizes : (2 + 1) * 2 = 2 * 3 := rfl

theorem resolvent_square_gap : 4 * 2 ≠ 9 * 1 :=
  Nat.ne_of_lt (by
    rw [show 9 * 1 = 4 * 2 + 1 from rfl]
    exact Nat.lt_succ_self (4 * 2))

theorem chi_exponents_split : 3 * 3 * 3 ≠ 2 * 2 * 2 * 2 * 2 :=
  Nat.ne_of_lt (by
    rw [show 2 * 2 * 2 * 2 * 2 = 3 * 3 * 3 + 5 from rfl]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 4))

theorem tv_counts_split : (3 : Nat) ≠ 4 :=
  Nat.ne_of_lt (Nat.lt_succ_self 3)

theorem prior_det_cleared : 2 * 5 * 5 = 49 + 1 := rfl

theorem live_closed_form : 48 * 432 = 20736 ∧ 20736 + 25 * 432 + 25 * 49 = 32761 :=
  ⟨rfl, rfl⟩

theorem overshoot_cleared : 194 * 169 = 32761 + 25 ∧ 2 * 16393 = 32761 + 25 :=
  ⟨rfl, rfl⟩

theorem rotation_scales_norm (x : Nat) :
    (3 * x) * (3 * x) + (4 * x) * (4 * x) = (5 * x) * (5 * x) := by
  have h3 : (3 * x) * (3 * x) = (3 * 3) * (x * x) := nat_mul_four_swap_af 3 x 3 x
  have h4 : (4 * x) * (4 * x) = (4 * 4) * (x * x) := nat_mul_four_swap_af 4 x 4 x
  have h5 : (5 * x) * (5 * x) = (5 * 5) * (x * x) := nat_mul_four_swap_af 5 x 5 x
  rw [h3, h4, h5, ← nat_add_mul_af (3 * 3) (4 * 4) (x * x)]

theorem probe_gap_quarter : (2 * 1 - 1 * 1) * 4 = 2 * 2 ∧ 2 * 1 - 1 * 1 ≠ 0 := by
  refine ⟨rfl, ?_⟩
  have he : 2 * 1 - 1 * 1 = Nat.succ 0 := rfl
  rw [he]
  exact succ_ne_zero_af 0

theorem shipped_transverse_splits : (1 : Nat) ≠ 0 ∧ 1 ≠ 4 := by
  refine ⟨succ_ne_zero_af 0, ?_⟩
  exact Nat.ne_of_lt (by
    rw [show (4 : Nat) = 1 + 3 from rfl]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 2))

abbrev Sym2 := (Nat × Nat) × (Nat × Nat) × (Nat × Nat)

def qmul (a b : Nat × Nat) : Nat × Nat := (a.fst * b.fst, a.snd * b.snd)

def qadd (a b : Nat × Nat) : Nat × Nat :=
  (a.fst * b.snd + b.fst * a.snd, a.snd * b.snd)

def qsub (a b : Nat × Nat) : Nat × Nat :=
  (a.fst * b.snd - b.fst * a.snd, a.snd * b.snd)

def qdiv (a b : Nat × Nat) : Nat × Nat := (a.fst * b.snd, a.snd * b.fst)

def qadj (mij scale2 colI colJ pivot : Nat × Nat) : Nat × Nat :=
  qdiv (qsub (qmul mij pivot) (qmul scale2 (qmul colI colJ))) pivot

def bridgeScale : Nat × Nat := qdiv (5, 13) (3, 5)

def bridgeScale2 : Nat × Nat := qmul bridgeScale bridgeScale

def bridgeBeta : Nat × Nat := qsub (1, 1) bridgeScale2

theorem beta_from_scale : bridgeScale = (25, 39) ∧ bridgeBeta = (896, 1521) :=
  ⟨rfl, rfl⟩

def gramOf (prior : Sym2) : Sym2 :=
  let a2 := qmul (3, 5) (3, 5)
  let s2 := qmul (4, 5) (4, 5)
  (qadd (qmul a2 prior.fst) s2, qmul a2 prior.snd.fst, qadd (qmul a2 prior.snd.snd) s2)

def noiseSeed : Sym2 := (qmul (4, 5) (4, 5), (0, 1), qmul (4, 5) (4, 5))

def downdate (m : Sym2) (k : Nat) (scale2 noise : Nat × Nat) : (Nat × Nat) × Sym2 :=
  let a00 := m.fst
  let a01 := m.snd.fst
  let a11 := m.snd.snd
  let diag := if k = 0 then a00 else a11
  let pivot := qadd noise (qmul scale2 diag)
  let c0 := if k = 0 then a00 else a01
  let c1 := if k = 0 then a01 else a11
  (pivot, (qadj a00 scale2 c0 c0 pivot, qadj a01 scale2 c0 c1 pivot,
    qadj a11 scale2 c1 c1 pivot))

def scanGain (k0 k1 : Nat) (prior : Sym2) (stale : Bool) : Nat × Nat :=
  let c0 := gramOf prior
  let p1 := downdate c0 k0 bridgeScale2 bridgeBeta
  let q1 := downdate noiseSeed k0 bridgeScale2 bridgeBeta
  let src2 := if stale = true then c0 else p1.snd
  let p2 := downdate src2 k1 bridgeScale2 bridgeBeta
  let q2 := downdate q1.snd k1 bridgeScale2 bridgeBeta
  qmul (qdiv p1.fst q1.fst) (qdiv p2.fst q2.fst)

def auditedPrior : Sym2 := ((2, 1), (1, 5), (1, 1))

def diagonalPrior : Sym2 := ((2, 1), (0, 1), (1, 1))

theorem scan_live_01 :
    (scanGain 0 1 auditedPrior false).fst * 20736
      = (scanGain 0 1 auditedPrior false).snd * 32761 := rfl

theorem scan_live_10 :
    (scanGain 1 0 auditedPrior false).fst * 20736
      = (scanGain 1 0 auditedPrior false).snd * 32761 := rfl

theorem scan_orders_agree :
    (scanGain 0 1 auditedPrior false).fst * (scanGain 1 0 auditedPrior false).snd
      = (scanGain 0 1 auditedPrior false).snd * (scanGain 1 0 auditedPrior false).fst := rfl

theorem scan_frozen_both :
    (scanGain 0 1 auditedPrior true).fst * 10368
        = (scanGain 0 1 auditedPrior true).snd * 16393 ∧
      (scanGain 1 0 auditedPrior true).fst * 10368
        = (scanGain 1 0 auditedPrior true).snd * 16393 :=
  ⟨rfl, rfl⟩

theorem scan_diagonal_both :
    (scanGain 0 1 diagonalPrior false).fst * 10368
        = (scanGain 0 1 diagonalPrior false).snd * 16393 ∧
      (scanGain 1 0 diagonalPrior false).fst * 10368
        = (scanGain 1 0 diagonalPrior false).snd * 16393 :=
  ⟨rfl, rfl⟩



def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | Nat.succ m, Nat.succ n => natEq m n
  | _, _ => false

def intEq : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => natEq m n
  | Int.negSucc m, Int.negSucc n => natEq m n
  | _, _ => false

structure M where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  coef : Int

def natLt : Nat → Nat → Bool
  | 0, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ _, 0 => false
  | Nat.succ x, Nat.succ y => natLt x y

def expEq (x y : M) : Bool :=
  natEq x.a y.a && natEq x.b y.b && natEq x.c y.c && natEq x.d y.d &&
    natEq x.e y.e && natEq x.f y.f

def expLt (x y : M) : Bool :=
  if natLt x.a y.a then true
  else if natLt y.a x.a then false
  else if natLt x.b y.b then true
  else if natLt y.b x.b then false
  else if natLt x.c y.c then true
  else if natLt y.c x.c then false
  else if natLt x.d y.d then true
  else if natLt y.d x.d then false
  else if natLt x.e y.e then true
  else if natLt y.e x.e then false
  else natLt x.f y.f

def insert (t : M) : List M → List M
  | [] => if intEq t.coef 0 then [] else [t]
  | h :: hs =>
      if expEq t h then
        let c := t.coef + h.coef
        if intEq c 0 then hs else {h with coef := c} :: hs
      else if expLt t h then
        if intEq t.coef 0 then h :: hs else t :: h :: hs
      else
        h :: insert t hs

def addP (p q : List M) : List M :=
  List.foldl (fun acc t => insert t acc) q p

def mulM (x y : M) : M where
  a := x.a + y.a
  b := x.b + y.b
  c := x.c + y.c
  d := x.d + y.d
  e := x.e + y.e
  f := x.f + y.f
  coef := x.coef * y.coef

def mulP (p q : List M) : List M :=
  List.foldl (fun acc t => List.foldl (fun acc2 s => insert (mulM t s) acc2) acc q) [] p

def scaleP (k : Int) (p : List M) : List M :=
  if intEq k 0 then []
  else List.foldl (fun acc t => insert {t with coef := k * t.coef} acc) [] p

def isZeroP : List M → Bool
  | [] => true
  | _ => false

structure R where
  num : List M
  den : List M

def oneM : M := ⟨0, 0, 0, 0, 0, 0, 1⟩

def rConst (k : Int) : R :=
  if intEq k 0 then ⟨[], [oneM]⟩ else ⟨[{oneM with coef := k}], [oneM]⟩

def rVar : Nat → R
  | 0 => ⟨[{oneM with a := 1}], [oneM]⟩
  | 1 => ⟨[{oneM with b := 1}], [oneM]⟩
  | 2 => ⟨[{oneM with c := 1}], [oneM]⟩
  | 3 => ⟨[{oneM with d := 1}], [oneM]⟩
  | 4 => ⟨[{oneM with e := 1}], [oneM]⟩
  | _ => ⟨[{oneM with f := 1}], [oneM]⟩

def rAdd (x y : R) : R :=
  ⟨addP (mulP x.num y.den) (mulP y.num x.den), mulP x.den y.den⟩

def rMul (x y : R) : R := ⟨mulP x.num y.num, mulP x.den y.den⟩

def rNeg (x : R) : R := ⟨scaleP (-1) x.num, x.den⟩

def rSub (x y : R) : R := rAdd x (rNeg y)

def rDiv (x y : R) : R := ⟨mulP x.num y.den, mulP x.den y.num⟩

def crossZero (x y : R) : Bool :=
  isZeroP (addP (mulP x.num y.den) (scaleP (-1) (mulP y.num x.den)))

def expAt (t : M) : Nat → Nat
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c
  | 3 => t.d
  | 4 => t.e
  | _ => t.f

def drop2 (t : M) : Nat → M
  | 0 => {t with a := t.a - 2}
  | 1 => {t with b := t.b - 2}
  | 2 => {t with c := t.c - 2}
  | 3 => {t with d := t.d - 2}
  | 4 => {t with e := t.e - 2}
  | _ => {t with f := t.f - 2}

def bump (t : M) : Nat → M
  | 0 => {t with a := t.a + 2}
  | 1 => {t with b := t.b + 2}
  | 2 => {t with c := t.c + 2}
  | 3 => {t with d := t.d + 2}
  | 4 => {t with e := t.e + 2}
  | _ => {t with f := t.f + 2}

def high (u : Nat) : List M → Bool
  | [] => false
  | t :: ts => if natLt 1 (expAt t u) then true else high u ts

def reduceStep (u v : Nat) (p : List M) : List M :=
  List.foldl (fun acc t =>
    if natLt 1 (expAt t u) then
      let base := drop2 t u
      insert {bump base v with coef := - base.coef} (insert base acc)
    else insert t acc) [] p

def reduceN : Nat → Nat → Nat → List M → List M
  | 0, _, _, p => p
  | Nat.succ n, u, v, p =>
      if high u p then reduceN n u v (reduceStep u v p) else p

def gramA : R := rVar 0
def gramB : R := rVar 1
def gramC : R := rVar 2
def link1 : R := rVar 3
def link2 : R := rVar 4
def s1sq : R := rSub (rConst 1) (rMul link1 link1)
def s2sq : R := rSub (rConst 1) (rMul link2 link2)
def bigA : R := rAdd (rMul (rMul link1 link1) gramA) s1sq
def bigB : R := rAdd (rMul (rMul link1 link1) gramB) s1sq
def bigG : R := rMul (rMul link1 link1) gramC
def scale2 : R := rDiv (rMul link2 link2) (rMul link1 link1)
def beta : R := rDiv (rSub (rMul link1 link1) (rMul link2 link2)) (rMul link1 link1)
def left00 : R := rAdd beta (rMul scale2 bigA)
def right00 : R := rAdd s2sq (rMul (rMul link2 link2) gramA)
def left11 : R := rAdd beta (rMul scale2 bigB)
def right11 : R := rAdd s2sq (rMul (rMul link2 link2) gramB)
def left01 : R := rMul scale2 bigG
def right01 : R := rMul (rMul link2 link2) gramC
def detW : R := rSub (rMul right00 right11) (rMul right01 right01)
def q : R := rAdd beta (rMul scale2 s1sq)
def noiseOff : R :=
  rSub (rConst 0) (rDiv (rMul scale2 (rMul (rConst 0) (rConst 0))) q)
def noiseAfter11 : R :=
  rSub s1sq (rDiv (rMul scale2 (rMul (rConst 0) (rConst 0))) q)
def q2 : R := rAdd beta (rMul scale2 noiseAfter11)
def p0 : R := left00
def pFirst1 : R := left11
def schur11 : R := rSub bigB (rDiv (rMul scale2 (rMul bigG bigG)) p0)
def p1 : R := rAdd beta (rMul scale2 schur11)
def schur00 : R := rSub bigA (rDiv (rMul scale2 (rMul bigG bigG)) pFirst1)
def pSecond0 : R := rAdd beta (rMul scale2 schur00)
def liveNum01 : R := rMul p0 p1
def liveNum10 : R := rMul pFirst1 pSecond0
def frozenNum : R := rMul p0 pFirst1
def qSq : R := rMul q q
def rho : R := rDiv (rMul link2 link2) s2sq
def rhoSqC : R := rMul (rMul rho rho) (rMul gramC gramC)
def rawGap : R :=
  rDiv (rMul (rMul scale2 scale2) (rMul bigG bigG)) (rMul s2sq s2sq)
def frozenGain : R := rDiv frozenNum qSq
def liveGain01 : R := rDiv liveNum01 qSq
def liveGain10 : R := rDiv liveNum10 qSq
def gap01 : R := rSub frozenGain liveGain01
def gap10 : R := rSub frozenGain liveGain10
def frozenForm : R :=
  rMul (rAdd (rConst 1) (rMul rho gramA)) (rAdd (rConst 1) (rMul rho gramB))
def liveForm : R := rSub frozenForm rhoSqC
def zeroCoupling : R := rMul (rMul link1 link1) (rConst 0)
def schur11Zero : R := rSub bigB (rDiv (rMul scale2 (rMul zeroCoupling zeroCoupling)) p0)
def p1Zero : R := rAdd beta (rMul scale2 schur11Zero)
def gapZero : R := rSub frozenGain (rDiv (rMul p0 p1Zero) qSq)

def rhoSqCMonomial : Bool :=
  match rhoSqC.num with
  | [t] =>
      intEq t.coef 1 && natEq t.a 0 && natEq t.b 0 && natEq t.c 2 &&
        natEq t.d 0 && natEq t.e 4 && natEq t.f 0
  | _ => false

def bridgeOk : Bool :=
  crossZero left00 right00 && crossZero left11 right11 && crossZero left01 right01

def conditionalOk : Bool :=
  crossZero q s2sq && crossZero q2 s2sq && crossZero noiseOff (rConst 0) &&
    crossZero noiseAfter11 s1sq

def liveOk : Bool :=
  crossZero liveNum01 detW && crossZero liveNum10 detW &&
    crossZero liveGain01 liveForm && crossZero liveGain10 liveForm &&
    crossZero liveGain01 liveGain10

def freezeOk : Bool :=
  crossZero frozenGain frozenForm &&
    crossZero gap01 rhoSqC && crossZero gap10 rhoSqC &&
    crossZero gap01 rawGap && crossZero gap10 rawGap &&
    crossZero gapZero (rConst 0) && rhoSqCMonomial

def polyZeroU (p : List M) : Bool := isZeroP (reduceN 6 0 1 p)

def o2Family (reflection : Bool) : Bool :=
  let u := rVar 0
  let v := rVar 1
  let pa := rVar 2
  let pb := rVar 3
  let pc := rVar 4
  let pr := rVar 5
  let r00 := u
  let r01 := if reflection then v else rNeg v
  let r10 := v
  let r11 := if reflection then rNeg u else u
  let rp00 := rAdd (rMul r00 pa) (rMul r01 pc)
  let rp01 := rAdd (rMul r00 pc) (rMul r01 pb)
  let rp10 := rAdd (rMul r10 pa) (rMul r11 pc)
  let rp11 := rAdd (rMul r10 pc) (rMul r11 pb)
  let moved00 := rAdd (rMul rp00 r00) (rMul rp01 r01)
  let moved01 := rAdd (rMul rp00 r10) (rMul rp01 r11)
  let moved10 := rAdd (rMul rp10 r00) (rMul rp11 r01)
  let moved11 := rAdd (rMul rp10 r10) (rMul rp11 r11)
  let one := rConst 1
  let colDot := rAdd (rMul r00 r01) (rMul r10 r11)
  let norm0 := rSub (rAdd (rMul r00 r00) (rMul r10 r10)) one
  let norm1 := rSub (rAdd (rMul r01 r01) (rMul r11 r11)) one
  let detI := rSub (rMul (rAdd one (rMul pr moved00)) (rAdd one (rMul pr moved11)))
      (rMul (rMul pr moved01) (rMul pr moved10))
  let detB := rSub (rMul (rAdd one (rMul pr pa)) (rAdd one (rMul pr pb)))
      (rMul (rMul pr pc) (rMul pr pc))
  let shift := rSub moved00 pa
  let quad := rMul (rMul (rSub pb pa) v) v
  let uvTerm := rMul (rMul (rMul (rConst 2) pc) u) v
  let predicted := if reflection then rAdd quad uvTerm else rSub quad uvTerm
  polyZeroU colDot.num && polyZeroU norm0.num && polyZeroU norm1.num &&
    polyZeroU (rSub detI detB).num && polyZeroU (rSub shift predicted).num &&
    Bool.not (polyZeroU predicted.num)

def pivotFiniteOk : Bool :=
  let h00 := rVar 0
  let h01 := rVar 1
  let h11 := rVar 2
  let one := rConst 1
  let after11 := rSub h11 (rDiv (rMul one (rMul h01 h01)) h00)
  let prod2 := rMul h00 after11
  let det2 := rSub (rMul h00 h11) (rMul h01 h01)
  let g00 := rVar 0
  let g01 := rVar 1
  let g02 := rVar 2
  let g11 := rVar 3
  let g12 := rVar 4
  let g22 := rVar 5
  let b11 := rSub g11 (rDiv (rMul g01 g01) g00)
  let b12 := rSub g12 (rDiv (rMul g01 g02) g00)
  let b22 := rSub g22 (rDiv (rMul g02 g02) g00)
  let c22 := rSub b22 (rDiv (rMul b12 b12) b11)
  let prod3 := rMul (rMul g00 b11) c22
  let det3 :=
    rAdd
      (rSub (rMul g00 (rSub (rMul g11 g22) (rMul g12 g12)))
        (rMul g01 (rSub (rMul g01 g22) (rMul g12 g02))))
      (rMul g02 (rSub (rMul g01 g12) (rMul g11 g02)))
  crossZero prod2 det2 && crossZero prod3 det3

def hadamardOk : Bool :=
  let g00 := rVar 0
  let g01 := rVar 1
  let g02 := rVar 2
  let g11 := rVar 3
  let g12 := rVar 4
  let g22 := rVar 5
  let det3 :=
    rAdd
      (rSub (rMul g00 (rSub (rMul g11 g22) (rMul g12 g12)))
        (rMul g01 (rSub (rMul g01 g22) (rMul g12 g02))))
      (rMul g02 (rSub (rMul g01 g12) (rMul g11 g02)))
  let minor := rSub (rMul (rMul (rMul g00 g00) g11) g22) (rMul g00 det3)
  let cross := rSub (rMul g00 g12) (rMul g01 g02)
  let rhs :=
    rAdd
      (rAdd
        (rAdd (rMul cross cross)
          (rMul (rMul g01 g01) (rSub (rMul g00 g22) (rMul g02 g02))))
        (rMul (rMul g02 g02) (rSub (rMul g00 g11) (rMul g01 g01))))
      (rMul (rMul (rMul g01 g01) g02) g02)
  crossZero minor rhs

theorem bridge_cancels : bridgeOk = true := rfl

theorem conditional_pivots_match_noise : conditionalOk = true := rfl

theorem live_pivot_products : liveOk = true := rfl

theorem freeze_scan_excess : freezeOk = true := rfl

theorem o2_families : o2Family false && o2Family true = true := rfl

theorem pivot_products_finite : pivotFiniteOk = true := rfl

theorem hadamard_n3_sos : hadamardOk = true := rfl

theorem excess_monomial_zero_iff (c a2 : Nat) (ha : a2 ≠ 0) :
    ((c * c) * (a2 * a2)) * (a2 * a2) = 0 ↔ c = 0 := by
  constructor
  · intro h
    cases (Nat.mul_eq_zero).mp h with
    | inl h1 =>
        cases (Nat.mul_eq_zero).mp h1 with
        | inl h2 =>
            cases (Nat.mul_eq_zero).mp h2 with
            | inl hz => exact hz
            | inr hz => exact hz
        | inr h2 =>
            cases (Nat.mul_eq_zero).mp h2 with
            | inl hz => exact False.elim (ha hz)
            | inr hz => exact False.elim (ha hz)
    | inr h1 =>
        cases (Nat.mul_eq_zero).mp h1 with
        | inl hz => exact False.elim (ha hz)
        | inr hz => exact False.elim (ha hz)
  · intro hz
    rw [hz, nat_zero_mul_af (a2 * a2)]
    exact nat_zero_mul_af (a2 * a2)
