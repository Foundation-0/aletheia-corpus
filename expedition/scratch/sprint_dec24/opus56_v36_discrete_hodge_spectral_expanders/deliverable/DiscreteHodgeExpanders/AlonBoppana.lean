import DiscreteHodgeExpanders.Regular

/-!
# Lower bounds on the second eigenvalue of regular graphs

The norm bound `q` on mean-zero vectors plays the role of `λ²`. Applying it to
`Aᵏ (δ_v - 1/n)` gives a family of inequalities between closed-walk counts.
The cases `k = 0` and `k = 1` give explicit bounds in `(n, d)`.
-/

namespace DiscreteHodgeExpanders

variable {n : Nat}

theorem rat_pow_add (a : Rat) (j : Nat) : ∀ k, a ^ (j + k) = a ^ j * a ^ k
  | 0 => by rw [Nat.add_zero, Rat.pow_zero]; grind
  | k + 1 => by rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, rat_pow_add a j k]; grind

/-- Iterated matrix action. -/
def mpow (S : Mat n n) : Nat → Vec n → Vec n
  | 0, x => x
  | k + 1, x => mv S (mpow S k x)

theorem mpow_shift (S : Mat n n) (x : Vec n) : ∀ k, mpow S k (mv S x) = mv S (mpow S k x)
  | 0 => rfl
  | k + 1 => by simp only [mpow, mpow_shift S x k]

theorem mpow_sub (S : Mat n n) (x y : Vec n) : ∀ k, mpow S k (x - y) = mpow S k x - mpow S k y
  | 0 => rfl
  | k + 1 => by simp only [mpow, mpow_sub S x y k, mv_sub]

theorem mpow_smul (S : Mat n n) (c : Rat) (x : Vec n) : ∀ k, mpow S k (c * x) = c * mpow S k x
  | 0 => rfl
  | k + 1 => by simp only [mpow, mpow_smul S c x k, mv_smul]

theorem mpow_adj {S : Mat n n} (hs : Symm S) (x : Vec n) : ∀ (j k : Nat) (y : Vec n),
    ip (mpow S j x) (mpow S k y) = ip x (mpow S (j + k) y)
  | 0, k, y => by rw [Nat.zero_add]; rfl
  | j + 1, k, y => by
    have e : j + 1 + k = j + (k + 1) := by omega
    rw [e]
    exact (ip_mv_symm hs _ _).trans (mpow_adj hs x j (k + 1) y)

theorem mpow_mean0 {S : Mat n n} (hi : Preserves S) {x : Vec n} (hx : Mean0 x) :
    ∀ k, Mean0 (mpow S k x)
  | 0 => hx
  | k + 1 => hi _ (mpow_mean0 hi hx k)

namespace Graph
variable (G : Graph n)

/-- Number of walks of length `k` from `u` to `v`. -/
def walks : Nat → Fin n → Fin n → Nat
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => nsum (fun w => if G.adj u w then walks k w v else 0)

theorem walks_cast (v : Fin n) : ∀ (k : Nat) (u : Fin n),
    (G.walks k u v : Rat) = mpow G.A k (delta v) u
  | 0, u => by
    unfold walks mpow delta
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  | k + 1, u => by
    unfold walks; rw [nsum_cast]
    refine fsum_congr (fun w => ?_)
    rw [← walks_cast v k w]
    unfold A; cases G.adj u w <;> simp <;> grind

theorem walks_ip (k : Nat) (u v : Fin n) :
    ip (delta u) (mpow G.A k (delta v)) = (G.walks k u v : Rat) := by
  rw [ip_delta, walks_cast]

theorem mpow_one {d : Nat} (h : G.Regular d) :
    ∀ k, mpow G.A k one = ((d : Rat) ^ k) * one
  | 0 => by funext u; rw [Rat.pow_zero, smul_apply]; simp only [mpow]; grind
  | k + 1 => by
    simp only [mpow]; rw [mpow_one h k, mv_smul, G.A_one h, Rat.pow_succ]
    funext u; simp only [smul_apply]; grind

/-- Total number of walks of length `k` that end at `v`. -/
theorem walks_total {d : Nat} (h : G.Regular d) (k : Nat) (v : Fin n) :
    ip one (mpow G.A k (delta v)) = (d : Rat) ^ k := by
  have h1 := mpow_adj G.symm_A one k 0 (delta v)
  rw [Nat.add_zero, G.mpow_one h, ip_smul_left] at h1
  rw [← h1]
  show (d : Rat) ^ k * ip one (delta v) = _
  rw [ip_comm, ip_delta]; unfold one; grind

/-- Exact norm of the `k`-step test vector. -/
theorem test_norm (hn : 0 < n) {d : Nat} (h : G.Regular d) (k : Nat) (v : Fin n) :
    (n : Rat) * ip (mpow G.A k (delta v - (1 / (n : Rat)) * one))
        (mpow G.A k (delta v - (1 / (n : Rat)) * one))
      = (n : Rat) * (G.walks (k + k) v v : Rat) - (d : Rat) ^ k * (d : Rat) ^ k := by
  have h0 : (1 / (n : Rat)) * (n : Rat) = 1 :=
    Rat.div_mul_cancel (by have := cast_pos hn; grind)
  rw [mpow_sub, mpow_smul, G.mpow_one h]
  simp only [ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
    ip_comm (mpow G.A k (delta v)) one, G.walks_total h, ip_one_one, mpow_adj G.symm_A, walks_ip]
  generalize 1 / (n : Rat) = r at *
  have : (n : Rat) = (n : Rat) * (r * (n : Rat)) := by rw [h0]; grind
  grind

/-- Closed-walk moment inequality for every vertex and every length. -/
theorem moment_inequality (hn : 0 < n) {d : Nat} (h : G.Regular d) {q : Rat}
    (hq : NormBound G.A q) (k : Nat) (v : Fin n) :
    (n : Rat) * (G.walks (2 * k + 2) v v : Rat) - (d : Rat) ^ (2 * k + 2)
      ≤ q * ((n : Rat) * (G.walks (2 * k) v v : Rat) - (d : Rat) ^ (2 * k)) := by
  have hm : Mean0 (delta v - (1 / (n : Rat)) * one) := by
    unfold Mean0
    rw [ip_sub_right, ip_smul_right, ip_one_one, ip_comm, ip_delta,
      Rat.div_mul_cancel (by have := cast_pos hn; grind)]
    unfold one; grind
  have h1 := hq _ (mpow_mean0 (G.preserves_A h) hm k)
  have h2 := G.test_norm hn h k v
  have h3 := G.test_norm hn h (k + 1) v
  have e1 : k + 1 + (k + 1) = 2 * k + 2 := by omega
  have e2 : k + k = 2 * k := by omega
  rw [e2, ← rat_pow_add, e2] at h2
  rw [e1, ← rat_pow_add, e1] at h3
  have h4 := mul_le_left (a := (n : Rat)) (Rat.natCast_nonneg) h1
  simp only [mpow] at h3
  rw [← h3, ← h2]; grind

theorem walks_two_self {d : Nat} (h : G.Regular d) (v : Fin n) : G.walks 2 v v = d := by
  apply Rat.natCast_inj.mp
  rw [← G.deg_eq h v]
  unfold walks; rw [nsum_cast]
  refine fsum_congr (fun w => ?_)
  have : (G.walks 1 w v : Rat) = G.A w v := by
    rw [walks_cast]
    show fsum (fun j => G.A w j * delta v j) = _
    exact fsum_delta_right v (fun j => G.A w j)
  cases e : G.adj v w
  · simp [A, e]
  · simp only [ite_true]; rw [this]; unfold A; rw [G.symm w v, e]

/-- Four-step closed walks: at least `2 d² - d` at every vertex. -/
theorem walks_four_lower {d : Nat} (h : G.Regular d) (v : Fin n) :
    2 * ((d : Rat) * (d : Rat)) - (d : Rat) ≤ (G.walks 4 v v : Rat) := by
  have e : (G.walks 4 v v : Rat)
      = fsum (fun w => (G.walks 2 w v : Rat) * (G.walks 2 w v : Rat)) := by
    rw [← walks_ip, ← mpow_adj G.symm_A (delta v) 2 2 (delta v)]
    exact fsum_congr (fun w => by rw [walks_cast])
  have t : fsum (fun w => (G.walks 2 w v : Rat)) = (d : Rat) * (d : Rat) := by
    have := G.walks_total h 2 v
    rw [ip_one] at this
    rw [fsum_congr (fun w => G.walks_cast v 2 w), this, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]
    grind
  have hle : fsum (fun w => (G.walks 2 w v : Rat)
        + delta v w * ((d : Rat) * (d : Rat) - (d : Rat)))
      ≤ fsum (fun w => (G.walks 2 w v : Rat) * (G.walks 2 w v : Rat)) := by
    refine fsum_le (fun w => ?_)
    by_cases hw : v = w
    · subst hw; rw [G.walks_two_self h, delta_self]; grind
    · rw [delta_ne hw]
      have hN : G.walks 2 w v ≤ G.walks 2 w v * G.walks 2 w v := by
        cases G.walks 2 w v with
        | zero => simp
        | succ m => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      have := cast_le hN
      rw [Rat.natCast_mul] at this
      grind
  rw [fsum_add, t, fsum_delta v (fun _ => (d : Rat) * (d : Rat) - (d : Rat))] at hle
  rw [e]; grind

/-- Radius-one bound: `d (n - d) ≤ λ² (n - 1)` for every `d`-regular graph. -/
theorem variance_bound (hn : 0 < n) {d : Nat} (h : G.Regular d) {q : Rat}
    (hq : NormBound G.A q) : (d : Rat) * ((n : Rat) - (d : Rat)) ≤ q * ((n : Rat) - 1) := by
  have h1 := G.moment_inequality hn h hq 0 ⟨0, hn⟩
  rw [Nat.mul_zero, Nat.zero_add, G.walks_two_self h, Rat.pow_zero, Rat.pow_succ, Rat.pow_succ,
    Rat.pow_zero] at h1
  have : (G.walks 0 ⟨0, hn⟩ ⟨0, hn⟩ : Rat) = 1 := by unfold walks; simp
  rw [this] at h1; grind

/-- Radius-one bound as a quotient. -/
theorem variance_bound_div (hn : 1 < n) {d : Nat} (h : G.Regular d) {q : Rat}
    (hq : NormBound G.A q) :
    (d : Rat) * ((n : Rat) - (d : Rat)) / ((n : Rat) - 1) ≤ q := by
  have h1 := G.variance_bound (by omega) h hq
  have hp : (1 : Rat) < (n : Rat) := by
    have := Rat.natCast_lt_natCast.mpr hn; simpa using this
  have e : (d : Rat) * ((n : Rat) - (d : Rat)) / ((n : Rat) - 1) * ((n : Rat) - 1)
      = (d : Rat) * ((n : Rat) - (d : Rat)) := Rat.div_mul_cancel (by grind)
  exact le_of_mul (a := (n : Rat) - 1) (by grind) (by grind)

/-- Radius-two bound: `n (2 d - 1) - d³ ≤ λ² (n - d)` for every `d`-regular graph
with `d ≥ 1`. -/
theorem radius_two_bound (hn : 0 < n) {d : Nat} (hd : 0 < d) (h : G.Regular d) {q : Rat}
    (hq : NormBound G.A q) :
    (n : Rat) * (2 * (d : Rat) - 1) - (d : Rat) * (d : Rat) * (d : Rat)
      ≤ q * ((n : Rat) - (d : Rat)) := by
  have h1 := G.moment_inequality hn h hq 1 ⟨0, hn⟩
  have h2 := mul_le_left (a := (n : Rat)) Rat.natCast_nonneg (G.walks_four_lower h ⟨0, hn⟩)
  have e2 : (d : Rat) ^ (2 * 1) = (d : Rat) * (d : Rat) := by
    show (d : Rat) ^ 2 = _
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
  have e4 : (d : Rat) ^ (2 * 1 + 2) = (d : Rat) * (d : Rat) * ((d : Rat) * (d : Rat)) := by
    rw [rat_pow_add, e2]
  rw [e4, e2] at h1
  have w2 : G.walks (2 * 1) ⟨0, hn⟩ ⟨0, hn⟩ = d := G.walks_two_self h _
  rw [w2] at h1
  have h3 : (G.walks (2 * 1 + 2) ⟨0, hn⟩ ⟨0, hn⟩ : Rat) = (G.walks 4 ⟨0, hn⟩ ⟨0, hn⟩ : Rat) := rfl
  rw [h3] at h1
  exact le_of_mul (cast_pos hd) (by grind)

/-- Moment inequality for the difference of two point masses. -/
theorem pair_inequality {d : Nat} (h : G.Regular d) {q : Rat} (hq : NormBound G.A q)
    (k : Nat) (u v : Fin n) :
    (G.walks (2 * k + 2) u u : Rat) + (G.walks (2 * k + 2) v v : Rat)
        - 2 * (G.walks (2 * k + 2) u v : Rat)
      ≤ q * ((G.walks (2 * k) u u : Rat) + (G.walks (2 * k) v v : Rat)
        - 2 * (G.walks (2 * k) u v : Rat)) := by
  have hm : Mean0 (delta u - delta v : Vec n) := by
    unfold Mean0; rw [ip_sub_right, ip_comm, ip_delta, ip_comm, ip_delta]; unfold one; grind
  have key : ∀ j, ip (mpow G.A j (delta u - delta v)) (mpow G.A j (delta u - delta v))
      = (G.walks (2 * j) u u : Rat) + (G.walks (2 * j) v v : Rat)
        - 2 * (G.walks (2 * j) u v : Rat) := by
    intro j
    have e : j + j = 2 * j := by omega
    rw [mpow_sub]
    simp only [ip_sub_left, ip_sub_right,
      ip_comm (mpow G.A j (delta v)) (mpow G.A j (delta u)), mpow_adj G.symm_A, walks_ip, e]
    grind
  have h1 := hq _ (mpow_mean0 (G.preserves_A h) hm k)
  have h2 := key (k + 1)
  simp only [mpow] at h2
  rw [h2, key k] at h1
  exact h1

/-- Two distinct vertices without a common neighbour force `λ² ≥ d`. -/
theorem far_pair_one {d : Nat} (h : G.Regular d) {q : Rat} (hq : NormBound G.A q)
    {u v : Fin n} (huv : u ≠ v) (h2 : G.walks 2 u v = 0) : (d : Rat) ≤ q := by
  have h1 := G.pair_inequality h hq 0 u v
  have w0 : ∀ w : Fin n, (G.walks (2 * 0) w w : Rat) = 1 := fun w => by
    show ((if w = w then 1 else 0 : Nat) : Rat) = 1; simp
  have w1 : (G.walks (2 * 0) u v : Rat) = 0 := by
    show ((if u = v then 1 else 0 : Nat) : Rat) = 0; simp [huv]
  have w2 : ∀ w : Fin n, (G.walks (2 * 0 + 2) w w : Rat) = (d : Rat) :=
    fun w => congrArg _ (G.walks_two_self h w)
  have w3 : (G.walks (2 * 0 + 2) u v : Rat) = 0 := by
    show (G.walks 2 u v : Rat) = 0; rw [h2]; rfl
  rw [w0, w0, w1, w2, w2, w3] at h1
  grind

/-- Two vertices joined by no walk of length two or four force `λ² ≥ 2 d - 1`. Vertices at
distance five or more satisfy the hypothesis. The bound has no dependence on `n`. -/
theorem far_pair_two {d : Nat} (hd : 0 < d) (h : G.Regular d) {q : Rat} (hq : NormBound G.A q)
    {u v : Fin n} (h2 : G.walks 2 u v = 0) (h4 : G.walks 4 u v = 0) :
    2 * (d : Rat) - 1 ≤ q := by
  have h1 := G.pair_inequality h hq 1 u v
  have w2 : ∀ w : Fin n, (G.walks (2 * 1) w w : Rat) = (d : Rat) :=
    fun w => congrArg _ (G.walks_two_self h w)
  have w3 : (G.walks (2 * 1) u v : Rat) = 0 := by
    show (G.walks 2 u v : Rat) = 0; rw [h2]; rfl
  have w4 : (G.walks (2 * 1 + 2) u v : Rat) = 0 := by
    show (G.walks 4 u v : Rat) = 0; rw [h4]; rfl
  have hu : _ ≤ (G.walks (2 * 1 + 2) u u : Rat) := G.walks_four_lower h u
  have hv : _ ≤ (G.walks (2 * 1 + 2) v v : Rat) := G.walks_four_lower h v
  rw [w2, w2, w3, w4] at h1
  exact le_of_mul (cast_pos hd) (by grind)

/-- Strict Ramanujan property: every eigenvalue away from the constants satisfies
`λ² ≤ 4 (d - 1)`. -/
def Ramanujan (d : Nat) : Prop := G.Regular d ∧ NormBound G.A (4 * ((d : Rat) - 1))

end Graph
end DiscreteHodgeExpanders
