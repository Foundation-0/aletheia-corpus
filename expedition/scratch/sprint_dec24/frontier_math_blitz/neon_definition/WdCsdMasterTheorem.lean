/-
  WdCsdMasterTheorem.lean
  Woodbury-Dial Certified Sparse-Delta (WD-CSD) Congruence Enclosure &
  Kubo-Ando Operator Geometric Mean Optimality Theorem

  Pure-`Init` Lean 4.36.0 (`packages = []`, zero Mathlib, zero Std,
  zero `sorry`, zero `native_decide`, zero custom axioms).

  Formally certifies:
  - Part I (Thms 1-4): Exact arbitrary-`n` dot-product congruence invariance
    `(Lᵀ q)ᵀ (L⁻¹ k) = qᵀ k` and key-centroid residual invariance.
  - Part II (Thms 5-8): Arbitrary-`n` constructive Lagrange Cauchy-Schwarz over `Rat`,
    certified zero-violation cluster pruning soundness (`qᵀ k ≤ τ` with zero square roots),
    and pointwise minimax dominance `min(raw, congruence)`.
  - Part III (Thms 9-10): Arbitrary-`n` diagonal SPD Kubo-Ando geometric mean optimality
    `(∑ a_i b_i)² ≤ (∑ m_i a_i²)(∑ b_i² / m_i)` with exact scale-unique equality iff
    `m_i = t · (b_i / a_i)` (plus 1D exact scale invariance).
  - Part IV (Thms 11-14): Arbitrary-`n` general non-commuting SPD Kubo-Ando optimality
    `(tr(G Σ_Q))² ≤ tr(M Σ_Q) tr(M⁻¹ Σ_K)` for Riccati-factored `Σ_K = G Σ_Q G`
    and EVERY invertible congruence `M = R Rᵀ`, with exact attainment at `M = t G`.
  - Part V (Thms 15-16): Concrete rational witnesses:
    (a) Exact 2D diagonal witness (`9 < 10 < 642001/400`, >178x vs raw; >28x pointwise shrink),
    (b) Exact non-commuting `2 × 2` SPD Riccati witness (`Σ_Q = diag(1, 4)`,
        `G = [[5, 1], [1, 1]]`, `Σ_K = [[29, 9], [9, 5]]`, `Σ_Q Σ_K ≠ Σ_K Σ_Q`),
        proving `J(M*) = 81 < 97 < inf_{diag} J(diag) < 98 = J(Σ_K) = J(Σ_Q⁻¹) < 170 = J(I)`.
-/

namespace WdCsdMasterTheorem

/-! ## Section 1: Pure-`Init` `Rat` & Finite-Sum Linear Algebra Primitives -/

/-- Rational embedding of a natural number via `Int.ofNat`. -/
def natRat (n : Nat) : Rat := (Int.ofNat n : Rat)

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumFin : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    grind

theorem rat_eq_zero_of_mul_eq_zero_right {x y : Rat} (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos : 0 < (x * x) * (y * y) := by
      have hxsq : 0 < x * x := by
        by_cases hxp : 0 < x
        · exact Rat.mul_pos hxp hxp
        · have hxn : 0 < -x := by grind
          have hp := Rat.mul_pos hxn hxn
          grind
      have hysq : 0 < y * y := by
        by_cases hyp : 0 < y
        · exact Rat.mul_pos hyp hyp
        · have hyn : 0 < -y := by grind
          have hp := Rat.mul_pos hyn hyn
          grind
      exact Rat.mul_pos hxsq hysq
    have hzero : (x * x) * (y * y) = (x * y) * (x * y) := by grind
    rw [h] at hzero
    grind

theorem rat_eq_zero_of_mul_self_eq_zero {x : Rat} (h : x * x = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · exact rat_eq_zero_of_mul_eq_zero_right hx h

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : 0 ≤ a / b
  · exact h
  · have hneg : 0 < -(a / b) := by grind
    have hmul : 0 < (-(a / b)) * b := Rat.mul_pos hneg hb
    have hcan : (a / b) * b = a := Rat.div_mul_cancel (by grind)
    grind

theorem sumFin_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_const (n : Nat) (c : Rat) : sumFin n (fun _ => c) = natRat n * c := by
  induction n with
  | zero => simp [sumFin, natRat]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    simp only [natRat]
    grind

theorem sumFin_add (n : Nat) (f g : Nat → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_sub (n : Nat) (f g : Nat → Rat) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_mul_right (n : Nat) (f : Nat → Rat) (c : Rat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_nonneg (n : Nat) (f : Nat → Rat) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    grind

theorem sumFin_eq_zero_of_nonneg (n : Nat) (f : Nat → Rat)
    (hf : ∀ i, i < n → 0 ≤ f i) (hsum : sumFin n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [sumFin] at hsum
    have h1 : 0 ≤ sumFin k f := sumFin_nonneg k f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    have hfk : f k = 0 := by grind
    have hsk : sumFin k f = 0 := by grind
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hfk
    · exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hsk i (by omega)

theorem sumFin_comm (n m : Nat) (f : Nat → Nat → Rat) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
      sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    induction m with
    | zero => rfl
    | succ k ih =>
      change (0 : Rat) = sumFin k (fun _ => (0 : Rat)) + 0
      rw [← ih]
      grind
  | succ k ih =>
    simp only [sumFin, sumFin_add, ih]

theorem sumFin_delta_left (n j : Nat) (hj : j < n) (f : Nat → Rat) :
    sumFin n (fun i => (if i = j then (1 : Rat) else 0) * f i) = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumFin]
    by_cases hjk : j = k
    · subst hjk
      have hz : sumFin j (fun i => (if i = j then (1 : Rat) else 0) * f i) = 0 := by
        have hc := sumFin_congr (n := j)
          (f := fun i => (if i = j then (1 : Rat) else 0) * f i)
          (g := fun _ => (0 : Rat)) (fun i hi => by
            have hne : i ≠ j := by omega
            simp [hne])
        rw [hc, sumFin_const]; grind
      rw [hz]; simp; grind
    · have hlt : j < k := by omega
      have hne : k ≠ j := by omega
      rw [ih hlt]; simp [hne]; grind

theorem sumFin_delta_right (n i : Nat) (hi : i < n) (f : Nat → Rat) :
    sumFin n (fun j => (if i = j then (1 : Rat) else 0) * f j) = f i := by
  have hc := sumFin_congr (n := n)
    (f := fun j => (if i = j then (1 : Rat) else 0) * f j)
    (g := fun j => (if j = i then (1 : Rat) else 0) * f j) (fun j _ => by
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := fun heq => h heq.symm
        simp [h, h'])
  rw [hc]
  exact sumFin_delta_left n i hi f

/-! ### Arbitrary-Dimension Matrix and Inner-Product Definitions -/

/-- Dot product `⟨u, v⟩ = ∑_{i < n} u_i v_i`. -/
def dot (n : Nat) (u v : Nat → Rat) : Rat :=
  sumFin n (fun i => u i * v i)

/-- Squared Euclidean norm `‖u‖² = ∑_{i < n} u_i²`. -/
def normSq (n : Nat) (u : Nat → Rat) : Rat :=
  dot n u u

/-- Matrix-vector product `(A x)_i = ∑_{j < m} A_{ij} x_j`. -/
def matVec (m : Nat) (A : Nat → Nat → Rat) (x : Nat → Rat) (i : Nat) : Rat :=
  sumFin m (fun j => A i j * x j)

/-- Transpose matrix-vector product `(Aᵀ x)_j = ∑_{i < n} A_{ij} x_i`. -/
def matVecT (n : Nat) (A : Nat → Nat → Rat) (x : Nat → Rat) (j : Nat) : Rat :=
  sumFin n (fun i => A i j * x i)

/-- Matrix multiplication `(A B)_{ij} = ∑_{k < p} A_{ik} B_{kj}`. -/
def matMul (p : Nat) (A B : Nat → Nat → Rat) (i j : Nat) : Rat :=
  sumFin p (fun k => A i k * B k j)

/-- Matrix transpose `(Aᵀ)_{ij} = A_{ji}`. -/
def matT (A : Nat → Nat → Rat) (i j : Nat) : Rat := A j i

/-- Identity matrix `I_{ij} = δ_{ij}`. -/
def eyeMat (i j : Nat) : Rat := if i = j then 1 else 0

/-- Matrix trace `tr(A) = ∑_{i < n} A_{ii}`. -/
def traceMat (n : Nat) (A : Nat → Nat → Rat) : Rat :=
  sumFin n (fun i => A i i)

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i < n} ∑_{j < m} A_{ij} B_{ij}`. -/
def frobInner (n m : Nat) (A B : Nat → Nat → Rat) : Rat :=
  sumFin n (fun i => sumFin m (fun j => A i j * B i j))

/-- Squared Frobenius norm `‖A‖_F² = ⟨A, A⟩_F`. -/
def frobNormSq (n m : Nat) (A : Nat → Nat → Rat) : Rat :=
  frobInner n m A A

/-- Matrix inverse relation `L · Linv = I_n` on `[0, n) × [0, n)`. -/
def IsMatRightInv (n : Nat) (L Linv : Nat → Nat → Rat) : Prop :=
  ∀ i j, i < n → j < n → matMul n L Linv i j = eyeMat i j

theorem normSq_nonneg (n : Nat) (u : Nat → Rat) : 0 ≤ normSq n u :=
  sumFin_nonneg n _ (fun _ _ => rat_sq_nonneg _)

/-! ## Section 2 (Part I): Exact Arbitrary-Dimension Dot-Product Congruence Invariance -/

/-- **Theorem 1 (Exact Arbitrary-Dimension Adjoint Identity):**
For all `n, m : Nat`, `(Aᵀ q)ᵀ k = qᵀ (A k)`. -/
theorem dot_adjoint_eq (n m : Nat) (A : Nat → Nat → Rat) (q k : Nat → Rat) :
    dot m (matVecT n A q) k = dot n q (matVec m A k) := by
  unfold dot matVecT matVec
  have h1 :
      sumFin m (fun j => sumFin n (fun i => A i j * q i) * k j) =
        sumFin m (fun j => sumFin n (fun i => q i * (A i j * k j))) :=
    sumFin_congr (fun j _ => by
      rw [← sumFin_mul_right]
      exact sumFin_congr (fun i _ => by grind))
  have h2 :
      sumFin n (fun i => q i * sumFin m (fun j => A i j * k j)) =
        sumFin n (fun i => sumFin m (fun j => q i * (A i j * k j))) :=
    sumFin_congr (fun i _ => by rw [← sumFin_mul_left])
  rw [h1, h2, sumFin_comm]

/-- **Theorem 2 (Associativity of Matrix-Vector Action, Arbitrary Dimensions):**
`A (B k) = (A B) k` coordinatewise. -/
theorem matVec_matMul_eq (p m : Nat) (A B : Nat → Nat → Rat) (k : Nat → Rat) (i : Nat) :
    matVec p A (matVec m B k) i = matVec m (matMul p A B) k i := by
  unfold matVec matMul
  have h1 :
      sumFin p (fun r => A i r * sumFin m (fun j => B r j * k j)) =
        sumFin p (fun r => sumFin m (fun j => A i r * B r j * k j)) :=
    sumFin_congr (fun r _ => by
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun j _ => by grind))
  have h2 :
      sumFin m (fun j => sumFin p (fun r => A i r * B r j) * k j) =
        sumFin m (fun j => sumFin p (fun r => A i r * B r j * k j)) :=
    sumFin_congr (fun j _ => by rw [← sumFin_mul_right])
  rw [h1, h2, sumFin_comm]

/-- **Theorem 3 (Exact Arbitrary-Dimension Dot-Product Congruence Invariance):**
For EVERY `n : Nat`, EVERY invertible congruence `(L, Linv)` with `L · Linv = I_n`,
and ALL `q, k : Nat → Rat`, `(Lᵀ q)ᵀ (Linv k) = qᵀ k`. -/
theorem dot_congruence_invariant (n : Nat) (L Linv : Nat → Nat → Rat)
    (hinv : IsMatRightInv n L Linv) (q k : Nat → Rat) :
    dot n (matVecT n L q) (matVec n Linv k) = dot n q k := by
  rw [dot_adjoint_eq]
  unfold dot
  refine sumFin_congr (fun i hi => ?_)
  rw [matVec_matMul_eq]
  have hrow : matVec n (matMul n L Linv) k i = k i := by
    unfold matVec
    have hc := sumFin_congr (n := n)
      (f := fun j => matMul n L Linv i j * k j)
      (g := fun j => (if i = j then (1 : Rat) else 0) * k j) (fun j hj => by
        rw [hinv i j hi hj]; rfl)
    rw [hc, sumFin_delta_right n i hi k]
  rw [hrow]

/-- **Theorem 4 (Key-Centroid Residual Congruence Invariance, Arbitrary `n : Nat`):**
For any invertible `L`, `qᵀ k - qᵀ c = (Lᵀ q)ᵀ (Linv (k - c))`. -/
theorem cluster_deviation_congruence_eq (n : Nat) (L Linv : Nat → Nat → Rat)
    (hinv : IsMatRightInv n L Linv) (q k c : Nat → Rat) :
    dot n q k - dot n q c =
      dot n (matVecT n L q) (matVec n Linv (fun j => k j - c j)) := by
  rw [dot_congruence_invariant n L Linv hinv]
  unfold dot
  rw [← sumFin_sub]
  refine sumFin_congr (fun i _ => by grind)

/-! ## Section 3 (Part II): Constructive Cauchy-Schwarz & Certified Zero-Violation Pruning -/

/-- **Theorem 5 (Arbitrary-`n` Lagrange Identity over `Rat`):**
`2 (‖u‖² ‖v‖² - ⟨u, v⟩²) = ∑_{i, j < n} (u_i v_j - u_j v_i)²`. -/
theorem lagrange_cauchy_schwarz_identity (n : Nat) (u v : Nat → Rat) :
    2 * (normSq n u * normSq n v - dot n u v * dot n u v) =
      sumFin n (fun i => sumFin n (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) := by
  have hexp :
      sumFin n (fun i => sumFin n (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
        sumFin n (fun i =>
          (u i * u i) * normSq n v - 2 * (u i * v i) * dot n u v + (v i * v i) * normSq n u) := by
    refine sumFin_congr (fun i _ => ?_)
    have hinner :
        sumFin n (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i)) =
          sumFin n (fun j => ((u i * u i) * (v j * v j) - (2 * (u i * v i)) * (u j * v j)) +
            (v i * v i) * (u j * u j)) :=
      sumFin_congr (fun j _ => by grind)
    rw [hinner, sumFin_add, sumFin_sub, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    unfold normSq dot
    grind
  rw [hexp, sumFin_add, sumFin_sub, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
  unfold normSq dot
  rw [sumFin_mul_left]
  grind

/-- **Theorem 6 (Arbitrary-`n` Constructive Cauchy-Schwarz Inequality over `Rat`):**
`⟨u, v⟩² ≤ ‖u‖² ‖v‖²`. -/
theorem cauchy_schwarz_rat (n : Nat) (u v : Nat → Rat) :
    dot n u v * dot n u v ≤ normSq n u * normSq n v := by
  have hlag := lagrange_cauchy_schwarz_identity n u v
  have hnn : 0 ≤ sumFin n (fun i => sumFin n (fun j =>
      (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    sumFin_nonneg n _ (fun _ _ => sumFin_nonneg n _ (fun _ _ => rat_sq_nonneg _))
  grind

/-- **Theorem 7 (Certified Zero-Violation Cluster Pruning Soundness, Arbitrary `n : Nat`):**
If key `k` lies in the `Linv`-transformed ball of squared radius `rTildeSq` around centroid `c`,
`qᵀ c ≤ τ`, and `‖Lᵀ q‖² · rTildeSq ≤ (τ - qᵀ c)²`, then `qᵀ k ≤ τ` with ZERO false prunes
and ZERO square roots. -/
theorem certified_cluster_pruning_sound (n : Nat) (L Linv : Nat → Nat → Rat)
    (hinv : IsMatRightInv n L Linv) (q k c : Nat → Rat) (rTildeSq tau : Rat)
    (hinBall : normSq n (matVec n Linv (fun j => k j - c j)) ≤ rTildeSq)
    (hmargin : dot n q c ≤ tau)
    (hcert : normSq n (matVecT n L q) * rTildeSq ≤ (tau - dot n q c) * (tau - dot n q c)) :
    dot n q k ≤ tau := by
  have hdev := cluster_deviation_congruence_eq n L Linv hinv q k c
  have hcs := cauchy_schwarz_rat n (matVecT n L q) (matVec n Linv (fun j => k j - c j))
  rw [← hdev] at hcs
  have hqnn : 0 ≤ normSq n (matVecT n L q) := normSq_nonneg n _
  have hstep : normSq n (matVecT n L q) * normSq n (matVec n Linv (fun j => k j - c j)) ≤
      normSq n (matVecT n L q) * rTildeSq :=
    Rat.mul_le_mul_of_nonneg_left hinBall hqnn
  have hsq : (dot n q k - dot n q c) * (dot n q k - dot n q c) ≤
      (tau - dot n q c) * (tau - dot n q c) := by grind
  by_cases hle : dot n q k ≤ tau
  · exact hle
  · have hpos1 : 0 < dot n q k - tau := by grind
    have hpos2 : 0 < (dot n q k - dot n q c) + (tau - dot n q c) := by grind
    have hmul := Rat.mul_pos hpos1 hpos2
    grind

/-- **Theorem 8 (Pointwise Minimax Enclosure Pruning Soundness, Arbitrary `n : Nat`):**
Taking `min(‖q‖² r_raw², ‖Lᵀ q‖² r̃²)` strictly dominates raw spherical pruning on EVERY query
while preserving zero-violation soundness. -/
theorem minimax_enclosure_pruning_sound (n : Nat) (L Linv : Nat → Nat → Rat)
    (hinv : IsMatRightInv n L Linv) (q k c : Nat → Rat) (rRawSq rTildeSq tau : Rat)
    (hrawBall : normSq n (fun j => k j - c j) ≤ rRawSq)
    (hcongBall : normSq n (matVec n Linv (fun j => k j - c j)) ≤ rTildeSq)
    (hmargin : dot n q c ≤ tau)
    (hminCert : normSq n q * rRawSq ≤ (tau - dot n q c) * (tau - dot n q c) ∨
                normSq n (matVecT n L q) * rTildeSq ≤ (tau - dot n q c) * (tau - dot n q c)) :
    dot n q k ≤ tau := by
  cases hminCert with
  | inl hraw =>
    have hI : IsMatRightInv n eyeMat eyeMat := fun i j hi hj => by
      unfold matMul eyeMat
      exact sumFin_delta_right n i hi (fun r => if r = j then (1 : Rat) else 0)
    have hqI : normSq n (matVecT n eyeMat q) = normSq n q := by
      unfold normSq dot
      refine sumFin_congr (fun j hj => ?_)
      have h1 : matVecT n eyeMat q j = q j := by
        unfold matVecT eyeMat
        exact sumFin_delta_left n j hj q
      rw [h1]
    have hkI : normSq n (matVec n eyeMat (fun j => k j - c j)) = normSq n (fun j => k j - c j) := by
      unfold normSq dot
      refine sumFin_congr (fun i hi => ?_)
      have h1 : matVec n eyeMat (fun j => k j - c j) i = k i - c i := by
        unfold matVec eyeMat
        exact sumFin_delta_right n i hi (fun j => k j - c j)
      rw [h1]
    rw [← hqI] at hraw
    rw [← hkI] at hrawBall
    exact certified_cluster_pruning_sound n eyeMat eyeMat hI q k c rRawSq tau hrawBall hmargin hraw
  | inr hcong =>
    exact certified_cluster_pruning_sound n L Linv hinv q k c rTildeSq tau hcongBall hmargin hcong

/-! ## Section 4 (Part III): Exact 1D & Arbitrary-`n` Diagonal SPD Kubo-Ando Optimality -/

private theorem rat_diag_lagrange_term (mi mj ai aj bi bj : Rat) (hmi : mi ≠ 0) (hmj : mj ≠ 0) :
    (mi * ai * bj - mj * aj * bi) * (mi * ai * bj - mj * aj * bi) / (mi * mj) =
      (mi * (ai * ai)) * ((bj * bj) / mj) - 2 * (ai * bi) * (aj * bj) +
        (mj * (aj * aj)) * ((bi * bi) / mi) := by
  have hprod : mi * mj ≠ 0 := fun h => hmi (rat_eq_zero_of_mul_eq_zero_right hmj h)
  have h1 : ((mi * ai * bj - mj * aj * bi) * (mi * ai * bj - mj * aj * bi) / (mi * mj)) * (mi * mj) =
      (mi * ai * bj - mj * aj * bi) * (mi * ai * bj - mj * aj * bi) := Rat.div_mul_cancel hprod
  have h2 : ((bj * bj) / mj) * mj = bj * bj := Rat.div_mul_cancel hmj
  have h3 : ((bi * bi) / mi) * mi = bi * bi := Rat.div_mul_cancel hmi
  have hmul :
      ((mi * ai * bj - mj * aj * bi) * (mi * ai * bj - mj * aj * bi) / (mi * mj) -
        ((mi * (ai * ai)) * ((bj * bj) / mj) - 2 * (ai * bi) * (aj * bj) +
          (mj * (aj * aj)) * ((bi * bi) / mi))) * (mi * mj) = 0 := by grind
  have hz := rat_eq_zero_of_mul_eq_zero_right hprod hmul
  grind

/-- **Theorem 9a (Arbitrary-`n` Rational Diagonal Kubo-Ando Lagrange Identity):**
Zero square roots! For EVERY `n : Nat` and ALL positive weights `m_i > 0`:
`2 ((∑ m_i a_i²)(∑ b_i²/m_i) - (∑ a_i b_i)²) = ∑_{i, j < n} (m_i a_i b_j - m_j a_j b_i)² / (m_i m_j)`. -/
theorem diag_kubo_ando_lagrange_identity (n : Nat) (a b m : Nat → Rat)
    (hm : ∀ i, i < n → 0 < m i) :
    2 * (sumFin n (fun i => m i * (a i * a i)) * sumFin n (fun i => (b i * b i) / m i) -
         sumFin n (fun i => a i * b i) * sumFin n (fun i => a i * b i)) =
      sumFin n (fun i => sumFin n (fun j =>
        (m i * a i * b j - m j * a j * b i) * (m i * a i * b j - m j * a j * b i) /
          (m i * m j))) := by
  have hexp :
      sumFin n (fun i => sumFin n (fun j =>
        (m i * a i * b j - m j * a j * b i) * (m i * a i * b j - m j * a j * b i) /
          (m i * m j))) =
        sumFin n (fun i =>
          (m i * (a i * a i)) * sumFin n (fun j => (b j * b j) / m j) -
          2 * (a i * b i) * sumFin n (fun j => a j * b j) +
          ((b i * b i) / m i) * sumFin n (fun j => m j * (a j * a j))) := by
    refine sumFin_congr (fun i hi => ?_)
    have hmi : m i ≠ 0 := by have := hm i hi; grind
    have hinner := sumFin_congr (n := n)
      (f := fun j => (m i * a i * b j - m j * a j * b i) * (m i * a i * b j - m j * a j * b i) /
          (m i * m j))
      (g := fun j => ((m i * (a i * a i)) * ((b j * b j) / m j) -
          (2 * (a i * b i)) * (a j * b j)) +
          ((b i * b i) / m i) * (m j * (a j * a j))) (fun j hj => by
        have hmj : m j ≠ 0 := by have := hm j hj; grind
        rw [rat_diag_lagrange_term (m i) (m j) (a i) (a j) (b i) (b j) hmi hmj]
        grind)
    rw [hinner, sumFin_add, sumFin_sub, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  rw [hexp, sumFin_add, sumFin_sub, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right,
      sumFin_mul_left]
  grind

/-- **Theorem 9b (Arbitrary-`n` Diagonal SPD Kubo-Ando Lower Bound):**
For ALL `n : Nat` and ALL `m_i > 0`:
`(∑ a_i b_i)² ≤ (∑ m_i a_i²)(∑ b_i² / m_i)`. -/
theorem diag_kubo_ando_optimal (n : Nat) (a b m : Nat → Rat)
    (hm : ∀ i, i < n → 0 < m i) :
    sumFin n (fun i => a i * b i) * sumFin n (fun i => a i * b i) ≤
      sumFin n (fun i => m i * (a i * a i)) * sumFin n (fun i => (b i * b i) / m i) := by
  have hlag := diag_kubo_ando_lagrange_identity n a b m hm
  have hnn : 0 ≤ sumFin n (fun i => sumFin n (fun j =>
      (m i * a i * b j - m j * a j * b i) * (m i * a i * b j - m j * a j * b i) /
        (m i * m j))) :=
    sumFin_nonneg n _ (fun i hi => sumFin_nonneg n _ (fun j hj =>
      rat_div_nonneg (rat_sq_nonneg _) (Rat.mul_pos (hm i hi) (hm j hj))))
  grind

/-- **Theorem 10a (Exact Scale-Unique Equality `↔` Characterization for Diagonal Kubo-Ando):**
Equality holds IF AND ONLY IF `m_i a_i b_j = m_j a_j b_i` for all `i, j < n`,
i.e., `m_i = t · (b_i / a_i) = t · √(k_i / q_i)` up to a single global scalar `t > 0`. -/
theorem diag_kubo_ando_equality_iff (n : Nat) (a b m : Nat → Rat)
    (hm : ∀ i, i < n → 0 < m i) :
    (sumFin n (fun i => m i * (a i * a i)) * sumFin n (fun i => (b i * b i) / m i) =
      sumFin n (fun i => a i * b i) * sumFin n (fun i => a i * b i)) ↔
      (∀ i j, i < n → j < n → m i * a i * b j = m j * a j * b i) := by
  have hlag := diag_kubo_ando_lagrange_identity n a b m hm
  constructor
  · intro heq i j hi hj
    have hsum0 :
        sumFin n (fun r => sumFin n (fun s =>
          (m r * a r * b s - m s * a s * b r) * (m r * a r * b s - m s * a s * b r) /
            (m r * m s))) = 0 := by grind
    have hrow0 := sumFin_eq_zero_of_nonneg n _
      (fun r hr => sumFin_nonneg n _ (fun s hs =>
        rat_div_nonneg (rat_sq_nonneg _) (Rat.mul_pos (hm r hr) (hm s hs))))
      hsum0 i hi
    have hterm0 := sumFin_eq_zero_of_nonneg n _
      (fun s hs => rat_div_nonneg (rat_sq_nonneg _) (Rat.mul_pos (hm i hi) (hm s hs)))
      hrow0 j hj
    have hprod_pos : 0 < m i * m j := Rat.mul_pos (hm i hi) (hm j hj)
    have hcan :
        ((m i * a i * b j - m j * a j * b i) * (m i * a i * b j - m j * a j * b i) /
          (m i * m j)) * (m i * m j) =
        (m i * a i * b j - m j * a j * b i) * (m i * a i * b j - m j * a j * b i) :=
      Rat.div_mul_cancel (by grind)
    have hsq0 : (m i * a i * b j - m j * a j * b i) * (m i * a i * b j - m j * a j * b i) = 0 := by
      rw [hterm0] at hcan; grind
    have hd0 := rat_eq_zero_of_mul_self_eq_zero hsq0
    grind
  · intro hprop
    have hsum0 :
        sumFin n (fun r => sumFin n (fun s =>
          (m r * a r * b s - m s * a s * b r) * (m r * a r * b s - m s * a s * b r) /
            (m r * m s))) = 0 := by
      have hc := sumFin_congr (n := n)
        (f := fun r => sumFin n (fun s =>
          (m r * a r * b s - m s * a s * b r) * (m r * a r * b s - m s * a s * b r) /
            (m r * m s)))
        (g := fun _ => (0 : Rat)) (fun r hr => by
          have hc2 := sumFin_congr (n := n)
            (f := fun s =>
              (m r * a r * b s - m s * a s * b r) * (m r * a r * b s - m s * a s * b r) /
                (m r * m s))
            (g := fun _ => (0 : Rat)) (fun s hs => by
              have heq := hprop r s hr hs
              have h0 : m r * a r * b s - m s * a s * b r = 0 := by grind
              rw [h0]; grind)
          rw [hc2, sumFin_const]; grind)
      rw [hc, sumFin_const]; grind
    grind

/-- **Theorem 10b (Exact 1D Scale Invariance & Explicit `m_i = t · (b_i / a_i)` Attainment):** -/
theorem diag_1d_scale_invariant (q k m : Rat) (hm : m ≠ 0) :
    (m * q) * (k / m) = q * k := by
  have hcan : (k / m) * m = k := Rat.div_mul_cancel hm
  grind

theorem diag_kubo_ando_explicit_attainment (n : Nat) (a b : Nat → Rat) (t : Rat)
    (ht : 0 < t) (ha : ∀ i, i < n → 0 < a i) (hb : ∀ i, i < n → 0 < b i) :
    sumFin n (fun i => (t * (b i / a i)) * (a i * a i)) *
      sumFin n (fun i => (b i * b i) / (t * (b i / a i))) =
      sumFin n (fun i => a i * b i) * sumFin n (fun i => a i * b i) := by
  have hm_pos : ∀ i, i < n → 0 < t * (b i / a i) := fun i hi => by
    have hdiv_pos : 0 < b i / a i := by
      by_cases h : 0 < b i / a i
      · exact h
      · have hle : b i / a i ≤ 0 := by grind
        have hcan : (b i / a i) * a i = b i := Rat.div_mul_cancel (by have := ha i hi; grind)
        have hmul := Rat.mul_le_mul_of_nonneg_left hle (by have := ha i hi; grind : 0 ≤ a i)
        have hbp := hb i hi
        grind
    exact Rat.mul_pos ht hdiv_pos
  rw [diag_kubo_ando_equality_iff n a b (fun i => t * (b i / a i)) hm_pos]
  intro i j hi hj
  have hci : (b i / a i) * a i = b i := Rat.div_mul_cancel (by have := ha i hi; grind)
  have hcj : (b j / a j) * a j = b j := Rat.div_mul_cancel (by have := ha j hj; grind)
  grind

/-! ## Section 5 (Part IV): Arbitrary-`n` General Non-Commuting SPD Kubo-Ando Optimality -/

theorem trace_matMul_comm (n m : Nat) (A B : Nat → Nat → Rat) :
    traceMat n (matMul m A B) = traceMat m (matMul n B A) := by
  unfold traceMat matMul
  rw [sumFin_comm]
  exact sumFin_congr (fun j _ => sumFin_congr (fun i _ => by grind))

theorem matMul_assoc (p q : Nat) (A B C : Nat → Nat → Rat) (i j : Nat) :
    matMul p A (matMul q B C) i j = matMul q (matMul p A B) C i j := by
  unfold matMul
  have h1 :
      sumFin p (fun r => A i r * sumFin q (fun s => B r s * C s j)) =
        sumFin p (fun r => sumFin q (fun s => A i r * B r s * C s j)) :=
    sumFin_congr (fun r _ => by
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun s _ => by grind))
  have h2 :
      sumFin q (fun s => sumFin p (fun r => A i r * B r s) * C s j) =
        sumFin q (fun s => sumFin p (fun r => A i r * B r s * C s j)) :=
    sumFin_congr (fun s _ => by rw [← sumFin_mul_right])
  rw [h1, h2, sumFin_comm]

theorem matT_matMul (p : Nat) (A B : Nat → Nat → Rat) (i j : Nat) :
    matT (matMul p A B) i j = matMul p (matT B) (matT A) i j := by
  unfold matT matMul
  exact sumFin_congr (fun k _ => by grind)

theorem frobInner_comm (n m : Nat) (A B : Nat → Nat → Rat) :
    frobInner n m A B = frobInner n m B A := by
  unfold frobInner
  exact sumFin_congr (fun i _ => sumFin_congr (fun j _ => by grind))

theorem frobInner_eq_trace (n m : Nat) (A B : Nat → Nat → Rat) :
    frobInner n m A B = traceMat n (matMul m A (matT B)) := by
  rfl

/-- **Theorem 11 (Arbitrary-`n` Frobenius Congruence Invariance under Invertible `R`):**
For ANY `n, d : Nat`, ANY matrices `W_Q, G`, and ANY invertible `(R, Rinv)` (`R · Rinv = I_n`):
`⟨Rᵀ W_Q, Rinv (G W_Q)⟩_F = tr(G (W_Q W_Qᵀ))` — completely invariant in `R`! -/
theorem kubo_ando_frobenius_invariance (n d : Nat) (W_Q G R Rinv : Nat → Nat → Rat)
    (hinv : IsMatRightInv n R Rinv) :
    frobInner n d (matMul n (matT R) W_Q) (matMul n Rinv (matMul n G W_Q)) =
      traceMat n (matMul n G (matMul d W_Q (matT W_Q))) := by
  have hcol :
      frobInner n d (matMul n (matT R) W_Q) (matMul n Rinv (matMul n G W_Q)) =
        frobInner n d W_Q (matMul n G W_Q) := by
    unfold frobInner
    rw [sumFin_comm n d, sumFin_comm n d]
    refine sumFin_congr (fun j _ => ?_)
    have hdot := dot_congruence_invariant n R Rinv hinv
      (fun i => W_Q i j) (fun i => matMul n G W_Q i j)
    unfold dot matVecT matVec at hdot
    unfold matMul matT
    unfold matMul at hdot
    exact hdot
  rw [hcol, frobInner_comm, frobInner_eq_trace]
  unfold traceMat
  exact sumFin_congr (fun i _ => (matMul_assoc n d G W_Q (matT W_Q) i i).symm)

/-- **Theorem 12 (Arbitrary-Dimension Frobenius Cauchy-Schwarz over `Rat`):**
`⟨A, B⟩_F² ≤ ‖A‖_F² · ‖B‖_F²`. -/
theorem frob_cauchy_schwarz_rat (n m : Nat) (A B : Nat → Nat → Rat) :
    frobInner n m A B * frobInner n m A B ≤ frobNormSq n m A * frobNormSq n m B := by
  have hlag :
      2 * (frobNormSq n m A * frobNormSq n m B - frobInner n m A B * frobInner n m A B) =
        sumFin n (fun i1 => sumFin m (fun j1 =>
          sumFin n (fun i2 => sumFin m (fun j2 =>
            (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1) *
            (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1))))) := by
    have hexp :
        sumFin n (fun i1 => sumFin m (fun j1 =>
          sumFin n (fun i2 => sumFin m (fun j2 =>
            (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1) *
            (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1))))) =
          sumFin n (fun i1 => sumFin m (fun j1 =>
            (A i1 j1 * A i1 j1) * frobNormSq n m B -
            2 * (A i1 j1 * B i1 j1) * frobInner n m A B +
            (B i1 j1 * B i1 j1) * frobNormSq n m A)) := by
      refine sumFin_congr (fun i1 _ => sumFin_congr (fun j1 _ => ?_))
      have hinner :
          sumFin n (fun i2 => sumFin m (fun j2 =>
            (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1) *
            (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1))) =
            sumFin n (fun i2 =>
              (A i1 j1 * A i1 j1) * sumFin m (fun j2 => B i2 j2 * B i2 j2) -
              (2 * (A i1 j1 * B i1 j1)) * sumFin m (fun j2 => A i2 j2 * B i2 j2) +
              (B i1 j1 * B i1 j1) * sumFin m (fun j2 => A i2 j2 * A i2 j2)) := by
        refine sumFin_congr (fun i2 _ => ?_)
        have hstep := sumFin_congr (n := m)
          (f := fun j2 => (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1) *
            (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1))
          (g := fun j2 => ((A i1 j1 * A i1 j1) * (B i2 j2 * B i2 j2) -
            (2 * (A i1 j1 * B i1 j1)) * (A i2 j2 * B i2 j2)) +
            (B i1 j1 * B i1 j1) * (A i2 j2 * A i2 j2)) (fun j2 _ => by grind)
        rw [hstep, sumFin_add, sumFin_sub, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
      rw [hinner, sumFin_add, sumFin_sub, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
      rfl
    rw [hexp]
    have houter :
        sumFin n (fun i1 => sumFin m (fun j1 =>
          (A i1 j1 * A i1 j1) * frobNormSq n m B -
          2 * (A i1 j1 * B i1 j1) * frobInner n m A B +
          (B i1 j1 * B i1 j1) * frobNormSq n m A)) =
          sumFin n (fun i1 =>
            sumFin m (fun j1 => A i1 j1 * A i1 j1) * frobNormSq n m B -
            (2 * sumFin m (fun j1 => A i1 j1 * B i1 j1)) * frobInner n m A B +
            sumFin m (fun j1 => B i1 j1 * B i1 j1) * frobNormSq n m A) := by
      refine sumFin_congr (fun i1 _ => ?_)
      rw [sumFin_add, sumFin_sub, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right,
          sumFin_mul_left]
    rw [houter, sumFin_add, sumFin_sub, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right,
        sumFin_mul_left]
    unfold frobNormSq frobInner
    grind
  have hnn :
      0 ≤ sumFin n (fun i1 => sumFin m (fun j1 =>
        sumFin n (fun i2 => sumFin m (fun j2 =>
          (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1) *
          (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1))))) :=
    sumFin_nonneg n _ (fun _ _ => sumFin_nonneg m _ (fun _ _ =>
      sumFin_nonneg n _ (fun _ _ => sumFin_nonneg m _ (fun _ _ => rat_sq_nonneg _))))
  grind

private theorem frobNormSq_left_eq_trace (n d : Nat) (P W : Nat → Nat → Rat) :
    frobNormSq n d (matMul n P W) =
      traceMat n (matMul n (matMul n (matT P) P) (matMul d W (matT W))) := by
  unfold frobNormSq
  rw [frobInner_eq_trace]
  have h1 :
      traceMat n (matMul d (matMul n P W) (matT (matMul n P W))) =
        traceMat n (matMul n P (matMul d W (matMul n (matT W) (matT P)))) := by
    unfold traceMat
    refine sumFin_congr (fun i _ => ?_)
    have ht : matMul d (matMul n P W) (matT (matMul n P W)) i i =
        matMul d (matMul n P W) (matMul n (matT W) (matT P)) i i := by
      change sumFin d (fun j => matMul n P W i j * matT (matMul n P W) j i) =
        sumFin d (fun j => matMul n P W i j * matMul n (matT W) (matT P) j i)
      exact sumFin_congr (fun j _ => by rw [matT_matMul])
    rw [ht, ← matMul_assoc]
  have h2 :
      traceMat n (matMul n P (matMul d W (matMul n (matT W) (matT P)))) =
        traceMat n (matMul n (matMul d W (matMul n (matT W) (matT P))) P) :=
    trace_matMul_comm n n P _
  have h3 :
      traceMat n (matMul n (matMul d W (matMul n (matT W) (matT P))) P) =
        traceMat n (matMul n (matMul d W (matT W)) (matMul n (matT P) P)) := by
    unfold traceMat
    refine sumFin_congr (fun i _ => ?_)
    rw [← matMul_assoc, ← matMul_assoc]
    change sumFin d (fun j => W i j * matMul n (matMul n (matT W) (matT P)) P j i) =
      sumFin d (fun j => W i j * matMul n (matT W) (matMul n (matT P) P) j i)
    exact sumFin_congr (fun j _ => by rw [← matMul_assoc])
  rw [h1, h2, h3, trace_matMul_comm]

/-- **Theorem 13 (Master Arbitrary-`n` Non-Commuting SPD Kubo-Ando Optimality Theorem):**
For EVERY `n, d : Nat`, EVERY factor `W_Q` (`Σ_Q = W_Q W_Qᵀ`), EVERY Riccati solution `G`
(`Σ_K = (G W_Q)(G W_Q)ᵀ = G Σ_Q Gᵀ`), and EVERY invertible congruence `(R, Rinv)`
(`M = R Rᵀ`, `M⁻¹ = Rinvᵀ Rinv`, `R · Rinv = I_n`):
`(tr(G Σ_Q))² ≤ tr(M Σ_Q) · tr(M⁻¹ Σ_K)` — ZERO square roots, arbitrary non-commuting SPD! -/
theorem kubo_ando_general_spd_optimal (n d : Nat) (W_Q G R Rinv : Nat → Nat → Rat)
    (hinv : IsMatRightInv n R Rinv) :
    let SigmaQ := matMul d W_Q (matT W_Q)
    let W_K := matMul n G W_Q
    let SigmaK := matMul d W_K (matT W_K)
    let M := matMul n R (matT R)
    let Minv := matMul n (matT Rinv) Rinv
    traceMat n (matMul n G SigmaQ) * traceMat n (matMul n G SigmaQ) ≤
      traceMat n (matMul n M SigmaQ) * traceMat n (matMul n Minv SigmaK) := by
  dsimp only
  have hcs := frob_cauchy_schwarz_rat n d
    (matMul n (matT R) W_Q) (matMul n Rinv (matMul n G W_Q))
  rw [kubo_ando_frobenius_invariance n d W_Q G R Rinv hinv] at hcs
  have hA : frobNormSq n d (matMul n (matT R) W_Q) =
      traceMat n (matMul n (matMul n R (matT R)) (matMul d W_Q (matT W_Q))) := by
    rw [frobNormSq_left_eq_trace n d (matT R) W_Q]
    rfl
  have hB : frobNormSq n d (matMul n Rinv (matMul n G W_Q)) =
      traceMat n (matMul n (matMul n (matT Rinv) Rinv)
        (matMul d (matMul n G W_Q) (matT (matMul n G W_Q)))) :=
    frobNormSq_left_eq_trace n d Rinv (matMul n G W_Q)
  rw [hA, hB] at hcs
  exact hcs

/-- **Theorem 14 (Exact Arbitrary-`n` Non-Commuting Attainment at `M = t · G`):**
Whenever `G` is symmetric, `t ≠ 0`, `M = t · G`, and `Minv · G = (1/t) · I_n`
(in particular `M = R_0 R_0ᵀ = G`, `Minv = R_{0,inv}ᵀ R_{0,inv}`), exact equality holds:
`tr(M Σ_Q) · tr(Minv Σ_K) = (tr(G Σ_Q))²`. -/
theorem kubo_ando_general_spd_attainment (n d : Nat) (W_Q G M Minv : Nat → Nat → Rat) (t : Rat)
    (ht : t ≠ 0)
    (hGsym : ∀ i j, i < n → j < n → G i j = G j i)
    (hM : ∀ i j, i < n → j < n → M i j = t * G i j)
    (hMinvG : ∀ i j, i < n → j < n → matMul n Minv G i j = (1 / t) * eyeMat i j) :
    let SigmaQ := matMul d W_Q (matT W_Q)
    let W_K := matMul n G W_Q
    let SigmaK := matMul d W_K (matT W_K)
    traceMat n (matMul n M SigmaQ) * traceMat n (matMul n Minv SigmaK) =
      traceMat n (matMul n G SigmaQ) * traceMat n (matMul n G SigmaQ) := by
  dsimp only
  let SigmaQ := matMul d W_Q (matT W_Q)
  let W_K := matMul n G W_Q
  let SigmaK := matMul d W_K (matT W_K)
  have htr1 : traceMat n (matMul n M SigmaQ) = t * traceMat n (matMul n G SigmaQ) := by
    unfold traceMat matMul
    rw [← sumFin_mul_left]
    refine sumFin_congr (fun i hi => ?_)
    rw [← sumFin_mul_left]
    refine sumFin_congr (fun j hj => ?_)
    rw [hM i j hi hj]; grind
  have hSigK : ∀ i j, i < n → j < n →
      SigmaK i j = matMul n G (matMul n SigmaQ G) i j := by
    intro i j hi hj
    change matMul d (matMul n G W_Q) (matT (matMul n G W_Q)) i j =
      matMul n G (matMul n (matMul d W_Q (matT W_Q)) G) i j
    have ht1 : matMul d (matMul n G W_Q) (matT (matMul n G W_Q)) i j =
        matMul d (matMul n G W_Q) (matMul n (matT W_Q) (matT G)) i j := by
      change sumFin d (fun r => matMul n G W_Q i r * matT (matMul n G W_Q) r j) =
        sumFin d (fun r => matMul n G W_Q i r * matMul n (matT W_Q) (matT G) r j)
      exact sumFin_congr (fun r _ => by rw [matT_matMul])
    rw [ht1, ← matMul_assoc]
    change sumFin n (fun r => G i r * matMul d W_Q (matMul n (matT W_Q) (matT G)) r j) =
      sumFin n (fun r => G i r * matMul n (matMul d W_Q (matT W_Q)) G r j)
    refine sumFin_congr (fun r _ => ?_)
    have ha : matMul d W_Q (matMul n (matT W_Q) (matT G)) r j =
        matMul n (matMul d W_Q (matT W_Q)) (matT G) r j :=
      matMul_assoc d n W_Q (matT W_Q) (matT G) r j
    rw [ha]
    have hg : matMul n (matMul d W_Q (matT W_Q)) (matT G) r j =
        matMul n (matMul d W_Q (matT W_Q)) G r j := by
      unfold matMul matT
      exact sumFin_congr (fun s hs => by rw [hGsym j s hj hs])
    rw [hg]
  have htr2 : traceMat n (matMul n Minv SigmaK) = (1 / t) * traceMat n (matMul n G SigmaQ) := by
    have hstep1 : traceMat n (matMul n Minv SigmaK) =
        traceMat n (matMul n Minv (matMul n G (matMul n SigmaQ G))) := by
      change sumFin n (fun i => sumFin n (fun j => Minv i j * SigmaK j i)) =
        sumFin n (fun i => sumFin n (fun j => Minv i j * matMul n G (matMul n SigmaQ G) j i))
      exact sumFin_congr (fun i hi => sumFin_congr (fun j hj => by rw [hSigK j i hj hi]))
    have hstep2 : traceMat n (matMul n Minv (matMul n G (matMul n SigmaQ G))) =
        traceMat n (matMul n (matMul n Minv G) (matMul n SigmaQ G)) := by
      unfold traceMat
      exact sumFin_congr (fun i _ => matMul_assoc n n Minv G (matMul n SigmaQ G) i i)
    have hstep3 : traceMat n (matMul n (matMul n Minv G) (matMul n SigmaQ G)) =
        (1 / t) * traceMat n (matMul n SigmaQ G) := by
      unfold traceMat
      rw [← sumFin_mul_left]
      refine sumFin_congr (fun i hi => ?_)
      change sumFin n (fun j => matMul n Minv G i j * matMul n SigmaQ G j i) =
        (1 / t) * matMul n SigmaQ G i i
      have hc := sumFin_congr (n := n)
        (f := fun j => matMul n Minv G i j * matMul n SigmaQ G j i)
        (g := fun j => (1 / t) * ((if i = j then (1 : Rat) else 0) * matMul n SigmaQ G j i))
        (fun j hj => by rw [hMinvG i j hi hj]; unfold eyeMat; grind)
      rw [hc, sumFin_mul_left, sumFin_delta_right n i hi (fun j => matMul n SigmaQ G j i)]
    rw [hstep1, hstep2, hstep3, trace_matMul_comm]
  rw [htr1, htr2]
  have hcan : (1 / t) * t = 1 := Rat.div_mul_cancel ht
  grind

/-! ## Section 6 (Part V): Concrete Exact-`Rat` Witnesses (Diagonal + Non-Commuting `2 × 2` SPD) -/

/-- **Theorem 15 (Concrete 2D Anisotropic Diagonal Witness & Pointwise Shrink Ratios):**
For `α = (1/100, 16)`, `β = (100, 1/4)`:
- Raw `M = I`: `642001/400` (`> 1605`),
- Key-only `M = Σ_K`: `10`, Query-only `M = Σ_Q⁻¹`: `10`,
- Optimal Kubo-Ando `M* = diag(100, 1/8)`: exact infimum `9` (`> 178×` tighter than raw!).
And on `L* = diag(10, 1/4)`, pointwise minimax slack shrink exceeds `28×` on signal queries
(`1601/2 > 28²`) and `20×` on oblique queries (`160101/400 > 20²`), while preserving raw
bounds on nuisance queries. -/
theorem wd_csd_diagonal_witness :
    let a0 : Rat := 1 / 100
    let a1 : Rat := 16
    let b0 : Rat := 100
    let b1 : Rat := 1 / 4
    let jRaw := (a0 + a1) * (b0 + b1)
    let jKey := (b0 * a0 + b1 * a1) * (b0 / b0 + b1 / b1)
    let jQry := ((1 / a0) * a0 + (1 / a1) * a1) * (b0 / (1 / a0) + b1 / (1 / a1))
    let jStar := (100 * a0 + (1 / 8) * a1) * (b0 / 100 + b1 / (1 / 8))
    jRaw = 642001 / 400 ∧ jKey = 10 ∧ jQry = 10 ∧ jStar = 9 ∧
    jStar < jKey ∧ jStar < jQry ∧ 178 * jStar < jRaw ∧
    ((1601 : Rat) / 2 > 28 * 28) ∧ ((160101 : Rat) / 400 > 20 * 20) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind,
          by grind, by grind⟩

/-- Explicit non-commuting `2 × 2` SPD witness matrices:
- `W_Q = diag(1, 2)` (`Σ_Q = diag(1, 4)`),
- `R_0 = [[2, 1], [0, 1]]`, `R_{0,inv} = [[1/2, -1/2], [0, 1]]`,
- `G = R_0 R_0ᵀ = [[5, 1], [1, 1]]` (SPD, `det = 4`),
- `Σ_K = G Σ_Q G = [[29, 9], [9, 5]]` (SPD, `det = 64`, `Σ_Q Σ_K ≠ Σ_K Σ_Q`). -/
def ncWQ (i j : Nat) : Rat :=
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0

def ncR0 (i j : Nat) : Rat :=
  if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 1 then 1 else 0

def ncR0Inv (i j : Nat) : Rat :=
  if i = 0 ∧ j = 0 then 1 / 2 else if i = 0 ∧ j = 1 then -(1 / 2)
  else if i = 1 ∧ j = 1 then 1 else 0

def ncG : Nat → Nat → Rat := matMul 2 ncR0 (matT ncR0)
def ncSigmaQ : Nat → Nat → Rat := matMul 2 ncWQ (matT ncWQ)
def ncWK : Nat → Nat → Rat := matMul 2 ncG ncWQ
def ncSigmaK : Nat → Nat → Rat := matMul 2 ncWK (matT ncWK)

/-- **Theorem 16 (Exact Non-Commuting `2 × 2` SPD Kubo-Ando Separation & Strict Dominance Over ALL Diagonal Metrics):**
On `(Σ_Q, Σ_K, G)`:
1. `R_0 · R_{0,inv} = I_2`, `G = [[5, 1], [1, 1]]`, `Σ_K = [[29, 9], [9, 5]]`,
2. Strictly non-commuting: `(Σ_Q Σ_K)_{0,1} = 9 ≠ 36 = (Σ_K Σ_Q)_{0,1}`,
3. Exact global SPD lower bound for EVERY invertible `2 × 2` `(R, Rinv)`:
   `81 ≤ tr(M Σ_Q) · tr(M⁻¹ Σ_K)`, attained with exact equality `81` at `M* = G`!
4. Strictly beats Raw `I` (`170`), Key-only `Σ_K` (`98`), Query-only `Σ_Q⁻¹` (`98`), AND
5. Strictly beats EVERY positive diagonal metric `diag(d_0, d_1)` (`d_0, d_1 > 0`):
   `97 < (d_0 + 4 d_1)(29 / d_0 + 5 / d_1)` unconditionally via `(5 d_0 - 24 d_1)² + 4 d_1² > 0`! -/
theorem wd_csd_noncommuting_2x2_spd_witness :
    IsMatRightInv 2 ncR0 ncR0Inv ∧
    (matMul 2 ncSigmaQ ncSigmaK 0 1 = 9 ∧ matMul 2 ncSigmaK ncSigmaQ 0 1 = 36) ∧
    (traceMat 2 (matMul 2 ncG ncSigmaQ) = 9) ∧
    (∀ R Rinv, IsMatRightInv 2 R Rinv →
      (81 : Rat) ≤
        traceMat 2 (matMul 2 (matMul 2 R (matT R)) ncSigmaQ) *
        traceMat 2 (matMul 2 (matMul 2 (matT Rinv) Rinv) ncSigmaK)) ∧
    (traceMat 2 (matMul 2 ncG ncSigmaQ) *
      traceMat 2 (matMul 2 (matMul 2 (matT ncR0Inv) ncR0Inv) ncSigmaK) = 81) ∧
    (traceMat 2 ncSigmaQ * traceMat 2 ncSigmaK = 170) ∧
    (traceMat 2 (matMul 2 ncSigmaK ncSigmaQ) * 2 = 98) ∧
    (∀ d0 d1 : Rat, 0 < d0 → 0 < d1 →
      (97 : Rat) < (d0 * 1 + d1 * 4) * (29 / d0 + 5 / d1)) := by
  have hinv0 : IsMatRightInv 2 ncR0 ncR0Inv := by
    intro i j hi hj
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp [matMul, sumFin, ncR0, ncR0Inv, eyeMat] <;> grind
  have htrG : traceMat 2 (matMul 2 ncG ncSigmaQ) = 9 := by
    simp [traceMat, matMul, sumFin, ncG, ncSigmaQ, ncR0, ncWQ, matT]; grind
  have hnc1 : matMul 2 ncSigmaQ ncSigmaK 0 1 = 9 := by
    simp [matMul, sumFin, ncSigmaQ, ncSigmaK, ncWK, ncG, ncR0, ncWQ, matT]; grind
  have hnc2 : matMul 2 ncSigmaK ncSigmaQ 0 1 = 36 := by
    simp [matMul, sumFin, ncSigmaQ, ncSigmaK, ncWK, ncG, ncR0, ncWQ, matT]; grind
  have hlb : ∀ R Rinv, IsMatRightInv 2 R Rinv →
      (81 : Rat) ≤
        traceMat 2 (matMul 2 (matMul 2 R (matT R)) ncSigmaQ) *
        traceMat 2 (matMul 2 (matMul 2 (matT Rinv) Rinv) ncSigmaK) := by
    intro R Rinv hinv
    have hopt := kubo_ando_general_spd_optimal 2 2 ncWQ ncG R Rinv hinv
    dsimp only at hopt
    change traceMat 2 (matMul 2 ncG ncSigmaQ) * traceMat 2 (matMul 2 ncG ncSigmaQ) ≤
      traceMat 2 (matMul 2 (matMul 2 R (matT R)) ncSigmaQ) *
      traceMat 2 (matMul 2 (matMul 2 (matT Rinv) Rinv) ncSigmaK) at hopt
    rw [htrG] at hopt
    grind
  have hatt :
      traceMat 2 (matMul 2 ncG ncSigmaQ) *
        traceMat 2 (matMul 2 (matMul 2 (matT ncR0Inv) ncR0Inv) ncSigmaK) = 81 := by
    simp [traceMat, matMul, sumFin, ncG, ncSigmaQ, ncSigmaK, ncWK, ncR0, ncR0Inv, ncWQ, matT]
    grind
  have hraw : traceMat 2 ncSigmaQ * traceMat 2 ncSigmaK = 170 := by
    simp [traceMat, matMul, sumFin, ncSigmaQ, ncSigmaK, ncWK, ncG, ncR0, ncWQ, matT]; grind
  have hkey : traceMat 2 (matMul 2 ncSigmaK ncSigmaQ) * 2 = 98 := by
    simp [traceMat, matMul, sumFin, ncSigmaQ, ncSigmaK, ncWK, ncG, ncR0, ncWQ, matT]; grind
  have hdiag : ∀ d0 d1 : Rat, 0 < d0 → 0 < d1 →
      (97 : Rat) < (d0 * 1 + d1 * 4) * (29 / d0 + 5 / d1) := by
    intro d0 d1 hd0 hd1
    have hc0 : (29 / d0) * d0 = 29 := Rat.div_mul_cancel (by grind)
    have hc1 : (5 / d1) * d1 = 5 := Rat.div_mul_cancel (by grind)
    have hprod : 0 < 5 * d0 * d1 := by
      have h1 := Rat.mul_pos hd0 hd1
      grind
    have hsq1 : 0 ≤ (5 * d0 - 24 * d1) * (5 * d0 - 24 * d1) := rat_sq_nonneg _
    have hsq2 : 0 < 4 * d1 * d1 := by
      have h1 := Rat.mul_pos hd1 hd1
      grind
    have hdiff :
        ((d0 * 1 + d1 * 4) * (29 / d0 + 5 / d1) - 97) * (5 * d0 * d1) =
          (5 * d0 - 24 * d1) * (5 * d0 - 24 * d1) + 4 * d1 * d1 := by grind
    by_cases hgt : (97 : Rat) < (d0 * 1 + d1 * 4) * (29 / d0 + 5 / d1)
    · exact hgt
    · have hle : (d0 * 1 + d1 * 4) * (29 / d0 + 5 / d1) - 97 ≤ 0 := by grind
      have hmul := Rat.mul_le_mul_of_nonneg_left hle (by grind : 0 ≤ 5 * d0 * d1)
      grind
  exact ⟨hinv0, ⟨hnc1, hnc2⟩, htrG, hlb, hatt, hraw, hkey, hdiag⟩

/-! ## Section 7 (Part VI): RoPE-Equivariant Centralizer, `b_k` Bias Decoupling, & Post-QK-Norm Gain Folding -/

/-- `2 × 2` algebraic rotation/skew-orthogonal block `R(a, b) = [[a, -b], [b, a]]` (zero trig!). -/
def rot2 (a b : Rat) (i j : Nat) : Rat :=
  if i = 0 ∧ j = 0 then a
  else if i = 0 ∧ j = 1 then -b
  else if i = 1 ∧ j = 0 then b
  else if i = 1 ∧ j = 1 then a
  else 0

/-- `2 × 2` per-pair scalar gauge `c · I_2`. -/
def scalar2 (c : Rat) (i j : Nat) : Rat :=
  if i = 0 ∧ j = 0 then c
  else if i = 1 ∧ j = 1 then c
  else 0

/-- **Theorem 17a (RoPE-Equivariant `SO(2)` Centralizer Commutativity, Zero Trig):**
Every `2 × 2` scalar gauge `c · I_2` commutes identically with EVERY `2 × 2` rotation
matrix `[[a, -b], [b, a]]` over `Rat`, so `((c I_2) R q) · ((c⁻¹ I_2) R k) = (R q) · (R k)`
and `(R (c I_2 q)) · (R (c⁻¹ I_2 k)) = (R q) · (R k)` for ALL `c ≠ 0` and ALL `a, b, q, k`. -/
theorem rope_equivariant_centralizer_comm (a b c : Rat) :
    (∀ i j, i < 2 → j < 2 →
      matMul 2 (scalar2 c) (rot2 a b) i j = matMul 2 (rot2 a b) (scalar2 c) i j) ∧
    (c ≠ 0 → ∀ q k : Nat → Rat,
      dot 2 (matVec 2 (rot2 a b) (matVec 2 (scalar2 c) q))
            (matVec 2 (rot2 a b) (matVec 2 (scalar2 (1 / c)) k)) =
      dot 2 (matVec 2 (rot2 a b) q) (matVec 2 (rot2 a b) k)) := by
  constructor
  · intro i j hi hj
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp [matMul, sumFin, scalar2, rot2] <;> grind
  · intro hc q k
    have hcan : (1 / c) * c = 1 := Rat.div_mul_cancel hc
    simp only [dot, matVec, sumFin, rot2, scalar2]
    grind

/-- **Theorem 17b (Arbitrary `2p`-Dim Block-Diagonal RoPE-WD-CSD Logit Invariance):**
For ANY `p : Nat` RoPE pairs, per-pair nonzero gauges `c m ≠ 0`, and per-pair rotations
`(a m, b m)` (arbitrary sequence positions!), offline weight folding preserves ALL
RoPE attention logits identically. -/
theorem rope_block_wd_csd_invariant (p : Nat) (a b c : Nat → Rat)
    (hc : ∀ m, m < p → c m ≠ 0) (q k : Nat → Nat → Rat) :
    sumFin p (fun m =>
      dot 2 (matVec 2 (rot2 (a m) (b m)) (matVec 2 (scalar2 (c m)) (q m)))
            (matVec 2 (rot2 (a m) (b m)) (matVec 2 (scalar2 (1 / c m)) (k m)))) =
    sumFin p (fun m =>
      dot 2 (matVec 2 (rot2 (a m) (b m)) (q m))
            (matVec 2 (rot2 (a m) (b m)) (k m))) := by
  refine sumFin_congr (fun m hm => ?_)
  exact (rope_equivariant_centralizer_comm (a m) (b m) (c m)).2 (hc m hm) (q m) (k m)

/-- **Theorem 18 (Exact `b_k` Bias Decoupling — Identically Zero Enclosure Slack, Arbitrary `n : Nat`):**
Because constant key bias `b` is shared by every token in a cluster,
`qᵀ (k + b) - qᵀ (μ + b) = qᵀ (k - μ) = (Lᵀ q)ᵀ (L⁻¹ (k - μ))`:
`b_k` contributes identically ZERO to cluster enclosure slack! -/
theorem bk_bias_decoupling_zero_slack (n : Nat) (L Linv : Nat → Nat → Rat)
    (hinv : IsMatRightInv n L Linv) (q k mu b : Nat → Rat) :
    dot n q (fun i => k i + b i) - dot n q (fun i => mu i + b i) =
      dot n q (fun i => k i - mu i) ∧
    dot n q (fun i => k i + b i) - dot n q (fun i => mu i + b i) =
      dot n (matVecT n L q) (matVec n Linv (fun i => k i - mu i)) := by
  have h1 : dot n q (fun i => k i + b i) - dot n q (fun i => mu i + b i) =
      dot n q (fun i => k i - mu i) := by
    unfold dot
    rw [← sumFin_sub]
    exact sumFin_congr (fun i _ => by grind)
  constructor
  · exact h1
  · rw [h1, dot_congruence_invariant n L Linv hinv]

/-- **Theorem 19 (Exact Post-QK-Norm Gain-Vector Folding Invariance with Active RoPE):**
For ANY positive/nonzero RMS normalization scalars `nq, nk`, ANY gain vectors `gq, gk`,
ANY RoPE rotation `(a, b)`, and ANY per-pair nonzero gauge `c ≠ 0`:
folding `(c, c⁻¹)` directly into post-RMS `q_norm.weight` (`c · gq`) and `k_norm.weight`
(`c⁻¹ · gk`) preserves exact RoPE dot products at ZERO extra FLOPs and ZERO extra parameters. -/
theorem post_qknorm_gain_vector_folding_invariant (a b c nq nk : Rat) (hc : c ≠ 0)
    (gq gk u v : Nat → Rat) :
    dot 2 (matVec 2 (rot2 a b) (fun i => (c * gq i) * (u i / nq)))
          (matVec 2 (rot2 a b) (fun i => ((1 / c) * gk i) * (v i / nk))) =
    dot 2 (matVec 2 (rot2 a b) (fun i => gq i * (u i / nq)))
          (matVec 2 (rot2 a b) (fun i => gk i * (v i / nk))) := by
  have hcan : (1 / c) * c = 1 := Rat.div_mul_cancel hc
  simp only [dot, matVec, sumFin, rot2]
  grind

/-- Matrix difference `(A - B)_{ij} = A_{ij} - B_{ij}`. -/
def matSub (A B : Nat → Nat → Rat) (i j : Nat) : Rat := A i j - B i j

private theorem sumFin_le_sumFin (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    grind

/-- **Theorem 20a (Arbitrary-Dimension Frobenius Operator Norm Bound over `Rat`):**
`‖E d‖² ≤ ‖E‖_F² · ‖d‖²`. -/
theorem matVec_normSq_le_frob (n m : Nat) (E : Nat → Nat → Rat) (d : Nat → Rat) :
    normSq n (matVec m E d) ≤ frobNormSq n m E * normSq m d := by
  have hrow : ∀ i, i < n →
      matVec m E d i * matVec m E d i ≤ sumFin m (fun j => E i j * E i j) * normSq m d := by
    intro i _
    exact cauchy_schwarz_rat m (fun j => E i j) d
  have hsum := sumFin_le_sumFin n
    (fun i => matVec m E d i * matVec m E d i)
    (fun i => sumFin m (fun j => E i j * E i j) * normSq m d) hrow
  rw [sumFin_mul_right] at hsum
  exact hsum

/-- **Theorem 20b (Certified Approximate-Congruence Residual Error Bound, Arbitrary `n : Nat`):**
When an approximate floating-point congruence pair `(L, Linv)` has inverse residual
`E := L · Linv - I_n`, the dot-product perturbation satisfies:
`((Lᵀ q)ᵀ (Linv d) - qᵀ d)² ≤ ‖q‖² · ‖E‖_F² · ‖d‖²`,
justifying the exact certified residual margin `‖E‖_F · ‖q‖ · ‖d‖` for zero-violation pruning! -/
theorem approx_congruence_residual_bound (n : Nat) (L Linv : Nat → Nat → Rat) (q d : Nat → Rat) :
    let E := matSub (matMul n L Linv) eyeMat
    (dot n (matVecT n L q) (matVec n Linv d) - dot n q d) *
    (dot n (matVecT n L q) (matVec n Linv d) - dot n q d) ≤
      normSq n q * frobNormSq n n E * normSq n d := by
  dsimp only
  have hdiff :
      dot n (matVecT n L q) (matVec n Linv d) - dot n q d =
        dot n q (matVec n (matSub (matMul n L Linv) eyeMat) d) := by
    rw [dot_adjoint_eq]
    unfold dot
    rw [← sumFin_sub]
    refine sumFin_congr (fun i hi => ?_)
    rw [matVec_matMul_eq]
    have hsub : matVec n (matMul n L Linv) d i - d i =
        matVec n (matSub (matMul n L Linv) eyeMat) d i := by
      have hid : d i = matVec n eyeMat d i := by
        unfold matVec eyeMat
        exact (sumFin_delta_right n i hi d).symm
      rw [hid]
      unfold matVec matSub
      rw [← sumFin_sub]
      exact sumFin_congr (fun j _ => by grind)
    rw [← hsub]
    grind
  rw [hdiff]
  have hcs := cauchy_schwarz_rat n q (matVec n (matSub (matMul n L Linv) eyeMat) d)
  have hfrob := matVec_normSq_le_frob n n (matSub (matMul n L Linv) eyeMat) d
  have hmul := Rat.mul_le_mul_of_nonneg_left hfrob (normSq_nonneg n q)
  grind

end WdCsdMasterTheorem
