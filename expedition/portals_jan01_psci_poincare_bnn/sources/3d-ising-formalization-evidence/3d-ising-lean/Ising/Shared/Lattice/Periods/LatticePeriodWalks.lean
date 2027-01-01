import Ising.Shared.Lattice.Periods.CubicPhiWalks
import Ising.Shared.Lattice.Periods.LatticePeriodDefs

/-!
# Counting the closed walks on `ℤ³` axis by axis

The number `cubicReturn (2 * n)` of closed walks of length `2n` on `ℤ³` is
`c_n = C(2n,n) ∑_k C(n,k)² C(2k,k)`. The proof is organised around the word counts
`cubicReturnWords` and their transfer recursion:

* `latticePeriodWords_congr`: word counts are invariant under a relabelling of the alphabet
  and an injective homomorphism of the weight groups;
* `latticePeriodWords_sum`: the **shuffle formula** — the words in a disjoint union of two
  alphabets with weights in a product group are the shuffles of a word in the first alphabet
  with a word in the second one,
  `W (m, (d, e)) = ∑_i C(m,i) W₁ (i, d) W₂ (m - i, e)`;
* `latticePeriodSign_words_even`, `latticePeriodSign_words_odd`: there are `C(2n,n)` words of
  length `2n` in `±1` of sum zero, and none of odd length;
* `latticePeriodReturn_eq_sum`: the closed walks on `ℤ³` are the shuffles of three closed
  walks on `ℤ`;
* `latticePeriod_choose_mul`: `C(2(a+b),2a) C(2a,a) C(2b,b) = C(2(a+b),a+b) C(a+b,a)²`;
* `latticePeriodReturn_two_mul`: `cubicReturn (2 * n) = latticePeriodC n`.
-/

open scoped Nat

namespace Ising3D

/-- Word counts are invariant under a relabelling `e` of the alphabet and an injective
homomorphism `f` of the weight groups intertwining the weights. -/
theorem latticePeriodWords_congr {S T G H : Type*} [Fintype S] [Fintype T] [AddCommGroup G]
    [AddCommGroup H] [DecidableEq G] [DecidableEq H] (e : S ≃ T) (f : G →+ H)
    (hf : Function.Injective f) (σ : S → G) (τ : T → H) (h : ∀ s, f (σ s) = τ (e s)) (m : ℕ)
    (d : G) : cubicReturnWords σ m d = cubicReturnWords τ m (f d) := by
  induction m generalizing d with
  | zero =>
    rw [cubicReturnWords_zero, cubicReturnWords_zero]
    simp only [map_eq_zero_iff f hf]
  | succ m ih =>
    rw [cubicReturnWords_succ, cubicReturnWords_succ, ← e.sum_comp]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ih, map_sub, h]

/-- **Shuffle formula**: a word of length `m` in the disjoint union of two alphabets, with
weights `(σ s, 0)` and `(0, τ t)` in a product group, is a shuffle of a word of length `i` in
the first alphabet and a word of length `m - i` in the second one; there are `C(m,i)` shuffles:
`W (m, (d, e)) = ∑_i C(m,i) W₁ (i, d) W₂ (m - i, e)`. -/
theorem latticePeriodWords_sum {S T G H : Type*} [Fintype S] [Fintype T] [AddCommGroup G]
    [AddCommGroup H] [DecidableEq G] [DecidableEq H] (σ : S → G) (τ : T → H) (m : ℕ) (d : G)
    (e : H) :
    cubicReturnWords (Sum.elim (fun s ↦ (σ s, (0 : H))) fun t ↦ ((0 : G), τ t)) m (d, e) =
      ∑ i ∈ Finset.range (m + 1),
        m.choose i * (cubicReturnWords σ i d * cubicReturnWords τ (m - i) e) := by
  induction m generalizing d e with
  | zero =>
    simp only [cubicReturnWords_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, one_mul, Nat.sub_self, Prod.mk_eq_zero]
    split_ifs <;> simp_all
  | succ m ih =>
    have hP := Finset.sum_choose_succ_mul (R := ℕ)
      (fun i j ↦ cubicReturnWords σ i d * cubicReturnWords τ j e) m
    simp only [Nat.cast_id] at hP
    rw [cubicReturnWords_succ, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk_sub_mk, sub_zero, ih]
    rw [hP, add_comm]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Nat.succ_sub (Finset.mem_range_succ_iff.1 hi), cubicReturnWords_succ,
        Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cubicReturnWords_succ, Finset.sum_mul, Finset.mul_sum]

/-- The two unit steps of `ℤ`: `true ↦ 1` and `false ↦ -1`. -/
def latticePeriodSign (b : Bool) : ℤ := if b then 1 else -1

/-- The transfer recursion for the walks on `ℤ`: the first step is `+1` or `-1`. -/
theorem latticePeriodSign_words_succ (m : ℕ) (x : ℤ) :
    cubicReturnWords latticePeriodSign (m + 1) x =
      cubicReturnWords latticePeriodSign m (x - 1) +
        cubicReturnWords latticePeriodSign m (x + 1) := by
  rw [cubicReturnWords_succ, Fintype.sum_bool]
  simp [latticePeriodSign]

/-- **Walks on `ℤ`**: there are `C(m,t)` words of length `m` in `±1` of sum `2t - m` (those with
`t` letters `+1`), none of sum less than `-m`, and none whose sum has the parity of `m + 1`. -/
theorem latticePeriodSign_words (m : ℕ) :
    (∀ t : ℕ, cubicReturnWords latticePeriodSign m (2 * t - m) = m.choose t) ∧
      (∀ t : ℕ, cubicReturnWords latticePeriodSign m (-(2 * t + 2) - m) = 0) ∧
        ∀ t : ℤ, cubicReturnWords latticePeriodSign m (2 * t - m + 1) = 0 := by
  induction m with
  | zero =>
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [cubicReturnWords_zero]
      cases t with
      | zero => simp
      | succ t =>
        have h : ¬(2 * ((t + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0) := by push_cast; omega
        simp only [h, ↓reduceIte, Nat.choose_zero_succ]
    · have h : ¬(-(2 * (t : ℤ) + 2) - ((0 : ℕ) : ℤ) = 0) := by push_cast; omega
      simp only [cubicReturnWords_zero, h, ↓reduceIte]
    · have h : ¬(2 * t - ((0 : ℕ) : ℤ) + 1 = 0) := by push_cast; omega
      simp only [cubicReturnWords_zero, h, ↓reduceIte]
  | succ m ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [latticePeriodSign_words_succ]
      cases t with
      | zero =>
        have e1 : (2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1) = -(2 * ((0 : ℕ) : ℤ) + 2) - m := by
          push_cast; ring
        have e2 : (2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - m := by
          push_cast; ring
        rw [e1, e2, ih1, ih2]
        simp
      | succ t =>
        have e1 : (2 * ((t + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1) = 2 * (t : ℤ) - m := by
          push_cast; ring
        have e2 : (2 * ((t + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) =
            2 * ((t + 1 : ℕ) : ℤ) - m := by
          push_cast; ring
        rw [e1, e2, ih1, ih1, Nat.choose_succ_succ]
    · rw [latticePeriodSign_words_succ]
      have e1 : (-(2 * (t : ℤ) + 2) - ((m + 1 : ℕ) : ℤ) - 1) =
          -(2 * ((t + 1 : ℕ) : ℤ) + 2) - m := by
        push_cast; ring
      have e2 : (-(2 * (t : ℤ) + 2) - ((m + 1 : ℕ) : ℤ) + 1) = -(2 * (t : ℤ) + 2) - m := by
        push_cast; ring
      rw [e1, e2, ih2, ih2]
    · rw [latticePeriodSign_words_succ]
      have e1 : (2 * t - ((m + 1 : ℕ) : ℤ) + 1 - 1) = 2 * (t - 1) - m + 1 := by
        push_cast; ring
      have e2 : (2 * t - ((m + 1 : ℕ) : ℤ) + 1 + 1) = 2 * t - m + 1 := by
        push_cast; ring
      rw [e1, e2, ih3, ih3]

/-- There are `C(2n,n)` closed walks of length `2n` on `ℤ`. -/
theorem latticePeriodSign_words_even (n : ℕ) :
    cubicReturnWords latticePeriodSign (2 * n) 0 = (2 * n).choose n := by
  have h := (latticePeriodSign_words (2 * n)).1 n
  rwa [show (2 * (n : ℤ) - ((2 * n : ℕ) : ℤ)) = 0 by push_cast; ring] at h

/-- There is no closed walk of odd length on `ℤ`. -/
theorem latticePeriodSign_words_odd {m : ℕ} (hm : Odd m) :
    cubicReturnWords latticePeriodSign m 0 = 0 := by
  obtain ⟨n, rfl⟩ := hm
  have h := (latticePeriodSign_words (2 * n + 1)).2.2 n
  rwa [show (2 * (n : ℤ) - ((2 * n + 1 : ℕ) : ℤ) + 1) = 0 by push_cast; ring] at h

/-- The six unit steps of `ℤ³` sorted by axis. -/
def latticePeriodAxisEquiv : Fin 3 × Bool ≃ Bool ⊕ (Bool ⊕ Bool) where
  toFun s :=
    if s.1 = 0 then Sum.inl s.2 else if s.1 = 1 then Sum.inr (Sum.inl s.2)
    else Sum.inr (Sum.inr s.2)
  invFun := Sum.elim (fun b ↦ (0, b)) (Sum.elim (fun b ↦ (1, b)) fun b ↦ (2, b))
  left_inv := by
    rintro ⟨i, b⟩
    fin_cases i <;> rfl
  right_inv := by
    rintro (b | b | b) <;> rfl

/-- The coordinates of a site of `ℤ³`, as an additive homomorphism onto `ℤ × (ℤ × ℤ)`. -/
def latticePeriodCoords : Site →+ ℤ × (ℤ × ℤ) where
  toFun d := (d 0, (d 1, d 2))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A site of `ℤ³` is determined by its three coordinates. -/
theorem latticePeriodCoords_injective : Function.Injective latticePeriodCoords := by
  intro d d' h
  have h0 : d 0 = d' 0 := congrArg Prod.fst h
  have h1 : d 1 = d' 1 := congrArg (fun p ↦ p.2.1) h
  have h2 : d 2 = d' 2 := congrArg (fun p ↦ p.2.2) h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **Closed walks on `ℤ³` are shuffles of three closed walks on `ℤ`**: with `w_i` the number
of closed walks of length `i` on `ℤ`,
`u_m = ∑_i C(m,i) w_i ∑_j C(m-i,j) w_j w_{m-i-j}`. -/
theorem latticePeriodReturn_eq_sum (m : ℕ) :
    cubicReturn m = ∑ i ∈ Finset.range (m + 1),
      m.choose i * (cubicReturnWords latticePeriodSign i 0 *
        ∑ j ∈ Finset.range (m - i + 1), (m - i).choose j *
          (cubicReturnWords latticePeriodSign j 0 *
            cubicReturnWords latticePeriodSign (m - i - j) 0)) := by
  rw [cubicReturn_eq_words, latticePeriodWords_congr latticePeriodAxisEquiv latticePeriodCoords
    latticePeriodCoords_injective cubicReturnStep
    (Sum.elim (fun s ↦ (latticePeriodSign s, ((0 : ℤ × ℤ))))
      fun t ↦ ((0 : ℤ), Sum.elim (fun s ↦ (latticePeriodSign s, (0 : ℤ)))
        (fun t ↦ ((0 : ℤ), latticePeriodSign t)) t))]
  · rw [map_zero, show (0 : ℤ × (ℤ × ℤ)) = (0, ((0 : ℤ), (0 : ℤ))) from rfl,
      latticePeriodWords_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [latticePeriodWords_sum]
  · rintro ⟨i, b⟩
    fin_cases i <;> cases b <;>
      simp [latticePeriodCoords, latticePeriodAxisEquiv, cubicReturnStep, unitVec,
        latticePeriodSign]

/-- A sum over `0, …, 2n` of a function vanishing at the odd integers is the sum of its values
at the even integers. -/
theorem latticePeriod_sum_range_even {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (hg : ∀ i, Odd i → g i = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), g i = ∑ a ∈ Finset.range (n + 1), g (2 * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hg (2 * n + 1) ⟨n, rfl⟩, add_zero,
      Finset.sum_range_succ _ (n + 1), show 2 * n + 1 + 1 = 2 * (n + 1) by ring]

/-- The binomial identity `C(2(a+b),2a) C(2a,a) C(2b,b) = C(2(a+b),a+b) C(a+b,a)²`: both sides
are `(2a+2b)! / (a!² b!²)`. -/
theorem latticePeriod_choose_mul (a b : ℕ) :
    (2 * (a + b)).choose (2 * a) * (2 * a).choose a * (2 * b).choose b =
      (2 * (a + b)).choose (a + b) * (a + b).choose a ^ 2 := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (2 * b) (2 * a)
  have h2 := Nat.add_choose_mul_factorial_mul_factorial a a
  have h3 := Nat.add_choose_mul_factorial_mul_factorial b b
  have h4 := Nat.add_choose_mul_factorial_mul_factorial (a + b) (a + b)
  have h5 := Nat.add_choose_mul_factorial_mul_factorial b a
  rw [← two_mul] at h2 h3 h4
  rw [add_comm, ← mul_add] at h1
  rw [add_comm] at h5
  have hpos : 0 < a ! ^ 2 * b ! ^ 2 := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (2 * (a + b)).choose (2 * a) * (2 * a).choose a * (2 * b).choose b * (a ! ^ 2 * b ! ^ 2)
      = (2 * (a + b)).choose (2 * a) * ((2 * a).choose a * a ! * a !) *
          ((2 * b).choose b * b ! * b !) := by ring
    _ = (2 * (a + b))! := by rw [h2, h3, ← h1]; ring
    _ = (2 * (a + b)).choose (a + b) * ((a + b).choose a * b ! * a !) ^ 2 := by
        rw [h5, ← h4]; ring
    _ = (2 * (a + b)).choose (a + b) * (a + b).choose a ^ 2 * (a ! ^ 2 * b ! ^ 2) := by ring

/-- The same binomial identity with subtraction:
`C(2n,2a) C(2a,a) C(2(n-a),n-a) = C(2n,n) C(n,a)²` for `a ≤ n`. -/
theorem latticePeriod_choose_mul_sub {n a : ℕ} (h : a ≤ n) :
    (2 * n).choose (2 * a) * (2 * a).choose a * (2 * (n - a)).choose (n - a) =
      (2 * n).choose n * n.choose a ^ 2 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact latticePeriod_choose_mul a b

/-- **Closed walks on `ℤ²`**: the shuffles of two closed walks on `ℤ` of total length `2b`
number `C(2b,b)²`. -/
theorem latticePeriodSign_shuffle_two (b : ℕ) :
    ∑ j ∈ Finset.range (2 * b + 1), (2 * b).choose j *
      (cubicReturnWords latticePeriodSign j 0 *
        cubicReturnWords latticePeriodSign (2 * b - j) 0) = (2 * b).choose b ^ 2 := by
  rw [latticePeriod_sum_range_even _ fun i hi ↦ by
    rw [latticePeriodSign_words_odd hi, zero_mul, mul_zero]]
  have h : ∀ c ∈ Finset.range (b + 1), (2 * b).choose (2 * c) *
      (cubicReturnWords latticePeriodSign (2 * c) 0 *
        cubicReturnWords latticePeriodSign (2 * b - 2 * c) 0) =
      (2 * b).choose b * b.choose c ^ 2 := by
    intro c hc
    rw [← Nat.mul_sub, latticePeriodSign_words_even, latticePeriodSign_words_even, ← mul_assoc]
    exact latticePeriod_choose_mul_sub (Finset.mem_range_succ_iff.1 hc)
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Nat.sum_range_choose_sq, sq]

/-- **Closed walks of even length on `ℤ³`**: `u_{2n} = C(2n,n) ∑_k C(n,k)² C(2k,k) = c_n`. -/
theorem latticePeriodReturn_two_mul (n : ℕ) : cubicReturn (2 * n) = latticePeriodC n := by
  rw [latticePeriodReturn_eq_sum, latticePeriod_sum_range_even _ fun i hi ↦ by
    rw [latticePeriodSign_words_odd hi, zero_mul, mul_zero]]
  have h : ∀ a ∈ Finset.range (n + 1), (2 * n).choose (2 * a) *
      (cubicReturnWords latticePeriodSign (2 * a) 0 *
        ∑ j ∈ Finset.range (2 * n - 2 * a + 1), (2 * n - 2 * a).choose j *
          (cubicReturnWords latticePeriodSign j 0 *
            cubicReturnWords latticePeriodSign (2 * n - 2 * a - j) 0)) =
      (2 * n).choose n * (n.choose (n - a) ^ 2 * (2 * (n - a)).choose (n - a)) := by
    intro a ha
    have ha' : a ≤ n := Finset.mem_range_succ_iff.1 ha
    rw [← Nat.mul_sub, latticePeriodSign_shuffle_two, latticePeriodSign_words_even,
      Nat.choose_symm ha', ← mul_assoc ((2 * n).choose n), ← latticePeriod_choose_mul_sub ha']
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, latticePeriodC, latticePeriodA]
  congr 1
  exact Finset.sum_range_reflect (fun k ↦ n.choose k ^ 2 * (2 * k).choose k) (n + 1)

end Ising3D
