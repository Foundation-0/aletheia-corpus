import CodingHomology.Bounds
/-
The MacWilliams identity: the weights of a binary linear code determine the weights of its dual.
The proof sums signs `(-1) ^ (u · v)` over the code and over all vectors.
-/
namespace CodingHomology

section Signs
variable {R : Type} [CommRing R] {n : Nat}

/-- `1` for 0 and `-1` for 1. -/
def sign (R : Type) [CommRing R] (a : F2) : R := if a = 0 then 1 else -1

theorem sign_zero : sign R 0 = 1 := rfl
theorem sign_one : sign R 1 = -1 := rfl

theorem sign_add (a b : F2) : sign R (a + b) = sign R a * sign R b := by
  rcases F2.cases a with e1 | e1 <;> rcases F2.cases b with e2 | e2 <;> subst e1 <;> subst e2
  · show (1 : R) = 1 * 1; grind
  · show (-1 : R) = 1 * -1; grind
  · show (-1 : R) = -1 * 1; grind
  · show (1 : R) = -1 * -1; grind

theorem dot_cons (a b : F2) (u v : Vec F2 n) : dot (cons a u) (cons b v) = a * b + dot u v := rfl

/-- `x ^ (n - w) * y ^ w` for a vector of weight `w`. -/
def mono (x y : R) (v : Vec F2 n) : R := x ^ (n - wt v) * y ^ wt v

theorem mono_zero (x y : R) (v : Vec F2 n) : mono x y (cons 0 v) = x * mono x y v := by
  have h := wt_le v
  unfold mono
  rw [wt_cons, ite_eq_left rfl, Nat.zero_add, Nat.succ_sub h, Lean.Grind.Semiring.pow_succ]; grind

theorem mono_one (x y : R) (v : Vec F2 n) : mono x y (cons 1 v) = y * mono x y v := by
  unfold mono
  rw [wt_cons, ite_eq_right (by decide), Nat.add_comm 1, Nat.add_sub_add_right, Lean.Grind.Semiring.pow_succ]; grind

/-- The signed sum of the monomials over all vectors is again a monomial, in `x + y` and `x - y`. -/
theorem transform_mono (x y : R) (u : Vec F2 n) :
    total (fun v => sign R (dot u v) * mono x y v) = mono (x + y) (x - y) u := by
  induction n with
  | zero =>
    show sign R 0 * (x ^ 0 * y ^ 0) = (x + y) ^ 0 * (x - y) ^ 0
    rw [sign_zero]; simp only [Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    rw [← cons_eta u]
    simp only [total, dot_cons, sign_add, mono_zero, mono_one]
    have h0 : ∀ v, sign R (u 0 * 0) * sign R (dot (fun i => u i.succ) v) * (x * mono x y v)
        = x * (sign R (dot (fun i => u i.succ) v) * mono x y v) := fun v => by
      rw [show u 0 * 0 = 0 by grind, sign_zero]; grind
    have h1 : ∀ v, sign R (u 0 * 1) * sign R (dot (fun i => u i.succ) v) * (y * mono x y v)
        = (sign R (u 0) * y) * (sign R (dot (fun i => u i.succ) v) * mono x y v) := fun v => by
      rw [show u 0 * 1 = u 0 by grind]; grind
    rw [total_congr h0, total_congr h1, total_mul_left, total_mul_left, ih]
    rcases F2.cases (u 0) with e | e <;> rw [e]
    · rw [mono_zero, sign_zero]; grind
    · rw [mono_one, sign_one]; grind
end Signs

/-! ### Signs summed over a code -/

theorem total_cast {n : Nat} (f : Vec F2 n → Nat) : ((total f : Nat) : Int) = total fun u => (f u : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, Int.natCast_add, ih]

section Orthogonality
variable {n : Nat} {C : Vec F2 n → Prop} [DecidablePred C]

/-- **Orthogonality.** The signs `(-1) ^ (u · v)` summed over the words `u` of a linear code give the number of words if
`v` lies in the dual code, and 0 otherwise. -/
theorem sign_sum (hC : Subspace C) (v : Vec F2 n) [Decidable (Dual C v)] :
    total (fun u => if C u then sign Int (dot u v) else 0) = if Dual C v then (count C : Int) else 0 := by
  by_cases h : Dual C v
  · rw [ite_eq_left h]
    unfold count
    rw [total_cast]
    refine total_congr fun u => ?_
    by_cases hu : C u
    · rw [ite_eq_left hu, ite_eq_left hu, h u hu]; rfl
    · rw [ite_eq_right hu, ite_eq_right hu]; rfl
  · rw [ite_eq_right h]
    obtain ⟨w, hw⟩ := Classical.not_forall.1 h
    obtain ⟨hw, h1⟩ := Classical.not_imp.1 hw
    have h2 := total_translate w fun u => if C u then sign Int (dot u v) else 0
    have h3 : ∀ u, (if C (u + w) then sign Int (dot (u + w) v) else 0) = -1 * if C u then sign Int (dot u v) else 0 := by
      intro u
      have e : C (u + w) ↔ C u := by
        refine ⟨fun h => ?_, fun h => hC.add h hw⟩
        have := hC.sub h hw
        rwa [vec_add_sub] at this
      by_cases hu : C u
      · rw [ite_eq_left hu, ite_eq_left (e.2 hu), add_dot, sign_add, F2.ne_zero.1 h1, sign_one]; omega
      · rw [ite_eq_right hu, ite_eq_right fun h => hu (e.1 h)]; rfl
    rw [total_congr h3, total_mul_left] at h2
    omega

/-- **Poisson summation.** For every function `f`, its signed sums added over a linear code give the size of the code
times the sum of `f` over the dual code. -/
theorem poisson (hC : Subspace C) [DecidablePred (Dual C)] (f : Vec F2 n → Int) :
    total (fun u => if C u then total (fun v => sign Int (dot u v) * f v) else 0)
      = count C * total fun v => if Dual C v then f v else 0 := by
  have h1 : ∀ u, (if C u then total (fun v => sign Int (dot u v) * f v) else 0)
      = total fun v => (if C u then sign Int (dot u v) else 0) * f v := by
    intro u
    by_cases hu : C u
    · simp only [ite_eq_left hu]
    · simp only [ite_eq_right hu, Int.zero_mul, total_zero]
  rw [total_congr h1, total_comm, ← total_mul_left]
  refine total_congr fun v => ?_
  rw [total_mul_right, sign_sum hC v]
  split
  · rfl
  · omega

/-- **The MacWilliams identity.** With `W_C(x, y)` the sum of `x ^ (n - wt c) * y ^ wt c` over the words `c`,
`W_C(x + y, x - y) = |C| W_D(x, y)` for the dual `D` of a binary linear code `C`. -/
theorem macwilliams (hC : Subspace C) [DecidablePred (Dual C)] (x y : Int) :
    total (fun u => if C u then mono (x + y) (x - y) u else 0)
      = count C * total fun v => if Dual C v then mono x y v else 0 := by
  rw [← poisson hC]
  exact total_congr fun u => by rw [transform_mono]
end Orthogonality

/-! ### The identity for single weights -/

/-- The number of words of weight `i`. -/
def weights {n : Nat} (C : Vec F2 n → Prop) [DecidablePred C] (i : Nat) : Nat := count fun v => C v ∧ wt v = i

/-- The Krawtchouk number: the sum of `(-1) ^ s (i choose s) (n - i choose j - s)` for `s` from 0 to `j`. -/
def krawtchouk (n j i : Nat) : Int :=
  psum (fun s => (-1) ^ s * choose i s * choose (n - i) (j - s)) (j + 1)

/-- The coefficients of a product of two power series. -/
def conv (f g : Nat → Int) (j : Nat) : Int := psum (fun s => f s * g (j - s)) (j + 1)

/-- Multiplication by `1 + c t`. -/
def bump (c : Int) (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | s + 1 => f (s + 1) + c * f s

theorem conv_bump_left (c : Int) (f g : Nat → Int) (j : Nat) :
    conv (bump c f) g (j + 1) = conv f g (j + 1) + c * conv f g j := by
  unfold conv
  rw [psum_head, psum_head (fun s => f s * g (j + 1 - s)), ← psum_mul_left]
  have : ∀ s, bump c f (s + 1) * g (j + 1 - (s + 1)) = f (s + 1) * g (j + 1 - (s + 1)) + c * (f s * g (j - s)) := by
    intro s; rw [Nat.add_sub_add_right]; show (f (s + 1) + c * f s) * _ = _; grind
  rw [psum_congr fun s _ => this s, psum_add]
  show f 0 * _ + _ = _; omega

theorem conv_bump_right (c : Int) (f g : Nat → Int) (j : Nat) :
    conv f (bump c g) (j + 1) = conv f g (j + 1) + c * conv f g j := by
  unfold conv
  show psum _ (j + 1) + _ = psum _ (j + 1) + f (j + 1) * g (j + 1 - (j + 1)) + _
  rw [← psum_mul_left]
  have : ∀ s, s < j + 1 → f s * bump c g (j + 1 - s) = f s * g (j + 1 - s) + c * (f s * g (j - s)) := by
    intro s hs; rw [show j + 1 - s = (j - s) + 1 by omega]; show _ * (g (j - s + 1) + c * g (j - s)) = _; grind
  rw [psum_congr this, psum_add, Nat.sub_self]
  have e : bump c g (j + 1 - (j + 1)) = g 0 := by rw [Nat.sub_self]; rfl
  show _ + _ + f (j + 1) * bump c g (j + 1 - (j + 1)) = _
  rw [e]; omega

theorem conv_zero (f g : Nat → Int) : conv f g 0 = f 0 * g 0 := by
  show 0 + f 0 * g 0 = _; omega

theorem krawtchouk_conv (n j i : Nat) :
    krawtchouk n j i = conv (fun s => (-1) ^ s * choose i s) (fun s => choose (n - i) s) j := rfl

theorem bump_choose (m : Nat) : (fun s => (choose (m + 1) s : Int)) = bump 1 fun s => choose m s := by
  funext s
  cases s with
  | zero => simp only [bump, choose_zero]
  | succ s => show ((choose m s + choose m (s + 1) : Nat) : Int) = _; simp only [bump]; omega

theorem bump_signed (m : Nat) :
    (fun s => (-1) ^ s * (choose (m + 1) s : Int)) = bump (-1) fun s => (-1) ^ s * (choose m s : Int) := by
  funext s
  cases s with
  | zero => simp only [bump, choose_zero]
  | succ s =>
    show (-1) ^ (s + 1) * ((choose m s + choose m (s + 1) : Nat) : Int) = _
    simp only [bump, Int.pow_succ, Int.natCast_add]; grind

/-- The signed sum over all vectors of weight `j` is a Krawtchouk number that depends only on the weight of `u`. -/
theorem transform_weight {n : Nat} (j : Nat) (u : Vec F2 n) :
    total (fun v => sign Int (dot u v) * if wt v = j then 1 else 0) = krawtchouk n j (wt u) := by
  induction n generalizing j with
  | zero =>
    show sign Int 0 * (if 0 = j then 1 else 0) = krawtchouk 0 j 0
    cases j with
    | zero => rfl
    | succ j =>
      rw [krawtchouk_conv]
      have : ∀ s, s < j + 1 + 1 → (-1) ^ s * (choose 0 s : Int) * (choose (0 - 0) (j + 1 - s) : Int) = 0 := by
        intro s hs
        cases s with
        | zero => show _ * ((0 : Nat) : Int) = 0; omega
        | succ s => show _ * ((0 : Nat) : Int) * _ = 0; rw [Int.natCast_zero, Int.mul_zero, Int.zero_mul]
      unfold conv
      rw [psum_congr this, psum_zero]; rfl
  | succ n ih =>
    have hw := wt_le (fun i => u i.succ)
    rw [← cons_eta u]
    generalize (fun i : Fin n => u i.succ) = u' at *
    generalize u 0 = a at *
    simp only [total, dot_cons, sign_add]
    have e0 : ∀ v : Vec F2 n, wt (cons 0 v) = wt v := fun v => by rw [wt_cons, ite_eq_left rfl, Nat.zero_add]
    have e1 : ∀ v : Vec F2 n, wt (cons 1 v) = wt v + 1 := fun v => by rw [wt_cons, ite_eq_right (by decide), Nat.add_comm]
    simp only [e0, e1]
    have h0 : total (fun v => sign Int (a * 0) * sign Int (dot u' v) * if wt v = j then 1 else 0) = krawtchouk n j (wt u') := by
      rw [← ih]; exact total_congr fun v => by rw [show a * 0 = 0 by grind, sign_zero, Int.one_mul]
    have h1 : ∀ i, j = i + 1 → total (fun v => sign Int (a * 1) * sign Int (dot u' v) * if wt v + 1 = j then 1 else 0)
        = sign Int a * krawtchouk n i (wt u') := by
      intro i hi
      rw [← ih, ← total_mul_left]
      refine total_congr fun v => ?_
      rw [show a * 1 = a by grind, Int.mul_assoc]
      simp only [show (wt v + 1 = j) = (wt v = i) from propext (by omega)]
    have h2 : j = 0 → total (fun v => sign Int (a * 1) * sign Int (dot u' v) * if wt v + 1 = j then 1 else 0) = 0 := by
      intro hj
      refine (total_congr fun v => ?_).trans total_zero
      rw [ite_eq_right (by omega), Int.mul_zero]
    rw [h0]
    rcases F2.cases a with e | e <;> subst e
    · rw [e0]
      cases j with
      | zero =>
        rw [h2 rfl]; simp only [krawtchouk_conv, conv_zero, choose_zero]; omega
      | succ j =>
        rw [h1 j rfl, sign_zero]
        simp only [krawtchouk_conv]
        rw [show n + 1 - wt u' = (n - wt u') + 1 by omega, bump_choose, conv_bump_right]
    · rw [e1]
      cases j with
      | zero =>
        rw [h2 rfl]; simp only [krawtchouk_conv, conv_zero, choose_zero]; omega
      | succ j =>
        rw [h1 j rfl, sign_one]
        simp only [krawtchouk_conv]
        rw [show n + 1 - (wt u' + 1) = n - wt u' by omega, bump_signed, conv_bump_left]

/-- **MacWilliams, weight by weight.** `|C| B_j` is the sum of `A_i K_j(i)`, where `A` and `B` count the words of each
weight in a binary linear code and in its dual. -/
theorem macwilliams_weights {n : Nat} {C : Vec F2 n → Prop} [DecidablePred C] (hC : Subspace C)
    [DecidablePred (Dual C)] (j : Nat) :
    (count C : Int) * weights (Dual C) j = psum (fun i => weights C i * krawtchouk n j i) (n + 1) := by
  have h1 : (weights (Dual C) j : Int) = total fun v => if Dual C v then (if wt v = j then 1 else 0) else 0 := by
    unfold weights count
    rw [total_cast]
    refine total_congr fun v => ?_
    by_cases h : Dual C v <;> by_cases h' : wt v = j <;> simp only [h, h', and_true, and_false, ite_true, ite_false] <;> rfl
  rw [h1, ← poisson hC, total_congr (g := fun u => psum (fun i => (if C u ∧ wt u = i then 1 else 0) * krawtchouk n j i) (n + 1)),
    total_psum]
  · refine psum_congr fun i _ => ?_
    rw [total_mul_right]
    unfold weights count
    rw [total_cast]; congr 1
    exact total_congr fun u => by split <;> rfl
  · intro u
    rw [transform_weight]
    by_cases h : C u
    · have hw := wt_le u
      rw [ite_eq_left h, ← sum_val, sum_single ⟨wt u, by omega⟩]
      · simp only [h, and_true, ite_true, Int.one_mul]
      · intro i hi
        have : ¬ wt u = i.val := fun e => hi (Fin.ext e.symm)
        simp only [h, this, and_false, ite_false, Int.zero_mul]
    · rw [ite_eq_right h]
      simp only [h, false_and, ite_false, Int.zero_mul, psum_zero]

/-- The number of words of a code with a basis of `k` words is `2 ^ k`. -/
theorem count_dim {n k : Nat} {C : Vec F2 n → Prop} [DecidablePred C] (h : HasDim C k) : count C = 2 ^ k := by
  obtain ⟨B, hB, h⟩ := h
  have h1 : ∀ v, (if C v then 1 else 0) = lsum (fun x => if v = mv B x then 1 else 0) (vectors k) := by
    intro v
    by_cases hv : C v
    · obtain ⟨x, hx⟩ := (h v).1 hv
      have h2 := (lsum_pos (f := fun x => if v = mv B x then 1 else 0)).2 ⟨x, mem_vectors x, by rw [ite_eq_left hx.symm]; omega⟩
      have h3 := lsum_le_one (p := fun x => v = mv B x) ((nodup_vectors k).imp fun {x y} hne ⟨e1, e2⟩ => hne (hB.eq (e1.symm.trans e2)))
      rw [ite_eq_left hv]; omega
    · rw [ite_eq_right hv, lsum_congr (g := fun _ => 0) fun x _ => ite_eq_right fun e => hv ((h v).2 ⟨x, e.symm⟩), lsum_const]
      omega
  unfold count
  rw [total_congr h1, total_lsum, lsum_congr (g := fun _ => 1) fun x _ => total_pick (mv B x) fun _ => 1, lsum_const,
    length_vectors, Nat.mul_one]

end CodingHomology
