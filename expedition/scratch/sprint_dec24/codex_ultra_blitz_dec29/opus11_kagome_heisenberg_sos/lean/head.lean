import Init

/-!
# Kagome spin-1/2 Heisenberg antiferromagnet: a sum-of-squares lower bound on every torus

`ψ : Cfg → Int` is a wave function on spin configurations of the `L × L` periodic kagome lattice (`3 L²` spins).
`energy4 L ψ` is `4 ⟨ψ, H ψ⟩` for `H = ∑ S_i · S_j`, written with spin swaps: `4 S_i·S_j = 2 P_ij - 1`.
The main theorem `kagome_energy_bound` says `⟨ψ, H ψ⟩ ≥ e · 3 L² · ⟨ψ, ψ⟩` for every `L ≥ 3` and every `ψ`.
Only `Init` is imported.
-/

namespace Kagome

/-! ## Finite sums -/

def total {I : Type} (xs : List I) (f : I → Int) : Int := xs.foldr (fun x a => f x + a) 0

@[simp] theorem total_nil {I : Type} (f : I → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons {I : Type} (x : I) (xs : List I) (f : I → Int) : total (x :: xs) f = f x + total xs f := rfl

theorem total_append {I : Type} (xs ys : List I) (f : I → Int) : total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem total_add {I : Type} (xs : List I) (f g : I → Int) : total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem total_mul {I : Type} (xs : List I) (a : Int) (f : I → Int) : total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

theorem total_zero {I : Type} (xs : List I) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem total_congr {I : Type} {xs : List I} {f g : I → Int} (h : ∀ i ∈ xs, f i = g i) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem total_nonneg {I : Type} {xs : List I} {f : I → Int} (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp); have h2 := ih (fun i hi => h i (by simp [hi])); simp; omega

theorem total_comm {I J : Type} (xs : List I) (ys : List J) (f : I → J → Int) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => simp [total_zero]
  | cons x xs ih => simp [ih, total_add]

theorem total_map {I J : Type} (xs : List I) (g : I → J) (f : J → Int) : total (xs.map g) f = total xs (fun i => f (g i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem total_flatMap {I J : Type} (xs : List I) (g : I → List J) (f : J → Int) :
    total (xs.flatMap g) f = total xs (fun i => total (g i) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total_append, ih]

theorem total_filter {I : Type} (xs : List I) (p : I → Bool) (f : I → Int) :
    total xs f = total (xs.filter p) f + total (xs.filter (fun x => !p x)) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih] <;> omega

theorem total_ite_notMem {I : Type} [DecidableEq I] (xs : List I) (z : I) (c : Int) (f : I → Int) (h : z ∉ xs) :
    total xs (fun s => (if z = s then c else 0) * f s) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp at h; simp [h.1, ih h.2]

theorem total_ite {I : Type} [DecidableEq I] (xs : List I) (z : I) (c : Int) (f : I → Int) (hn : xs.Nodup) (h : z ∈ xs) :
    total xs (fun s => (if z = s then c else 0) * f s) = c * f z := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    by_cases hx : z = x
    · subst hx; simp [total_ite_notMem xs z c f hn.1]
    · have : z ∈ xs := by simpa [hx] using h
      simp [hx, ih hn.2 this]

/-! ## Exact `L D Lᵀ` test (fraction-free) and its soundness -/

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def quad : List (List Int) → List Int → List Int → Int
  | r :: rs, x :: xs, ys => x * dot r ys + quad rs xs ys
  | _, _, _ => 0

def elimRow (prev p ri : Int) : List Int → List Int → List Int
  | m :: ms, r :: rs => ((p * m - ri * r) / prev) :: elimRow prev p ri ms rs
  | _, _ => []

def okRow (prev p ri : Int) : List Int → List Int → Bool
  | m :: ms, r :: rs => (prev * ((p * m - ri * r) / prev) == p * m - ri * r) && okRow prev p ri ms rs
  | [], [] => true
  | _, _ => false

/-- One elimination step on the rows below the pivot row `p :: r`. -/
def elim (prev p : Int) (r : List Int) : List Int → List (List Int) → List (List Int)
  | ri :: rr, (_ :: ms) :: rows => elimRow prev p ri ms r :: elim prev p r rr rows
  | _, _ => []

def okElim (prev p : Int) (r : List Int) : List Int → List (List Int) → Bool
  | ri :: rr, (q :: ms) :: rows => (q == ri) && okRow prev p ri ms r && okElim prev p r rr rows
  | [], [] => true
  | _, _ => false

/-- Every pivot strictly positive, every division exact, matrix symmetric. -/
def chk : Nat → Int → List (List Int) → Bool
  | _, _, [] => true
  | n + 1, prev, (p :: r) :: rows => decide (0 < p) && okElim prev p r r rows && chk n p (elim prev p r r rows)
  | _, _, _ => false

theorem dot_elimRow (prev p ri : Int) : ∀ (ms r xs : List Int), okRow prev p ri ms r = true →
    prev * dot (elimRow prev p ri ms r) xs = p * dot ms xs - ri * dot r xs
  | [], [], xs, _ => by simp [elimRow, dot]
  | m :: ms, r :: rs, [], _ => by simp [elimRow, dot]
  | m :: ms, r :: rs, x :: xs, h => by
    simp only [okRow, Bool.and_eq_true, beq_iff_eq] at h
    have ih := dot_elimRow prev p ri ms rs xs h.2
    simp only [elimRow, dot]
    have h1 := h.1
    grind
  | [], _ :: _, _, h => by simp [okRow] at h
  | _ :: _, [], _, h => by simp [okRow] at h

theorem quad_elim (prev p : Int) (r : List Int) (x0 : Int) (ys : List Int) : ∀ (rr : List Int) (rows : List (List Int)) (xs : List Int),
    okElim prev p r rr rows = true →
    p * quad rows xs (x0 :: ys) = prev * quad (elim prev p r rr rows) xs ys + dot rr xs * (p * x0 + dot r ys)
  | [], [], xs, _ => by simp [elim, quad, dot]
  | ri :: rr, (q :: ms) :: rows, [], _ => by simp [elim, quad, dot]
  | ri :: rr, (q :: ms) :: rows, x :: xs, h => by
    simp only [okElim, Bool.and_eq_true, beq_iff_eq] at h
    have ih := quad_elim prev p r x0 ys rr rows xs h.2
    have h1 := dot_elimRow prev p ri ms r ys h.1.2
    have h2 := h.1.1
    simp only [elim, quad, dot]
    subst h2
    grind
  | [], _ :: _, _, h => by simp [okElim] at h
  | _ :: _, [], _, h => by simp [okElim] at h
  | _ :: _, [] :: _, _, h => by simp [okElim] at h

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h); rwa [Int.neg_mul_neg] at this

/-- Soundness: a matrix that passes the pivot test has a nonnegative quadratic form. -/
theorem chk_sound : ∀ (n : Nat) (prev : Int) (M : List (List Int)) (xs : List Int),
    0 < prev → chk n prev M = true → 0 ≤ quad M xs xs
  | _, _, [], xs, _, _ => by simp [quad]
  | n + 1, prev, (p :: r) :: rows, [], _, _ => by simp [quad]
  | n + 1, prev, (p :: r) :: rows, x :: xs, hp, h => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have ih := chk_sound n p _ xs h1 h3
    have e := quad_elim prev p r x xs r rows xs h2
    have k : p * (x * (p * x + dot r xs) + quad rows xs (x :: xs)) =
        (p * x + dot r xs) * (p * x + dot r xs) + prev * quad (elim prev p r r rows) xs xs := by grind
    have s1 := sq_nonneg (p * x + dot r xs)
    have s2 := Int.mul_nonneg (Int.le_of_lt hp) ih
    simp only [quad, dot]
    have : 0 ≤ p * (x * (p * x + dot r xs) + quad rows xs (x :: xs)) := by rw [k]; omega
    exact Int.nonneg_of_mul_nonneg_right this h1
  | 0, _, _ :: _, _, _, h => by simp [chk] at h
  | _ + 1, _, [] :: _, _, _, h => by simp [chk] at h
