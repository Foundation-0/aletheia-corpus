import Door29.Matrix

/-!
# Dimension, saturation and the Sylvester inequality

Over any field, eliminate a nonzero entry of the first column and
remove its row. The remaining columns are still independent, by lifting
any dependency with the uniquely determined first coordinate.
-/

namespace Door25.LA

open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (sub_eq_zero_iff)

variable {K : Type} [Field K] {n m p r : Nat}

/-- Enumerate all rows except the pivot, putting row 0 in its place. -/
def omitRow (pivot : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  if i.succ = pivot then 0 else i.succ

theorem omitRow_covers (pivot i : Fin (n+1)) (hi : i ≠ pivot) :
    ∃ j, omitRow pivot j = i := by
  by_cases h : i = 0
  · subst i
    exact ⟨pivot.pred (Ne.symm hi), by simp [omitRow]⟩
  · exact ⟨i.pred h, by simp [omitRow, hi]⟩

def pivotTail (A : Mat K (n+1) (m+1)) (pivot : Fin (n+1)) : Mat K n m := fun k j =>
  let i := omitRow pivot k
  A i j.succ - (A i 0 * (A pivot 0)⁻¹) * A pivot j.succ

/-- A dependency of the Schur complement lifts to one of the original columns. -/
theorem pivot_independent {A : Mat K (n+1) (m+1)} (hA : Independent A)
    (pivot : Fin (n+1)) (hp : A pivot 0 ≠ 0) : Independent (pivotTail A pivot) := by
  intro x hx j
  let t := fsum (fun k : Fin m => A pivot k.succ * x k)
  let y : Fin (m+1) → K := Fin.cases (-(A pivot 0)⁻¹ * t) x
  have hy (i : Fin (n+1)) : mv A y i = 0 := by
    simp only [mv, fsum, y, Fin.cases_zero, Fin.cases_succ, neg_mul, mul_neg, ← mul_assoc]
    by_cases hi : i = pivot
    · subst i
      rw [mul_inv_cancel hp, one_mul]
      exact neg_add_cancel t
    · obtain ⟨k, rfl⟩ := omitRow_covers pivot i hi
      have hk := hx k
      simp only [mv, pivotTail, sub_eq_add_neg, right_distrib, neg_mul, mul_assoc,
        fsum_add, fsum_neg, fsum_mul_left] at hk
      rw [add_comm, mul_assoc]
      exact hk
  exact hA y hy j.succ

theorem exists_pivot {A : Mat K n (m+1)} (hA : Independent A) : ∃ i, A i 0 ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have z (i : Fin n) : A i 0 = 0 := Classical.byContradiction (fun hi => h ⟨i, hi⟩)
  have h1 := hA (fun j => ident j 0)
    (fun i => (fsum_ident_right (A i) 0).trans (z i)) 0
  exact zero_ne_one h1.symm

/-- Steinitz's bound for independent columns in an n-dimensional coordinate space. -/
theorem independent_le {A : Mat K n m} (hA : Independent A) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨pivot, hp⟩ := exists_pivot hA
    cases n with
    | zero => exact Fin.elim0 pivot
    | succ n => exact Nat.succ_le_succ (ih (pivot_independent hA pivot hp))

theorem mv_add (A : Mat K n m) (x y : Fin m → K) (i : Fin n) :
    mv A (fun j => x j + y j) i = mv A x i + mv A y i := by
  simp only [mv, left_distrib, fsum_add]

theorem mv_scale (A : Mat K n m) (c : K) (x : Fin m → K) (i : Fin n) :
    mv A (fun j => c * x j) i = c * mv A x i := by
  simp only [mv, mul_left_comm _ c, fsum_mul_left]

theorem Independent.injective {A : Mat K n m} (hA : Independent A)
    {x y : Fin m → K} (h : mv A x = mv A y) : x = y := by
  have g (i : Fin n) : mv A (fun j => x j - y j) i = 0 := by
    have h' := congrFun h i
    simp only [mv, sub_eq_add_neg, left_distrib, mul_neg, fsum_add, fsum_neg]
    exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero_iff.mpr h')
  funext i
  exact sub_eq_zero_iff.mp (hA _ g i)

theorem independent_of_left_inverse {A : Mat K n m} {B : Mat K m n}
    (h : mm A B = ident) : Independent B := by
  intro x hx j
  have e := mv_mm A B x
  rw [h, mv_ident, funext hx, mv_zero] at e
  exact congrFun e j

theorem factor_identity_le {A : Mat K n m} {B : Mat K m n}
    (h : mm A B = ident) : n ≤ m :=
  independent_le (independent_of_left_inverse h)

/-- At saturation a kernel vector would give an extra independent column. -/
theorem saturated_independent {A B : Mat K n n} (h : mm A B = ident) : Independent A := by
  intro x hx j
  apply Classical.byContradiction
  intro hj
  let C : Mat K n (n+1) := fun i => Fin.cases (x i) (B i)
  have hC : Independent C := by
    intro z hz
    let y : Fin n → K := fun k => z k.succ
    have hzero : (fun i => z 0 * x i + mv B y i) = fun _ => 0 := by
      funext i
      have hi := hz i
      simp only [mv, C, fsum, Fin.cases_zero, Fin.cases_succ] at hi
      rw [mul_comm (z 0)]
      exact hi
    have hy (i : Fin n) : y i = 0 := by
      have he := congrFun (congrArg (mv A) hzero) i
      rw [mv_add, mv_scale, hx, mul_zero, zero_add, ← mv_mm, h, mv_ident, mv_zero] at he
      exact he
    have he := congrFun hzero j
    have hy' : y = fun _ => 0 := funext hy
    simp only [hy', mv_zero, add_zero] at he
    have hz0 := (of_mul_eq_zero he).resolve_right hj
    exact Fin.cases hz0 hy
  exact Nat.not_succ_le_self n (independent_le hC)

theorem saturated_inverse {A B : Mat K n n} (h : mm A B = ident) : mm B A = ident := by
  funext i j
  have e : mm A (mm B A) = mm A ident := by rw [← mm_assoc, h, ident_mm, mm_ident]
  have g : mv A (fun k => mm B A k j) = mv A (fun k => ident k j) :=
    funext (fun k => congrFun (congrFun e k) j)
  exact congrFun ((saturated_independent h).injective g) i

/-- Contribution of one intermediate coordinate in an identity factorization. -/
def piece (A B : Mat K n n) (i : Fin n) : Mat K n n := fun a b => A a i * B i b

def trace (M : Mat K n n) : K := fsum (fun i => M i i)

theorem piece_product {A B : Mat K n n} (h : mm A B = ident) (i j a b : Fin n) :
    mm (piece A B i) (piece A B j) a b = A a i * ident i j * B j b := by
  have e := congrFun (congrFun (saturated_inverse h) i) j
  calc
    _ = A a i * mm B A i j * B j b := by
      simp only [mm, piece, ← fsum_mul_left, ← fsum_mul_right, mul_assoc]
    _ = _ := by rw [e]

theorem piece_trace {A B : Mat K n n} (h : mm A B = ident) (i : Fin n) :
    trace (piece A B i) = 1 := by
  have e := congrFun (congrFun (saturated_inverse h) i) i
  simp only [trace, piece, mul_comm (A _ i)]
  exact e.trans (by simp [ident])

def pairPiece (A B : Mat K n n) (i j : Fin n) : Mat K n n :=
  fun a b => piece A B i a b + piece A B j a b

theorem pair_projector {A B : Mat K n n} (h : mm A B = ident) {i j : Fin n} (hij : i ≠ j) :
    mm (pairPiece A B i j) (pairPiece A B i j) = pairPiece A B i j := by
  funext a b
  have hsum : mm (pairPiece A B i j) (pairPiece A B i j) a b =
      (mm (piece A B i) (piece A B i) a b + mm (piece A B j) (piece A B i) a b) +
      (mm (piece A B i) (piece A B j) a b + mm (piece A B j) (piece A B j) a b) := by
    simp only [mm, pairPiece, right_distrib, left_distrib, fsum_add]
  rw [hsum]
  simp only [piece_product h, ident, hij, Ne.symm hij, ite_true, ite_false, mul_one, mul_zero,
    zero_mul, add_zero, zero_add, pairPiece, piece]

theorem pair_trace {A B : Mat K n n} (h : mm A B = ident) (i j : Fin n) :
    trace (pairPiece A B i j) = 1 + 1 := by
  have t : trace (pairPiece A B i j) = trace (piece A B i) + trace (piece A B j) :=
    fsum_add _ _
  rw [t, piece_trace h, piece_trace h]

theorem fsum_last (f : Fin (n+1) → K) :
    fsum f = fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero => simp only [fsum, zero_add, add_zero]; rfl
  | succ n ih =>
    rw [fsum, ih (fun i => f i.succ), fsum, add_assoc (α := K)]
    rfl

theorem fsum_split (f : Fin (n+m) → K) :
    fsum f = fsum (fun i : Fin n => f (i.castAdd m)) +
             fsum (fun j : Fin m => f (j.natAdd n)) := by
  induction m with
  | zero => exact (add_zero _).symm
  | succ m ih =>
    rw [fsum_last (n := n+m) f, ih (fun i => f i.castSucc), fsum_last (n := m), add_assoc (α := K)]
    rfl

def concatRows (U : Mat K n m) (V : Mat K p m) : Mat K (n+p) m :=
  Fin.addCases (motive := fun _ => Fin m → K) U V

def concatCols (U : Mat K n m) (V : Mat K n p) : Mat K n (m+p) :=
  fun i => Fin.addCases (motive := fun _ => K) (U i) (V i)

theorem mv_concatCols (U : Mat K n m) (V : Mat K n p) (x : Fin (m+p) → K) (i : Fin n) :
    mv (concatCols U V) x i =
    mv U (fun j => x (j.castAdd p)) i + mv V (fun j => x (j.natAdd m)) i := by
  unfold mv
  rw [fsum_split]
  simp only [concatCols, Fin.addCases_left, Fin.addCases_right]

/-- If A has a right inverse, B is injective and AB factors through r coordinates,
then n + p ≤ m + r. The proof embeds the direct sum by (x,y) ↦ (Cx + By,Yy). -/
theorem sylvester {A : Mat K n m} {B : Mat K m p} {C : Mat K m n}
    {X : Mat K n r} {Y : Mat K r p}
    (hA : mm A C = ident) (hB : Independent B) (h : mm A B = mm X Y) : n + p ≤ m + r := by
  let O : Mat K r n := fun _ _ => 0
  let T := concatRows (concatCols C B) (concatCols O Y)
  have hT : Independent T := by
    intro z hz
    let x : Fin n → K := fun i => z (i.castAdd p)
    let y : Fin p → K := fun j => z (j.natAdd n)
    have hy (i : Fin r) : mv Y y i = 0 := by
      have e := hz (i.natAdd m)
      simp only [T, mv, concatRows, Fin.addCases_right] at e
      change mv (concatCols O Y) z i = 0 at e
      rw [mv_concatCols] at e
      simp only [O, mv, zero_mul, fsum_zero, zero_add] at e
      exact e
    have hx (i : Fin m) : mv C x i + mv B y i = 0 := by
      have e := hz (i.castAdd r)
      simp only [T, mv, concatRows, Fin.addCases_left] at e
      exact (mv_concatCols C B z i).symm.trans e
    have hzero (i : Fin n) : x i = 0 := by
      have e := congrFun (congrArg (mv A) (funext hx)) i
      rw [mv_add, ← mv_mm, ← mv_mm, hA, mv_ident, h, mv_mm X Y, funext hy, mv_zero,
          add_zero, mv_zero] at e
      exact e
    have hBy (i : Fin m) : mv B y i = 0 := by
      have e := hx i
      rw [funext hzero, mv_zero, zero_add] at e
      exact e
    exact Fin.addCases hzero (hB y hBy)
  exact independent_le hT

end Door25.LA
