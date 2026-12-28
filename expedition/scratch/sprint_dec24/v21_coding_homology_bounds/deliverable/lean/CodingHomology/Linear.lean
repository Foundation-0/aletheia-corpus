import CodingHomology.Matrix
/-
Linear systems over a field: every wide system has a nonzero solution, an injective square matrix is onto, and a system
is solvable iff no hidden equation contradicts it.
-/
namespace CodingHomology

section Systems
variable {K : Type} [Field K]

/-- All indices except `p`. -/
def skip : {m : Nat} → Fin (m + 1) → Fin m → Fin (m + 1)
  | 0, _, j => j.elim0
  | _ + 1, p, j => Fin.cases j.succ (fun q => Fin.cases 0 (fun i => (skip q i).succ) j) p

/-- The vector with entry `v` at `p` and the entries of `d` elsewhere. -/
def insertAt : {m : Nat} → Fin (m + 1) → K → Vec K m → Vec K (m + 1)
  | 0, _, v, _ => fun _ => v
  | _ + 1, p, v, d =>
    Fin.cases (Fin.cases v d) (fun q => Fin.cases (d 0) (insertAt q v fun i => d i.succ)) p

omit [Field K] in
theorem insertAt_self {m : Nat} (p : Fin (m + 1)) (v : K) (d : Vec K m) : insertAt p v d p = v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    revert p
    refine Fin.cases rfl fun q => ?_
    exact ih q _

omit [Field K] in
theorem insertAt_skip {m : Nat} (p : Fin (m + 1)) (v : K) (d : Vec K m) (j : Fin m) :
    insertAt p v d (skip p j) = d j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    revert p
    refine Fin.cases rfl fun q => ?_
    revert j
    refine Fin.cases rfl fun i => ?_
    exact ih q _ i

theorem sum_skip {m : Nat} (p : Fin (m + 1)) (f : Vec K (m + 1)) : sum f = f p + sum fun j => f (skip p j) := by
  induction m with
  | zero =>
    have : p = 0 := Fin.ext (by omega)
    rw [this]; rfl
  | succ m ih =>
    revert p
    refine Fin.cases rfl fun q => ?_
    have h := ih q fun j => f j.succ
    have h1 : sum f = f 0 + sum fun j : Fin (m + 1) => f j.succ := rfl
    have h2 : (sum fun j => f (skip q.succ j)) = f 0 + sum fun j => f (skip q j).succ := rfl
    rw [h1, h2, h]; grind

/-- A homogeneous system with more unknowns than equations has a nonzero solution. -/
theorem wide_kernel {n m : Nat} (h : n < m) (M : Mat K n m) : ∃ c : Vec K m, c ≠ 0 ∧ mv M c = 0 := by
  induction n generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨fun _ => 1, fun e => ?_, funext fun i => i.elim0⟩
    have h1 : (1 : K) = 0 := congrFun e ⟨0, by omega⟩
    exact one_ne_zero h1
  | succ n ih =>
    by_cases h0 : M 0 = 0
    · obtain ⟨c, hc, h1⟩ := ih (by omega) fun i => M i.succ
      refine ⟨c, hc, funext fun i => ?_⟩
      revert i
      refine Fin.cases ?_ fun i => congrFun h1 i
      simp only [mv, h0, zero_dot, zero_at]
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨p, hp⟩ : ∃ p, M 0 p ≠ 0 := by
        apply Classical.byContradiction
        intro hn
        exact h0 (funext fun j => Classical.byContradiction fun hj => hn ⟨j, hj⟩)
      -- eliminate the unknown number p
      obtain ⟨d, hd, h1⟩ := ih (m := m) (by omega) fun i j =>
        M i.succ (skip p j) - M i.succ p / M 0 p * M 0 (skip p j)
      have hrow : ∀ i : Fin (n + 1), ∀ v, dot (M i) (insertAt p v d)
          = M i p * v + sum fun j => M i (skip p j) * d j := by
        intro i v
        unfold dot
        rw [sum_skip p, insertAt_self]
        congr 1
        exact sum_congr fun j => by rw [insertAt_skip]
      refine ⟨insertAt p (-(sum fun j => M 0 (skip p j) * d j) / M 0 p) d, fun e => hd ?_, funext fun i => ?_⟩
      · funext j
        have := congrFun e (skip p j)
        rwa [insertAt_skip] at this
      · revert i
        refine Fin.cases ?_ fun i => ?_
        · simp only [mv, hrow, zero_at]
          generalize (sum fun j => M 0 (skip p j) * d j) = s
          grind
        · have h2 := congrFun h1 i
          simp only [mv, dot, zero_at] at h2
          have h3 : ∀ j, (M i.succ (skip p j) - M i.succ p / M 0 p * M 0 (skip p j)) * d j
              = M i.succ (skip p j) * d j - M i.succ p / M 0 p * (M 0 (skip p j) * d j) := fun j => by grind
          rw [sum_congr h3, sum_sub, sum_mul_left] at h2
          simp only [mv, hrow, zero_at]
          generalize (sum fun j => M 0 (skip p j) * d j) = s at *
          generalize (sum fun j => M i.succ (skip p j) * d j) = t at *
          grind

/-- An injective square matrix reaches every vector. -/
theorem onto_of_injective {n : Nat} {M : Mat K n n} (h : ∀ x, mv M x = 0 → x = 0) (b : Vec K n) :
    ∃ x, mv M x = b := by
  obtain ⟨c, hc, h1⟩ := wide_kernel (Nat.lt_succ_self n) fun i => (Fin.cases (b i) (M i) : Vec K (n + 1))
  have h2 : ∀ i, b i * c 0 + dot (M i) (fun j => c j.succ) = 0 := fun i => congrFun h1 i
  by_cases h0 : c 0 = 0
  · exfalso
    apply hc
    have h3 : (fun j : Fin n => c j.succ) = 0 := h _ (funext fun i => by
      have := h2 i
      simp only [mv, zero_at]; rw [h0] at this; grind)
    funext j
    exact Fin.cases h0 (fun j => congrFun h3 j) j
  · refine ⟨(-1 / c 0) ∙ (fun j : Fin n => c j.succ), ?_⟩
    funext i
    have := h2 i
    simp only [mv, dot_scale]
    generalize dot (M i) (fun j => c j.succ) = s at *
    grind

/-- An injective square matrix has an inverse on both sides. -/
theorem inverse_of_injective {n : Nat} {M : Mat K n n} (h : ∀ x, mv M x = 0 → x = 0) :
    ∃ N : Mat K n n, mm M N = one K n ∧ mm N M = one K n := by
  have h1 := fun j => onto_of_injective h (fun i => one K n i j)
  refine ⟨fun i j => Classical.choose (h1 j) i, ?_, ?_⟩
  · funext i j
    exact congrFun (Classical.choose_spec (h1 j)) i
  · have h2 : mm M (fun i j => Classical.choose (h1 j) i) = one K n := by
      funext i j
      exact congrFun (Classical.choose_spec (h1 j)) i
    refine mat_ext fun x => ?_
    have h3 : mv M (mv (mm (fun i j => Classical.choose (h1 j) i) M) x - mv (one K n) x) = 0 := by
      rw [mv_sub, mm_mv, ← mm_mv, h2, one_mv, one_mv, vec_sub_self]
    have h4 := h _ h3
    funext i
    have := congrFun h4 i
    simp only [sub_at, zero_at] at this
    grind

/-- Fredholm's alternative: a system is solvable, or a combination of its equations reads `0 = 1`. -/
theorem solvable_or_hidden {m n : Nat} (M : Mat K m n) (b : Vec K m) :
    (∃ x, mv M x = b) ∨ ∃ y, mv (tr M) y = 0 ∧ dot y b ≠ 0 := by
  induction n generalizing b with
  | zero =>
    by_cases h : b = 0
    · refine .inl ⟨0, ?_⟩; rw [h]; rfl
    · obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
        apply Classical.byContradiction
        intro hn
        exact h (funext fun j => Classical.byContradiction fun hj => hn ⟨j, hj⟩)
      exact .inr ⟨unit i, funext fun i => i.elim0, by rwa [unit_dot]⟩
  | succ n ih =>
    let M' : Mat K m n := fun i j => M i j.succ
    let c : Vec K m := fun i => M i 0
    have split : ∀ x : Vec K (n + 1), mv M x = x 0 ∙ c + mv M' fun j => x j.succ := by
      intro x; funext i
      show M i 0 * x 0 + _ = x 0 * M i 0 + _
      rw [Lean.Grind.CommSemiring.mul_comm]; rfl
    have hid : ∀ y, dot y c = 0 → mv (tr M') y = 0 → mv (tr M) y = 0 := by
      intro y h1 h2; funext j
      refine Fin.cases ?_ (fun j => congrFun h2 j) j
      rw [dot_comm] at h1; exact h1
    rcases ih M' b with ⟨x, hx⟩ | ⟨y1, h1, h1b⟩
    · refine .inl ⟨(Fin.cases 0 x : Vec K (n + 1)), ?_⟩
      rw [split]; funext i
      have := congrFun hx i
      show 0 * c i + mv M' x i = b i
      grind
    rcases ih M' c with ⟨x, hx⟩ | ⟨y2, h2, h2c⟩
    · refine .inr ⟨y1, hid y1 ?_ h1, h1b⟩
      rw [← hx, dot_mv, h1, zero_dot]
    rcases ih M' (b - (dot y2 b / dot y2 c) ∙ c) with ⟨x, hx⟩ | ⟨y3, h3, h3b⟩
    · refine .inl ⟨(Fin.cases (dot y2 b / dot y2 c) x : Vec K (n + 1)), ?_⟩
      rw [split]; funext i
      have := congrFun hx i
      show dot y2 b / dot y2 c * c i + mv M' x i = b i
      simp only [sub_at, scale_at] at this
      grind
    · refine .inr ⟨y3 - (dot y3 c / dot y2 c) ∙ y2, hid _ ?_ ?_, ?_⟩
      · rw [sub_dot, scale_dot]; grind
      · rw [mv_sub, mv_scale, h2, h3, scale_zero, vec_sub_self]
      · rw [sub_dot, scale_dot]
        rw [dot_sub, dot_scale] at h3b
        grind

/-- A system is solvable iff every hidden equation is satisfied. -/
theorem solvable_iff {m n : Nat} (M : Mat K m n) (b : Vec K m) :
    (∃ x, mv M x = b) ↔ ∀ y, mv (tr M) y = 0 → dot y b = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [dot_mv, hy, zero_dot]
  · intro h
    rcases solvable_or_hidden M b with h1 | ⟨y, h1, h2⟩
    · exact h1
    · exact absurd (h y h1) h2

/-- A matrix that kills no vector except 0. Its columns are linearly independent. -/
def Injective {K : Type} [Field K] {m n : Nat} (A : Mat K m n) : Prop := ∀ x, mv A x = 0 → x = 0

/-- A vector other than 0 has an entry other than 0. -/
theorem exists_entry {n : Nat} {x : Vec K n} (h : x ≠ 0) : ∃ i, x i ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  exact h (funext fun j => Classical.byContradiction fun hj => hn ⟨j, hj⟩)

theorem Injective.eq {m n : Nat} {A : Mat K m n} (h : Injective A) {x y : Vec K n} (e : mv A x = mv A y) : x = y :=
  vec_sub_eq_zero.1 (h _ (by rw [mv_sub, e, vec_sub_self]))

/-- An injective matrix has at least as many rows as columns. -/
theorem Injective.le {m n : Nat} {A : Mat K m n} (h : Injective A) : n ≤ m := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨c, hc, h1⟩ := wide_kernel hlt A
  exact hc (h c h1)

/-- An injective matrix has a left inverse. -/
theorem Injective.left_inverse {m n : Nat} {A : Mat K m n} (h : Injective A) : ∃ L : Mat K n m, mm L A = one K n := by
  have h1 : ∀ j : Fin n, ∃ y, mv (tr A) y = unit j := fun j => (solvable_iff _ _).2 fun x hx => by
    rw [h x hx, zero_dot]
  refine ⟨fun j => Classical.choose (h1 j), funext fun j => funext fun k => ?_⟩
  have h2 := congrFun (Classical.choose_spec (h1 j)) k
  show dot _ _ = _
  rw [dot_comm]; exact h2

/-- A left inverse makes a matrix injective. -/
theorem injective_of_left_inverse {m n : Nat} {A : Mat K m n} {L : Mat K n m} (h : mm L A = one K n) : Injective A := by
  intro x hx
  rw [← one_mv x, ← h, mm_mv, hx, mv_zero]

theorem Injective.mm {m n p : Nat} {A : Mat K m n} {B : Mat K n p} (hA : Injective A) (hB : Injective B) :
    Injective (mm A B) := fun x hx => hB x (hA _ (by rw [← mm_mv, hx]))

end Systems

end CodingHomology
