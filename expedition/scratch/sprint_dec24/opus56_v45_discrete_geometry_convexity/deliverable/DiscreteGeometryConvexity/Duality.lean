import DiscreteGeometryConvexity.Convex

/-!
# Farkas' lemma, separation and linear programming duality over the rational numbers

A matrix with `m` rows and `n` columns is given by its columns `a : Fin n → Vec m` in Farkas' lemma
and by its rows `A : Fin m → Vec n` in the section on linear programs.
-/

namespace DiscreteGeometryConvexity

/-! ## Farkas' lemma -/

/-- **Farkas' lemma, the two cases exclude each other.** -/
theorem farkas_exclusive {m n : Nat} (a : Fin n → Vec m) (b : Vec m) :
    ¬ ((∃ x : Fin n → Rat, (∀ j, 0 ≤ x j) ∧ ∀ i, sum n (fun j => x j * a j i) = b i) ∧
      (∃ y : Vec m, (∀ j, 0 ≤ dot y (a j)) ∧ dot y b < 0)) := by
  rintro ⟨⟨x, hx, hb⟩, y, hy, hyb⟩
  have h : dot y b = sum n fun j => x j * dot y (a j) := by
    rw [← dot_sum]; exact sum_congr fun i => congrArg (y i * ·) (hb i).symm
  have := sum_nonneg fun j => Rat.mul_nonneg (hx j) (hy j)
  rw [← h] at this
  grind

/-- **Farkas' lemma, one of the two cases holds.** The proof removes one column at a time. If the
vector `y` for the other columns fails on the first column, then all data are projected along `y`
so that the first column drops out. -/
theorem farkas_complete {m : Nat} : ∀ {n : Nat} (a : Fin n → Vec m) (b : Vec m),
    (∃ x : Fin n → Rat, (∀ j, 0 ≤ x j) ∧ ∀ i, sum n (fun j => x j * a j i) = b i) ∨
    (∃ y : Vec m, (∀ j, 0 ≤ dot y (a j)) ∧ dot y b < 0)
  | 0, a, b => by
    by_cases h : ∀ i, b i = 0
    · exact .inl ⟨fun _ => 0, fun j => j.elim0, fun i => (h i).symm⟩
    · refine .inr ⟨fun i => -b i, fun j => j.elim0, ?_⟩
      obtain ⟨i, hi⟩ := Classical.not_forall.1 h
      have hs : ∀ i, 0 ≤ b i * b i := fun i => by
        rcases Rat.le_total (a := 0) (b := b i) with h | h
        · exact Rat.mul_nonneg h h
        · have := Rat.mul_nonneg (show 0 ≤ -b i by grind) (show 0 ≤ -b i by grind); grind
      have h1 := le_sum hs i
      have h2 : b i * b i ≠ 0 := fun e => hi ((Rat.mul_eq_zero.1 e).elim id id)
      have h3 : dot (fun i => -b i) b = -sum m fun i => b i * b i := by
        rw [← sum_neg]; exact sum_congr fun i => by grind
      have := hs i
      grind
  | n + 1, a, b => by
    rcases farkas_complete (fun j => a j.succ) b with ⟨x, hx, hb⟩ | ⟨y, hy, hyb⟩
    · refine .inl ⟨Fin.cases 0 x, fun j => Fin.cases Rat.le_refl hx j, fun i => ?_⟩
      rw [sum, ← hb i]
      show 0 * a 0 i + sum n (fun j => x j * a j.succ i) = _
      grind
    · by_cases h0 : 0 ≤ dot y (a 0)
      · exact .inr ⟨y, fun j => Fin.cases h0 hy j, hyb⟩
      · -- `s > 0` scales `y` so that the first column has value `-1`
        let s := (-dot y (a 0))⁻¹
        have hs : 0 < s := Rat.inv_pos.2 (by grind)
        have hs1 : s * dot y (a 0) = -1 := by
          have := Rat.inv_mul_cancel (-dot y (a 0)) (by grind)
          simp only [s]; grind
        have hsym : ∀ (z w : Vec m) (t : Rat), dot z (fun i => w i + t * a 0 i) = dot z w + t * dot z (a 0) :=
          fun z w t => by rw [dot_add, dot_smul]
        rcases farkas_complete (fun j i => a j.succ i + s * dot y (a j.succ) * a 0 i)
          (fun i => b i + s * dot y b * a 0 i) with ⟨x, hx, hb⟩ | ⟨z, hz, hzb⟩
        · left
          refine ⟨Fin.cases (s * (sum n fun j => x j * dot y (a j.succ)) - s * dot y b) x, fun j => ?_, fun i => ?_⟩
          · refine Fin.cases ?_ hx j
            show 0 ≤ s * (sum n fun j => x j * dot y (a j.succ)) - s * dot y b
            have h1 := Rat.mul_nonneg (Rat.le_of_lt hs) (sum_nonneg fun j => Rat.mul_nonneg (hx j) (hy j))
            have h2 := Rat.mul_nonneg (Rat.le_of_lt hs) (show 0 ≤ -dot y b by grind)
            grind
          · have := hb i
            rw [sum]
            show (s * (sum n fun j => x j * dot y (a j.succ)) - s * dot y b) * a 0 i
              + sum n (fun j => x j * a j.succ i) = b i
            have e : sum n (fun j => x j * (a j.succ i + s * dot y (a j.succ) * a 0 i))
                = sum n (fun j => x j * a j.succ i) + s * (sum n fun j => x j * dot y (a j.succ)) * a 0 i := by
              rw [← sum_mul_left, ← sum_mul_right, ← sum_add]; exact sum_congr fun j => by grind
            rw [e] at this
            grind
        · right
          have hv : ∀ w : Vec m, dot (fun i => z i + dot z (a 0) * s * y i) w
              = dot z w + s * dot y w * dot z (a 0) := fun w => by
            rw [dot_comm, dot_add, dot_smul, dot_comm w z, dot_comm w y]; grind
          refine ⟨fun i => z i + dot z (a 0) * s * y i, fun j => ?_, ?_⟩
          · rw [hv]
            refine Fin.cases ?_ (fun j => ?_) j
            · rw [hs1]; grind
            · have := hz j
              rw [hsym] at this; exact this
          · rw [hv, ← hsym]; exact hzb

/-- **Farkas' lemma.** `A x = b` has a nonnegative solution exactly when no `y` has `Aᵀ y ≥ 0` and
`bᵀ y < 0`. -/
theorem farkas {m n : Nat} (a : Fin n → Vec m) (b : Vec m) :
    (∃ x : Fin n → Rat, (∀ j, 0 ≤ x j) ∧ ∀ i, sum n (fun j => x j * a j i) = b i) ↔
    ¬ ∃ y : Vec m, (∀ j, 0 ≤ dot y (a j)) ∧ dot y b < 0 :=
  ⟨fun hx hy => farkas_exclusive a b ⟨hx, hy⟩, fun h => (farkas_complete a b).resolve_right h⟩

/-! ## Separation -/

/-- **Separation theorem.** A point is outside the convex hull of finitely many points exactly when a
rational hyperplane separates it strictly from them. -/
theorem separation {m d : Nat} (p : Fin m → Vec d) (q : Vec d) :
    ¬ InHull p q ↔ ∃ (a : Vec d) (α : Rat), (∀ j, dot a (p j) ≤ α) ∧ α < dot a q := by
  constructor
  · intro h
    rcases farkas_complete (fun j => lift 1 (p j)) (lift 1 q) with ⟨x, hx, hb⟩ | ⟨y, hy, hyb⟩
    · refine absurd ⟨x, hx, ?_, fun k => hb k.succ⟩ h
      have := hb 0
      simpa only [lift_zero, Rat.mul_one] using this
    · have key : ∀ w : Vec d, dot y (lift 1 w) = y 0 + dot (fun k => y k.succ) w := fun w => by
        rw [show dot y (lift 1 w) = y 0 * 1 + dot (fun k => y k.succ) w from rfl, Rat.mul_one]
      have hn : ∀ w : Vec d, dot (fun k => -y k.succ) w = -dot (fun k => y k.succ) w := fun w => by
        rw [dot_comm, dot_neg, dot_comm]
      refine ⟨fun k => -y k.succ, y 0, fun j => ?_, ?_⟩
      · have := hy j; rw [key] at this; rw [hn]; grind
      · rw [key] at hyb; rw [hn]; grind
  · rintro ⟨a, α, hp, hq⟩ ⟨l, hl0, hl1, hlq⟩
    have h : dot a q = sum m fun j => l j * dot a (p j) := by
      rw [← dot_sum]; exact sum_congr fun k => congrArg (a k * ·) (hlq k).symm
    have h2 := sum_le fun j => Rat.mul_le_mul_of_nonneg_left (hp j) (hl0 j)
    rw [sum_mul_right, hl1, ← h] at h2
    grind

/-- **Gordan's theorem.** Either some `y` is positive on all vectors `a j`, or a convex combination of
the vectors is zero. Exactly one case holds. -/
theorem gordan {m n : Nat} (a : Fin n → Vec m) :
    (∃ x : Fin n → Rat, (∀ j, 0 ≤ x j) ∧ (∃ j, x j ≠ 0) ∧ ∀ i, sum n (fun j => x j * a j i) = 0) ↔
    ¬ ∃ y : Vec m, ∀ j, 0 < dot y (a j) := by
  constructor
  · rintro ⟨x, hx, ⟨j, hj⟩, h0⟩ ⟨y, hy⟩
    have h : sum n (fun j => x j * dot y (a j)) = 0 := by
      rw [← dot_sum]; exact sum_eq_zero fun i => (congrArg (y i * ·) (h0 i)).trans (Rat.mul_zero _)
    have := eq_zero_of_sum_eq_zero (fun j => Rat.mul_nonneg (hx j) (Rat.le_of_lt (hy j))) h j
    have h2 := hy j
    exact (Rat.mul_eq_zero.1 this).elim hj fun e => by grind
  · intro h
    have hh : InHull a fun _ => 0 := Classical.not_not.1 fun g => by
      obtain ⟨y, α, hy, h0⟩ := (separation a _).1 g
      have e : dot y (fun _ : Fin m => (0 : Rat)) = 0 := sum_eq_zero fun i => Rat.mul_zero _
      refine h ⟨fun i => -y i, fun j => ?_⟩
      have := hy j
      rw [dot_comm, dot_neg, dot_comm]; grind
    obtain ⟨l, hl0, hl1, hl⟩ := hh
    refine ⟨l, hl0, Classical.byContradiction fun g => ?_, hl⟩
    rw [sum_eq_zero fun j => Classical.byContradiction fun e => g ⟨j, e⟩] at hl1
    exact absurd hl1 (by decide)

/-! ## Linear programs -/

/-- `x` is feasible for: maximise `c · x` subject to `A x ≤ b` and `x ≥ 0`. -/
def Primal {m n : Nat} (A : Fin m → Vec n) (b : Vec m) (x : Vec n) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, dot (A i) x ≤ b i

/-- The value of column `j` under the multipliers `y`. -/
def colDot {m n : Nat} (A : Fin m → Vec n) (y : Vec m) (j : Fin n) : Rat := sum m fun i => y i * A i j

/-- `y` is feasible for the dual: minimise `b · y` subject to `Aᵀ y ≥ c` and `y ≥ 0`. -/
def Dual {m n : Nat} (A : Fin m → Vec n) (c : Vec n) (y : Vec m) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ colDot A y j

/-- `y · (A x) = (Aᵀ y) · x`. -/
theorem dot_transpose {m n : Nat} (A : Fin m → Vec n) (x : Vec n) (y : Vec m) :
    dot y (fun i => dot (A i) x) = dot (colDot A y) x := by
  simp only [dot, colDot, ← sum_mul_left, ← sum_mul_right]
  rw [sum_comm]
  exact sum_congr fun i => sum_congr fun j => by grind

/-- The gap `b · y - c · x` is the sum of all slacks times their multipliers. -/
theorem gap_eq {m n : Nat} (A : Fin m → Vec n) (b : Vec m) (c x : Vec n) (y : Vec m) :
    dot b y - dot c x = sum m (fun i => y i * (b i - dot (A i) x)) + sum n (fun j => x j * (colDot A y j - c j)) := by
  have h := dot_transpose A x y
  have e1 : sum m (fun i => y i * (b i - dot (A i) x)) = dot b y - dot y (fun i => dot (A i) x) := by
    rw [dot, dot, ← sum_sub]; exact sum_congr fun i => by grind
  have e2 : sum n (fun j => x j * (colDot A y j - c j)) = dot (colDot A y) x - dot c x := by
    rw [dot, dot, ← sum_sub]; exact sum_congr fun i => by grind
  rw [e1, e2, h]; grind

/-- **Weak duality.** -/
theorem weak_duality {m n : Nat} {A : Fin m → Vec n} {b : Vec m} {c x : Vec n} {y : Vec m}
    (hx : Primal A b x) (hy : Dual A c y) : dot c x ≤ dot b y := by
  have h := gap_eq A b c x y
  have h1 := sum_nonneg fun i => Rat.mul_nonneg (hy.1 i) (show 0 ≤ b i - dot (A i) x by have := hx.2 i; grind)
  have h2 := sum_nonneg fun j => Rat.mul_nonneg (hx.1 j) (show 0 ≤ colDot A y j - c j by have := hy.2 j; grind)
  grind

/-- **Complementary slackness.** Feasible `x` and `y` have equal values exactly when every multiplier
or its slack is zero. -/
theorem complementary_slackness {m n : Nat} {A : Fin m → Vec n} {b : Vec m} {c x : Vec n} {y : Vec m}
    (hx : Primal A b x) (hy : Dual A c y) : dot c x = dot b y ↔
      (∀ i, y i = 0 ∨ dot (A i) x = b i) ∧ ∀ j, x j = 0 ∨ colDot A y j = c j := by
  have h := gap_eq A b c x y
  have h1 := fun i => Rat.mul_nonneg (hy.1 i) (show 0 ≤ b i - dot (A i) x by have := hx.2 i; grind)
  have h2 := fun j => Rat.mul_nonneg (hx.1 j) (show 0 ≤ colDot A y j - c j by have := hy.2 j; grind)
  have h3 := sum_nonneg h1
  have h4 := sum_nonneg h2
  constructor
  · intro e
    refine ⟨fun i => ?_, fun j => ?_⟩
    · exact (Rat.mul_eq_zero.1 (eq_zero_of_sum_eq_zero h1 (by grind) i)).imp id fun g => by grind
    · exact (Rat.mul_eq_zero.1 (eq_zero_of_sum_eq_zero h2 (by grind) j)).imp id fun g => by grind
  · rintro ⟨g1, g2⟩
    rw [sum_eq_zero fun i => by rcases g1 i with e | e <;> rw [e] <;> grind,
      sum_eq_zero fun j => by rcases g2 j with e | e <;> rw [e] <;> grind] at h
    grind

/-- `x` is an optimal solution of the maximisation problem. -/
def PrimalOpt {m n : Nat} (A : Fin m → Vec n) (b : Vec m) (c x : Vec n) : Prop :=
  Primal A b x ∧ ∀ x', Primal A b x' → dot c x' ≤ dot c x

/-- `y` is an optimal solution of the minimisation problem. -/
def DualOpt {m n : Nat} (A : Fin m → Vec n) (b : Vec m) (c : Vec n) (y : Vec m) : Prop :=
  Dual A c y ∧ ∀ y', Dual A c y' → dot b y ≤ dot b y'

/-- Feasible solutions with equal values are optimal. -/
theorem optimal_of_eq {m n : Nat} {A : Fin m → Vec n} {b : Vec m} {c x : Vec n} {y : Vec m}
    (hx : Primal A b x) (hy : Dual A c y) (h : dot c x = dot b y) : PrimalOpt A b c x ∧ DualOpt A b c y :=
  ⟨⟨hx, fun _ hx' => h ▸ weak_duality hx' hy⟩, hy, fun _ hy' => h ▸ weak_duality hx hy'⟩

/-- **Farkas' lemma for inequalities.** Either `A x ≤ b` has a solution `x ≥ 0`, or some `y ≥ 0` has
`Aᵀ y ≥ 0` and `b · y < 0`. -/
theorem farkas_le {m n : Nat} (A : Fin m → Vec n) (b : Vec m) :
    (∃ x, Primal A b x) ∨ ∃ y : Vec m, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ colDot A y j) ∧ dot b y < 0 := by
  rcases farkas_complete (app (fun (j : Fin n) (i : Fin m) => A i j) (fun i k => delta k i)) b with
    ⟨x, hx, hb⟩ | ⟨y, hy, hyb⟩
  · refine .inl ⟨fun j => x (inl m j), fun j => hx _, fun i => ?_⟩
    have := hb i
    rw [sum_blocks] at this
    simp only [app_inl, app_inr] at this
    rw [sum_congr (g := fun j => x (inr n j) * delta j i) fun j => by
      rw [show delta i j = delta j i by simp only [delta, eq_comm]], sum_delta i fun j => x (inr n j)] at this
    have h1 := hx (inr n i)
    have h2 : dot (A i) (fun j => x (inl m j)) = sum n (fun j => x (inl m j) * A i j) := dot_comm _ _
    grind
  · refine .inr ⟨y, fun i => ?_, fun j => ?_, by rw [dot_comm]; exact hyb⟩
    · have := hy (inr n i)
      rw [app_inr, dot, sum_delta i y] at this; exact this
    · have := hy (inl m j)
      rw [app_inl] at this; exact this

theorem dot_app {n m : Nat} (f : Vec n) (g : Vec m) (z : Vec (n + m)) : dot (app f g) z
    = dot f (fun j => z (inl m j)) + dot g (fun i => z (inr n i)) := by
  rw [dot, sum_blocks]; simp only [app_inl, app_inr]; rfl

/-- **Strong duality, both problems feasible.** Optimal solutions exist and have equal values. -/
theorem strong_duality {m n : Nat} {A : Fin m → Vec n} {b : Vec m} {c : Vec n} (hp : ∃ x, Primal A b x)
    (hd : ∃ y, Dual A c y) : ∃ x y, PrimalOpt A b c x ∧ DualOpt A b c y ∧ dot c x = dot b y := by
  obtain ⟨x0, hx0⟩ := hp
  obtain ⟨y0, hy0⟩ := hd
  -- rows: `A x ≤ b`, then `-Aᵀ y ≤ -c`, then `b · y - c · x ≤ 0`
  let M : Fin (m + n + 1) → Vec (n + m) :=
    app (app (fun i => app (A i) fun _ => 0) fun j => app (fun _ => 0) fun i => -A i j)
      fun _ => app (fun j => -c j) b
  let β : Vec (m + n + 1) := app (app b fun j => -c j) fun _ => 0
  have zero : ∀ {k : Nat} (z : Vec k), dot (fun _ => 0) z = 0 := fun z => sum_eq_zero fun i => Rat.zero_mul _
  have neg : ∀ {k : Nat} (f z : Vec k), dot (fun i => -f i) z = -dot f z := fun f z => by
    rw [dot_comm, dot_neg, dot_comm]
  rcases farkas_le M β with ⟨z, hz0, hz⟩ | ⟨w, hw0, hw, hwb⟩
  · have h1 : ∀ i, dot (A i) (fun j => z (inl m j)) ≤ b i := fun i => by
      have := hz (inl 1 (inl n i))
      simp only [M, β, app_inl, dot_app, zero] at this; grind
    have h2 : ∀ j, c j ≤ colDot A (fun i => z (inr n i)) j := fun j => by
      have := hz (inl 1 (inr m j))
      simp only [M, β, app_inl, app_inr, dot_app, zero, neg] at this
      have e : colDot A (fun i => z (inr n i)) j = dot (fun i => A i j) fun i => z (inr n i) := dot_comm _ _
      grind
    have h3 : dot b (fun i => z (inr n i)) ≤ dot c fun j => z (inl m j) := by
      have := hz (inr (m + n) 0)
      simp only [M, β, app_inr, dot_app, neg] at this; grind
    have hx : Primal A b fun j => z (inl m j) := ⟨fun j => hz0 _, h1⟩
    have hy : Dual A c fun i => z (inr n i) := ⟨fun i => hz0 _, h2⟩
    have he := Rat.le_antisymm (weak_duality hx hy) h3
    exact ⟨_, _, (optimal_of_eq hx hy he).1, (optimal_of_eq hx hy he).2, he⟩
  · exfalso
    let u : Vec m := fun i => w (inl 1 (inl n i))
    let v : Vec n := fun j => w (inl 1 (inr m j))
    let t := w (inr (m + n) 0)
    have ht : 0 ≤ t := hw0 _
    have one : ∀ f : Fin 1 → Rat, sum 1 f = f 0 := fun f => by simp only [sum]; exact Rat.add_zero _
    have h1 : ∀ j, 0 ≤ colDot A u j - t * c j := fun j => by
      have := hw (inl m j)
      rw [colDot, sum_blocks, sum_blocks, one] at this
      simp only [M, app_inl, app_inr, Rat.mul_zero, sum_zero] at this
      change 0 ≤ colDot A u j + 0 + t * -c j at this
      grind
    have h2 : ∀ i, 0 ≤ t * b i - dot (A i) v := fun i => by
      have := hw (inr n i)
      rw [colDot, sum_blocks, sum_blocks, one] at this
      simp only [M, app_inl, app_inr, Rat.mul_zero, sum_zero] at this
      have e : sum n (fun j => w (inl 1 (inr m j)) * -A i j) = -dot (A i) v := by
        rw [dot_comm, ← dot_neg]; rfl
      rw [e] at this
      change 0 ≤ 0 + -dot (A i) v + t * b i at this
      grind
    have h3 : dot b u - dot c v < 0 := by
      rw [dot_app, dot_app, neg] at hwb
      have : dot (fun _ : Fin 1 => (0 : Rat)) (fun i => w (inr (m + n) i)) = 0 := zero _
      rw [this] at hwb
      change dot b u + -dot c v + 0 < 0 at hwb
      grind
    -- compare with the known solutions, scaled by `t`
    have hu : ∀ i, 0 ≤ u i := fun i => hw0 _
    have hv : ∀ j, 0 ≤ v j := fun j => hw0 _
    have hsu : ∀ s : Rat, dot b (fun i => s * u i) = s * dot b u := fun s => dot_smul b u s
    have hsv : ∀ s : Rat, dot c (fun i => s * v i) = s * dot c v := fun s => dot_smul c v s
    by_cases h0 : 0 < t
    · have ht' := Rat.le_of_lt (Rat.inv_pos.2 h0)
      have hc := Rat.inv_mul_cancel t (by grind)
      have px : Primal A b fun j => t⁻¹ * v j := ⟨fun j => Rat.mul_nonneg ht' (hv j), fun i => by
        rw [dot_smul]
        have := Rat.mul_nonneg ht' (h2 i)
        have e : t⁻¹ * (t * b i) = b i := by rw [← Rat.mul_assoc, hc, Rat.one_mul]
        grind⟩
      have dy : Dual A c fun i => t⁻¹ * u i := ⟨fun i => Rat.mul_nonneg ht' (hu i), fun j => by
        have := Rat.mul_nonneg ht' (h1 j)
        have e : t⁻¹ * (t * c j) = c j := by rw [← Rat.mul_assoc, hc, Rat.one_mul]
        have e2 : colDot A (fun i => t⁻¹ * u i) j = t⁻¹ * colDot A u j := by
          rw [colDot, colDot, ← sum_mul_left]; exact sum_congr fun i => Rat.mul_assoc _ _ _
        grind⟩
      have := weak_duality px dy
      rw [hsu, hsv] at this
      have h4 := Rat.mul_pos (Rat.inv_pos.2 h0) (show 0 < dot c v - dot b u by grind)
      grind
    · have ht0 : t = 0 := by grind
      have k1 := dot_nonneg (fun j => show 0 ≤ colDot A u j by have := h1 j; rw [ht0] at this; grind) hx0.1
      have k2 := sum_nonneg fun i => Rat.mul_nonneg (hu i) (show 0 ≤ b i - dot (A i) x0 by have := hx0.2 i; grind)
      have k3 := dot_transpose A x0 u
      have k4 : sum m (fun i => u i * (b i - dot (A i) x0)) = dot b u - dot u fun i => dot (A i) x0 := by
        rw [dot, dot, ← sum_sub]; exact sum_congr fun i => by grind
      have l1 := sum_nonneg fun i => Rat.mul_nonneg (hy0.1 i)
        (show 0 ≤ -dot (A i) v by have := h2 i; rw [ht0] at this; grind)
      have l2 := sum_nonneg fun j => Rat.mul_nonneg (hv j)
        (show 0 ≤ colDot A y0 j - c j by have := hy0.2 j; grind)
      have l3 := dot_transpose A v y0
      have l4 : sum m (fun i => y0 i * -dot (A i) v) = -dot y0 fun i => dot (A i) v := by
        rw [dot, ← sum_neg]; exact sum_congr fun i => by grind
      have l5 : sum n (fun j => v j * (colDot A y0 j - c j)) = dot (colDot A y0) v - dot c v := by
        rw [dot, dot, ← sum_sub]; exact sum_congr fun i => by grind
      grind

/-- When the dual has no solution, the primal has a direction of unbounded growth. -/
theorem exists_ray {m n : Nat} {A : Fin m → Vec n} {c : Vec n} (hd : ¬ ∃ y, Dual A c y) :
    ∃ v : Vec n, (∀ j, 0 ≤ v j) ∧ (∀ i, dot (A i) v ≤ 0) ∧ 0 < dot c v := by
  rcases farkas_le (fun j i => -A i j) (fun j => -c j) with ⟨y, hy0, hy⟩ | ⟨v, hv0, hv, hvc⟩
  · refine absurd ⟨y, hy0, fun j => ?_⟩ hd
    have := hy j
    rw [dot_comm, dot_neg] at this
    have e : colDot A y j = dot y fun i => A i j := rfl
    grind
  · refine ⟨v, hv0, fun i => ?_, ?_⟩
    · have := hv i
      have e : colDot (fun j i => -A i j) v i = -dot (A i) v := by
        rw [dot_comm, ← dot_neg]; rfl
      grind
    · rw [dot_comm, dot_neg, dot_comm] at hvc; grind

/-- **Strong duality for a feasible and bounded problem.** -/
theorem strong_duality_bounded {m n : Nat} {A : Fin m → Vec n} {b : Vec m} {c : Vec n}
    (hp : ∃ x, Primal A b x) (hb : ∃ B, ∀ x, Primal A b x → dot c x ≤ B) :
    ∃ x y, PrimalOpt A b c x ∧ DualOpt A b c y ∧ dot c x = dot b y := by
  refine strong_duality hp (Classical.byContradiction fun hd => ?_)
  obtain ⟨v, hv0, hvA, hvc⟩ := exists_ray hd
  obtain ⟨x, hx⟩ := hp
  obtain ⟨B, hB⟩ := hb
  let s := (dot c v)⁻¹ * (B - dot c x + 1)
  have hle := hB x hx
  have hs : 0 ≤ s := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hvc)) (by grind)
  have := hB (fun j => x j + s * v j) ⟨fun j => by
      have := hx.1 j; have := Rat.mul_nonneg hs (hv0 j); grind, fun i => by
      rw [dot_add, dot_smul]
      have := hx.2 i
      have := Rat.mul_nonneg hs (show 0 ≤ -dot (A i) v by have := hvA i; grind)
      grind⟩
  rw [dot_add, dot_smul] at this
  have hc := Rat.inv_mul_cancel (dot c v) (by grind)
  have : s * dot c v = B - dot c x + 1 := by simp only [s]; grind
  grind

end DiscreteGeometryConvexity
