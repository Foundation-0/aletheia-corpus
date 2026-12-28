import DiscreteGeometryConvexity.Checker

/-!
# Soundness of the checker

`Valid` states what each kind of certificate means, in terms of convex hulls, linear systems, linear programs,
triangles and polygons. `check_sound` proves that every accepted certificate is valid.
-/

namespace DiscreteGeometryConvexity

/-! ## Meaning of the tests -/

theorem ensure_ok {b : Bool} {c : FaultCode} {k : CheckResult} : ensure b c k = .ok ↔ b = true ∧ k = .ok := by
  cases b <;> simp [ensure]

theorem need_good {b : Bool} {c : FaultCode} {k : Outcome} {s : State} :
    Outcome.need b c k = .good s ↔ b = true ∧ k = .good s := by
  cases b <;> simp [Outcome.need]

/-- An integer vector as a rational vector. -/
def castV {n : Nat} (f : Fin n → Int) : Vec n := fun i => (f i : Rat)

/-- The points or rows stored in a matrix. -/
def rowsQ (m n : Nat) (P : List (List Int)) : Fin m → Vec n := fun i => castV (mat P i)

/-- The rational vector `x / q`. -/
def scaled {n : Nat} (q : Int) (x : List Int) : Vec n := fun i => (q : Rat)⁻¹ * (ent x i : Rat)

theorem cast_isum : ∀ (n : Nat) (f : Fin n → Int), ((isum n f : Int) : Rat) = sum n fun i => (f i : Rat)
  | 0, _ => rfl
  | n + 1, f => by rw [isum, sum, Rat.intCast_add, cast_isum n]

theorem cast_isum_mul (n : Nat) (f g : Fin n → Int) :
    ((isum n (fun i => f i * g i) : Int) : Rat) = sum n fun i => (f i : Rat) * (g i : Rat) := by
  rw [cast_isum]; exact sum_congr fun i => Rat.intCast_mul _ _

theorem dot_scaled {n : Nat} (a : Fin n → Int) (q : Int) (x : List Int) :
    dot (castV a) (scaled q x) = (q : Rat)⁻¹ * ((isum n fun i => a i * ent x i : Int) : Rat) := by
  rw [cast_isum_mul, ← sum_mul_left]; exact sum_congr fun i => by simp only [castV, scaled]; grind

theorem inv_cast_pos {q : Int} (h : 0 < q) : (0 : Rat) < (q : Rat)⁻¹ := Rat.inv_pos.2 (Rat.intCast_pos.2 h)

theorem inv_cast_mul {q : Int} (h : 0 < q) (b : Rat) : (q : Rat)⁻¹ * (b * (q : Rat)) = b := by
  have h1 : (0 : Rat) < q := Rat.intCast_pos.2 h
  rw [Rat.mul_comm b, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul]

/-- `u ≤ b q` becomes `u / q ≤ b`. -/
theorem div_le_of {q u b : Int} (hq : 0 < q) (h : u ≤ b * q) : (q : Rat)⁻¹ * (u : Rat) ≤ (b : Rat) := by
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.2 h) (Rat.le_of_lt (inv_cast_pos hq))
  rwa [Rat.intCast_mul, inv_cast_mul hq] at this

theorem le_div_of {q u b : Int} (hq : 0 < q) (h : b * q ≤ u) : (b : Rat) ≤ (q : Rat)⁻¹ * (u : Rat) := by
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.2 h) (Rat.le_of_lt (inv_cast_pos hq))
  rwa [Rat.intCast_mul, inv_cast_mul hq] at this

theorem lt_div_of {q u b : Int} (hq : 0 < q) (h : b * q < u) : (b : Rat) < (q : Rat)⁻¹ * (u : Rat) := by
  have := Rat.mul_lt_mul_of_pos_left (Rat.intCast_lt_intCast.2 h) (inv_cast_pos hq)
  rwa [Rat.intCast_mul, inv_cast_mul hq] at this

/-! ## What the kinds mean -/

/-- Kind 1: the points with a positive weight in `l` and the other points have intersecting hulls. -/
def ValidRadon (d m : Nat) (l : List Int) (P : List (List Int)) : Prop :=
  (∃ j : Fin m, 0 < ent l j) ∧ (∃ j : Fin m, ¬ 0 < ent l j) ∧
  ∃ x : Vec d, InHullOn (rowsQ m d P) (fun j => 0 < ent l j) x ∧ InHullOn (rowsQ m d P) (fun j => ¬ 0 < ent l j) x

/-- Kind 2: no two disjoint sets of the points have intersecting hulls. -/
def ValidNoRadon (d m : Nat) (P : List (List Int)) : Prop :=
  ∀ S T : Fin m → Prop, (∀ j, ¬ (S j ∧ T j)) →
    ¬ ∃ x : Vec d, InHullOn (rowsQ m d P) S x ∧ InHullOn (rowsQ m d P) T x

/-- Kind 3: `x / q` lies in the hull of at most `d + 1` different points of the list. -/
def ValidCaratheodory (d m : Nat) (q : Int) (x : List Int) (P : List (List Int)) : Prop :=
  ∃ n, n ≤ d + 1 ∧ ∃ f : Fin n → Fin m, (∀ a b, f a = f b → a = b) ∧
    InHull (fun i => rowsQ m d P (f i)) (scaled q x)

/-- The half space `A i · x ≤ b i`. -/
def half (d n : Nat) (b : List Int) (A : List (List Int)) (i : Fin n) (x : Vec d) : Prop :=
  dot (rowsQ n d A i) x ≤ (ent b i : Rat)

/-- Kind 4: the half spaces have a common point. -/
def ValidHelly (d n : Nat) (b : List Int) (A : List (List Int)) : Prop := ∃ x : Vec d, ∀ i, half d n b A i x

/-- Kind 5: without any one of them the half spaces have a common point, all together they have none. -/
def ValidHellySharp (d n : Nat) (b : List Int) (A : List (List Int)) : Prop :=
  (∀ j, ∃ x : Vec d, ∀ i, i ≠ j → half d n b A i x) ∧ ¬ ∃ x : Vec d, ∀ i, half d n b A i x

/-- `A x = b` has a nonnegative rational solution. -/
def Solvable (m n : Nat) (b : List Int) (A : List (List Int)) : Prop :=
  ∃ x : Vec n, (∀ j, 0 ≤ x j) ∧ ∀ i : Fin m, sum n (fun j => x j * (mat A i j : Rat)) = (ent b i : Rat)

/-- Kind 9: `x / qx` and `y / qy` are optimal for the linear program and its dual, with equal values. -/
def ValidLP (m n : Nat) (qx qy : Int) (b c x y : List Int) (A : List (List Int)) : Prop :=
  PrimalOpt (rowsQ m n A) (castV (ent b)) (castV (ent c)) (scaled qx x) ∧
  DualOpt (rowsQ m n A) (castV (ent b)) (castV (ent c)) (scaled qy y) ∧
  dot (castV (ent (n := n) c)) (scaled qx x) = dot (castV (ent (n := m) b)) (scaled qy y)

/-- Kind 12: the cycle `(xs, ys)` bounds a region with a valid triangulation, its double area is `a2`, exactly
`i` lattice points are covered by the triangles without being on the list `(xs, ys)`, and Pick's formula holds. -/
def ValidPick (a2 i : Int) (xs ys : List Int) : Prop :=
  ∃ int ts, Region (List.zipWith Pt.mk xs ys) int ts ∧ shoelace (List.zipWith Pt.mk xs ys) = a2 ∧
    (int.length : Int) = i ∧ a2 = 2 * i + (List.zipWith Pt.mk xs ys).length - 2 ∧
    (∀ p, (∃ t, t ∈ ts ∧ t.Has p) ↔ p ∈ List.zipWith Pt.mk xs ys ++ int) ∧
    (List.zipWith Pt.mk xs ys ++ int).Nodup ∧ ts.Pairwise Apart

/-- Kind 14: the hull of the points, the hull of the cycle, and the intersection of the half planes of its edges
agree, and the cycle has double area `a2`. -/
def ValidHull (m k : Nat) (a2 : Int) (idx : List Int) (P : List (List Int)) : Prop :=
  (∀ q : Vec 2, (InHull (fun j : Fin m => (ptAt P j.1).toVec) q ↔
      InHull (fun i : Fin k => (ptAt P (ent idx i).toNat).toVec) q) ∧
    (InHull (fun j : Fin m => (ptAt P j.1).toVec) q ↔
      ∀ i : Fin k, 0 ≤ orientQ (ptAt P (ent idx i).toNat).toVec (ptAt P (ent idx (nxt i)).toNat).toVec q)) ∧
  shoelace (idx.map fun i => ptAt P i.toNat) = a2

/-- **The meaning of a certificate.** -/
def Valid (p : CertPkg) : Prop :=
  match p.kind with
  | 1 => match p.fields with
    | [d, m] :: l :: _ :: P => ValidRadon d.toNat m.toNat l P
    | _ => False
  | 2 => match p.fields with
    | [d, m] :: _ :: _ :: M => ValidNoRadon d.toNat m.toNat (M.drop m.toNat)
    | _ => False
  | 3 => match p.fields with
    | [d, m, _, q] :: x :: _ :: _ :: P => ValidCaratheodory d.toNat m.toNat q x P
    | _ => False
  | 4 => match p.fields with
    | [d, n] :: b :: _ :: M => ValidHelly d.toNat n.toNat b (M.take n.toNat)
    | _ => False
  | 5 => match p.fields with
    | [d, n] :: b :: _ :: _ :: M => ValidHellySharp d.toNat n.toNat b (M.take n.toNat)
    | _ => False
  | 6 => match p.fields with
    | [m, n, _] :: b :: _ :: A => Solvable m.toNat n.toNat b A
    | _ => False
  | 7 => match p.fields with
    | [m, n] :: b :: _ :: A => ¬ Solvable m.toNat n.toNat b A
    | _ => False
  | 8 => match p.fields with
    | [d, m, q, _] :: _ :: x :: P => ¬ InHull (rowsQ m.toNat d.toNat P) (scaled q x)
    | _ => False
  | 9 => match p.fields with
    | [m, n, qx, qy] :: b :: c :: x :: y :: A => ValidLP m.toNat n.toNat qx qy b c x y A
    | _ => False
  | 10 => match p.fields with
    | [[ax, ay, bx, by', cx, cy]] => orient ⟨ax, ay⟩ ⟨bx, by'⟩ ⟨cx, cy⟩ ≠ 0 ∧ Elementary ⟨ax, ay⟩ ⟨bx, by'⟩ ⟨cx, cy⟩
    | _ => False
  | 11 => match p.fields with
    | [[ax, ay, bx, by', cx, cy], [px, py]] =>
        InTriangle ⟨ax, ay⟩ ⟨bx, by'⟩ ⟨cx, cy⟩ ⟨px, py⟩ ∧ ¬ Elementary ⟨ax, ay⟩ ⟨bx, by'⟩ ⟨cx, cy⟩
    | _ => False
  | 12 => match p.fields with
    | [a2, i] :: xs :: ys :: _ => ValidPick a2 i xs ys
    | _ => False
  | 13 => match p.fields with
    | [[r, i, b, v]] => HasCounts (reeve r) i.toNat b.toNat ∧ vol6 (reeve r) = v
    | _ => False
  | 14 => match p.fields with
    | [m, k, a2] :: idx :: P => ValidHull m.toNat k.toNat a2 idx P
    | _ => False
  | _ => False

/-! ## Soundness of each kind -/

theorem radon_sound {d m : Nat} {l r : List Int} {P : List (List Int)} (h : checkRadon d m l r P = .ok) :
    ValidRadon d m l P := by
  simp only [checkRadon, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hnn, ⟨hs, he⟩, hdis, hp, _⟩ := h
  let c : Fin m → Rat := fun j => (ent l j : Rat) - (ent r j : Rat)
  have hpos : ∀ j, 0 < c j ↔ 0 < ent l j := fun j => by
    have h1 := hnn j
    simp only [c, ← Rat.intCast_sub, Rat.intCast_pos]
    rcases hdis j with e | e <;> omega
  have hsum : sum m c = 0 := by
    rw [sum_sub, ← cast_isum, ← cast_isum, he]; grind
  have hne : ∃ j, c j ≠ 0 := by
    refine Classical.byContradiction fun g => ?_
    have h0 : ∀ j, (ent l j : Rat) = 0 := fun j => by
      have e : c j = 0 := Classical.byContradiction fun e => g ⟨j, e⟩
      simp only [c, ← Rat.intCast_sub, Rat.intCast_eq_zero_iff] at e
      rw [Rat.intCast_eq_zero_iff]
      rcases hdis j with e' | e' <;> omega
    have := cast_isum m (ent l)
    rw [sum_eq_zero h0, Rat.intCast_eq_zero_iff] at this
    omega
  have hd : AffDep (rowsQ m d P) c := by
    refine ⟨⟨hne, fun k => ?_⟩, hsum⟩
    have e := congrArg (fun z : Int => (z : Rat)) (hp k)
    simp only [colSum, cast_isum_mul] at e
    have : sum m (fun j => c j * rowsQ m d P j k)
        = sum m (fun j => (ent l j : Rat) * (mat P j k : Rat)) - sum m (fun j => (ent r j : Rat) * (mat P j k : Rat)) := by
      rw [← sum_sub]; exact sum_congr fun j => by simp only [c, rowsQ, castV]; grind
    rw [this, e]; grind
  have := radon_of_affDep hd
  simpa only [ValidRadon, hpos] using this

theorem noRadon_sound {d m : Nat} {s α : List Int} {W P : List (List Int)} (h : checkNoRadon d m s α W P = .ok) :
    ValidNoRadon d m P := by
  simp only [checkNoRadon, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hs, ha, _⟩ := h
  intro S T hST
  refine no_radon_of_unique (fun l r x hl hr j => ?_) hST
  have key : ∀ l : Fin m → Rat, AffComb (rowsQ m d P) l x →
      (ent s j : Rat) * l j = dot (rowsQ m d W j) x + (ent α j : Rat) := fun l hl => by
    have h1 : dot (rowsQ m d W j) x = sum m fun i => l i * dot (rowsQ m d W j) (rowsQ m d P i) := by
      rw [← dot_sum]; exact sum_congr fun k => congrArg (_ * ·) (hl.2 k).symm
    have h2 : (ent α j : Rat) = sum m fun i => l i * (ent α j : Rat) := by
      rw [sum_mul_right, hl.1, Rat.one_mul]
    rw [h1, h2, ← sum_add, sum_single j]
    · have e := congrArg (fun z : Int => (z : Rat)) (ha j j)
      simp only [↓reduceIte, Rat.intCast_add, rowDot, cast_isum_mul] at e
      rw [← Rat.mul_add]
      show _ = l j * (dot (rowsQ m d W j) (rowsQ m d P j) + _)
      rw [show dot (rowsQ m d W j) (rowsQ m d P j) + (ent α j : Rat) = (ent s j : Rat) from e, Rat.mul_comm]
    · intro i hi
      have hji : ¬ j = i := fun e => hi e.symm
      have e := congrArg (fun z : Int => (z : Rat)) (ha j i)
      simp only [hji, ↓reduceIte, Rat.intCast_add, rowDot, cast_isum_mul, Rat.intCast_zero] at e
      rw [← Rat.mul_add]
      rw [show dot (rowsQ m d W j) (rowsQ m d P i) + (ent α j : Rat) = 0 from e, Rat.mul_zero]
  have hp : (0 : Rat) < (ent s j : Rat) := Rat.intCast_pos.2 (hs j)
  have e := (key l hl).trans (key r hr).symm
  have : (ent s j : Rat)⁻¹ * ((ent s j : Rat) * l j) = (ent s j : Rat)⁻¹ * ((ent s j : Rat) * r j) := by rw [e]
  rwa [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.one_mul] at this

theorem caratheodory_sound {d m k : Nat} {q : Int} {x idx l : List Int} {P : List (List Int)}
    (h : checkCaratheodory d m k q x idx l P = .ok) : ValidCaratheodory d m q x P := by
  simp only [checkCaratheodory, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hk, hq, hr, hd, hl, hs, hp, _⟩ := h
  refine ⟨k, hk, fun i => ⟨(ent idx i).toNat, by have := hr i; omega⟩, fun a b e => hd a b ?_, ?_⟩
  · have := congrArg Fin.val e
    have := hr a; have := hr b
    simp only at *; omega
  · have hs' : sum k (fun i => (ent l i : Rat)) = q := by rw [← cast_isum, hs]
    have hq' : (0 : Rat) < (q : Rat) := Rat.intCast_pos.2 hq
    have := convComb_normalize (p := fun i : Fin k => rowsQ m d P ⟨(ent idx i).toNat, by have := hr i; omega⟩)
      (l := fun i => (ent l i : Rat)) (fun i => Rat.intCast_nonneg.2 (hl i)) (by rw [hs']; exact hq')
    rw [hs'] at this
    refine ⟨_, cast (congrArg _ ?_) this⟩
    funext c
    rw [scaled, ← hp c, cast_isum]
    exact congrArg _ (sum_congr fun i => (Rat.intCast_mul _ _).symm)

theorem half_convex (d n : Nat) (b : List Int) (A : List (List Int)) (i : Fin n) : Convex (half d n b A i) := by
  intro x y t hx hy h0 h1
  simp only [half] at *
  rw [dot_add, dot_smul, dot_smul]
  have h2 := Rat.mul_nonneg h0 (show 0 ≤ (ent b i : Rat) - dot (rowsQ n d A i) x by grind)
  have h3 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ (ent b i : Rat) - dot (rowsQ n d A i) y by grind)
  grind

theorem witnesses_ok {d n : Nat} {b q : List Int} {A X : List (List Int)} (hq : ∀ j : Fin n, 0 < ent q j)
    (h : witnesses d n b q A X = true) (j i : Fin n) (hij : i ≠ j) :
    half d n b A i (fun k => (ent q j : Rat)⁻¹ * (mat X j k : Rat)) := by
  simp only [witnesses, decide_eq_true_eq] at h
  have := div_le_of (hq j) (h j i hij)
  rw [rowDot, cast_isum_mul, ← sum_mul_left] at this
  refine cast (congrArg (· ≤ _) (sum_congr fun k => ?_)) this
  simp only [rowsQ, castV]; grind

theorem helly_sound {d n : Nat} {b q : List Int} {A X : List (List Int)} (h : checkHelly d n b q A X = .ok) :
    ValidHelly d n b A := by
  simp only [checkHelly, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hn, hq, hw, _⟩ := h
  exact helly_step hn (half_convex d n b A) _ (witnesses_ok hq hw)

theorem hellySharp_sound {d n : Nat} {b q y : List Int} {A X : List (List Int)}
    (h : checkHellySharp d n b q y A X = .ok) : ValidHellySharp d n b A := by
  simp only [checkHellySharp, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hq, hw, hy, ⟨h0, hneg⟩, _⟩ := h
  refine ⟨fun j => ⟨_, witnesses_ok hq hw j⟩, ?_⟩
  rintro ⟨x, hx⟩
  have h1 := sum_le fun i => Rat.mul_le_mul_of_nonneg_left (hx i) (Rat.intCast_nonneg.2 (hy i))
  have h2 : sum n (fun i => (ent y i : Rat) * dot (rowsQ n d A i) x) = 0 := by
    refine (dot_transpose (rowsQ n d A) x fun i => (ent y i : Rat)).trans (sum_eq_zero fun k => ?_)
    have e := congrArg (fun z : Int => (z : Rat)) (h0 k)
    simp only [colSum, cast_isum_mul, Rat.intCast_zero] at e
    show sum n (fun i => (ent y i : Rat) * (mat A i k : Rat)) * x k = 0
    rw [e, Rat.zero_mul]
  have h3 : ((isum n fun i => ent b i * ent y i : Int) : Rat) = sum n fun i => (ent y i : Rat) * (ent b i : Rat) := by
    rw [cast_isum_mul]; exact sum_congr fun i => Rat.mul_comm _ _
  rw [h2, ← h3] at h1
  have := Rat.intCast_nonneg.1 h1
  omega

theorem farkasPrimal_sound {m n : Nat} {q : Int} {b x : List Int} {A : List (List Int)}
    (h : checkFarkasPrimal m n q b x A = .ok) : Solvable m n b A := by
  simp only [checkFarkasPrimal, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hq, hx, hA, _⟩ := h
  refine ⟨scaled q x, fun j => Rat.mul_nonneg (Rat.le_of_lt (inv_cast_pos hq)) (Rat.intCast_nonneg.2 (hx j)), fun i => ?_⟩
  have e := congrArg (fun z : Int => (z : Rat)) (hA i)
  simp only [rowDot, cast_isum_mul, Rat.intCast_mul] at e
  rw [← inv_cast_mul hq (ent b i : Rat), ← e, ← sum_mul_left]
  exact sum_congr fun j => by simp only [scaled]; grind

theorem farkasDual_sound {m n : Nat} {b y : List Int} {A : List (List Int)}
    (h : checkFarkasDual m n b y A = .ok) : ¬ Solvable m n b A := by
  simp only [checkFarkasDual, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hn, hb, _⟩ := h
  refine fun hs => farkas_exclusive (fun j i => (mat A i j : Rat)) (castV (ent b)) ⟨hs, castV (ent y), fun j => ?_, ?_⟩
  · have := Rat.intCast_nonneg.2 (hn j)
    rwa [colSum, cast_isum_mul] at this
  · have := Rat.intCast_neg_iff.2 hb
    rwa [cast_isum_mul] at this

theorem separation_sound {d m : Nat} {q α : Int} {a x : List Int} {P : List (List Int)}
    (h : checkSeparation d m q α a x P = .ok) : ¬ InHull (rowsQ m d P) (scaled q x) := by
  simp only [checkSeparation, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hq, hp, hx, _⟩ := h
  refine (separation _ _).2 ⟨castV (ent a), (α : Rat), fun j => ?_, ?_⟩
  · have := Rat.intCast_le_intCast.2 (hp j)
    rwa [cast_isum_mul] at this
  · rw [dot_scaled]; exact lt_div_of hq hx

theorem lp_sound {m n : Nat} {qx qy : Int} {b c x y : List Int} {A : List (List Int)}
    (h : checkLP m n qx qy b c x y A = .ok) : ValidLP m n qx qy b c x y A := by
  simp only [checkLP, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, ⟨hqx, hqy⟩, ⟨hx, hy⟩, hA, hB, hv, _⟩ := h
  have px : Primal (rowsQ m n A) (castV (ent b)) (scaled qx x) := by
    refine ⟨fun j => Rat.mul_nonneg (Rat.le_of_lt (inv_cast_pos hqx)) (Rat.intCast_nonneg.2 (hx j)), fun i => ?_⟩
    rw [rowsQ, dot_scaled]; exact div_le_of hqx (hA i)
  have dy : Dual (rowsQ m n A) (castV (ent c)) (scaled qy y) := by
    refine ⟨fun j => Rat.mul_nonneg (Rat.le_of_lt (inv_cast_pos hqy)) (Rat.intCast_nonneg.2 (hy j)), fun j => ?_⟩
    have := le_div_of hqy (hB j)
    rw [colSum, cast_isum_mul, ← sum_mul_left] at this
    refine cast (congrArg (_ ≤ ·) (sum_congr fun k => ?_)) this
    simp only [scaled, rowsQ, castV]; grind
  have he : dot (castV (ent (n := n) c)) (scaled qx x) = dot (castV (ent (n := m) b)) (scaled qy y) := by
    rw [dot_scaled, dot_scaled]
    have e := congrArg (fun z : Int => (z : Rat)) hv
    simp only [Rat.intCast_mul] at e
    have h1 := inv_cast_mul hqy ((qx : Rat)⁻¹ * ((isum n fun i => ent c i * ent x i : Int) : Rat))
    have h2 := inv_cast_mul hqx ((qy : Rat)⁻¹ * ((isum m fun i => ent b i * ent y i : Int) : Rat))
    rw [← h1, ← h2]; grind
  exact ⟨(optimal_of_eq px dy he).1, (optimal_of_eq px dy he).2, he⟩

theorem elementary_sound {a b c : Pt} (h : checkElementary a b c = .ok) : orient a b c ≠ 0 ∧ Elementary a b c := by
  simp only [checkElementary, ensure_ok, decide_eq_true_eq] at h
  exact ⟨h.1, (elementary_iff h.1).2 h.2.1⟩

theorem inTri_ok {a b c p : Pt} (hn : orient a b c ≠ 0) (h : inTri a b c p = true) : InTriangle a b c p := by
  simp only [inTri, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  by_cases g : 0 < orient a b c
  · simp only [g, ↓reduceIte, Int.one_mul] at h; exact (inTriangle_iff g p).2 h
  · simp only [g, ↓reduceIte] at h
    refine inTriangle_swap ((inTriangle_iff (by rw [orient_swap]; omega) p).2 ⟨?_, ?_, ?_⟩)
    · rw [show orient a c p = -orient c a p by simp only [orient]; grind]; omega
    · rw [show orient c b p = -orient b c p by simp only [orient]; grind]; omega
    · rw [show orient b a p = -orient a b p by simp only [orient]; grind]; omega

theorem extraPoint_sound {a b c p : Pt} (h : checkExtraPoint a b c p = .ok) :
    InTriangle a b c p ∧ ¬ Elementary a b c := by
  simp only [checkExtraPoint, ensure_ok, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, and_assoc] at h
  obtain ⟨hn, hp, h1, h2, h3, _⟩ := h
  have hp := inTri_ok hn hp
  exact ⟨hp, fun he => (he p hp).elim h1 fun g => g.elim h2 h3⟩

theorem step_sound {s s' : State} {l : List Int} (h : step s l = .good s') (hs : Region s.bd s.int s.ts) :
    Region s'.bd s'.int s'.ts := by
  unfold step at h
  split at h
  · rename_i r x y
    have hr := hs.rotate_by r.toNat
    split at h
    · rename_i a b L e
      rw [e] at hr
      simp only [need_good, decide_eq_true_eq, List.all_eq_true, Outcome.good.injEq] at h
      obtain ⟨h1, h2, h3, rfl⟩ := h
      exact hr.ear h1 h2 h3
    · simp at h
  · rename_i r
    have hr := hs.rotate_by r.toNat
    split at h
    · rename_i a b c L e
      rw [e] at hr
      simp only [need_good, decide_eq_true_eq, List.all_eq_true, Outcome.good.injEq] at h
      obtain ⟨h1, h3, rfl⟩ := h
      exact hr.fill h1 h3
    · simp at h
  · simp at h

theorem run_sound : ∀ {ls : List (List Int)} {s s' : State}, run s ls = .good s' → Region s.bd s.int s.ts →
    Region s'.bd s'.int s'.ts
  | [], s, s', h, hs => by simp only [run, Outcome.good.injEq] at h; exact h ▸ hs
  | l :: ls, s, s', h, hs => by
    rw [run] at h
    split at h
    · rename_i t ht; exact run_sound h (step_sound ht hs)
    · simp at h

theorem pick_sound {a2 i : Int} {xs ys : List Int} {a b c : Pt} {steps : List (List Int)}
    (h : checkPick a2 i xs ys a b c steps = .ok) : ValidPick a2 i xs ys := by
  simp only [checkPick, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, _, h1, h⟩ := h
  split at h
  · simp at h
  · rename_i s hs
    have hr := run_sound hs (Region.tri h1)
    simp only [ensure_ok, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hb, ha, hi, _⟩ := h
    rw [hb] at hr ha
    refine ⟨s.int, s.ts, hr, ha, hi, ?_, hr.lattice_points, hr.nodup, hr.apart⟩
    rw [← ha, ← hi]; exact hr.pick

theorem reeve_sound {r i b v : Int} (h : checkReeve r i b v = .ok) :
    HasCounts (reeve r) i.toNat b.toNat ∧ vol6 (reeve r) = v := by
  simp only [checkReeve, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨hr, hv, ⟨rfl, rfl⟩, _⟩ := h
  exact ⟨reeve_counts hr, hv⟩

theorem hull_sound {m k : Nat} {a2 : Int} {idx : List Int} {P : List (List Int)}
    (h : checkHull m k a2 idx P = .ok) : ValidHull m k a2 idx P := by
  simp only [checkHull, ensure_ok, decide_eq_true_eq] at h
  obtain ⟨_, hk, hr, ht, hl, ha, _⟩ := h
  refine ⟨fun q => ?_, ha⟩
  refine hull_certificate (by omega) (fun j : Fin m => (ptAt P j.1).toVec)
    (fun i : Fin k => ⟨(ent idx i).toNat, by have := hr i; omega⟩) (fun i => ?_) (fun i j => ?_) q
  · rw [orientQ_toVec]; exact Rat.intCast_pos.2 (ht i)
  · rw [orientQ_toVec]; exact Rat.intCast_nonneg.2 (hl i j)

/-- **Soundness.** Every accepted certificate is valid. -/
theorem check_sound (p : CertPkg) (h : check p = .ok) : Valid p := by
  obtain ⟨k, f⟩ := p
  unfold check at h
  unfold Valid
  split at h <;> first
    | (split at h <;> try exact absurd h (by simp))
    | exact absurd h (by simp)
  all_goals
    dsimp only at *
    subst_vars
  · exact radon_sound (ensure_ok.1 h).2
  · exact noRadon_sound (ensure_ok.1 h).2
  · exact caratheodory_sound (ensure_ok.1 h).2
  · exact helly_sound (ensure_ok.1 h).2
  · exact hellySharp_sound (ensure_ok.1 h).2
  · exact farkasPrimal_sound (ensure_ok.1 h).2
  · exact farkasDual_sound (ensure_ok.1 h).2
  · exact separation_sound (ensure_ok.1 h).2
  · exact lp_sound (ensure_ok.1 h).2
  · exact elementary_sound h
  · exact extraPoint_sound h
  · exact pick_sound h
  · exact reeve_sound h
  · exact hull_sound (ensure_ok.1 h).2

/-- A refused certificate gives no statement: the verdict code is zero exactly for accepted ones. -/
theorem code_eq_zero {r : CheckResult} : r.code = 0 ↔ r = .ok := by
  cases r with
  | ok => simp [CheckResult.code]
  | fault c => cases c <;> simp [CheckResult.code, FaultCode.code]

/-- Different faults have different codes. -/
theorem code_injective : ∀ a b : CheckResult, a.code = b.code → a = b := by
  have key : ∀ a b : FaultCode, a.code = b.code → a = b := by intro a b; cases a <;> cases b <;> simp [FaultCode.code]
  intro a b h
  cases a with
  | ok => exact (code_eq_zero.1 h.symm).symm
  | fault a =>
    cases b with
    | ok => exact code_eq_zero.1 h
    | fault b => exact congrArg _ (key a b h)

/-- A row pairs a certificate with the verdict code of the Python program. -/
def rowOk (r : Nat × List (List Int) × Nat) : Bool := (check ⟨r.1, r.2.1⟩).code == r.2.2

end DiscreteGeometryConvexity
