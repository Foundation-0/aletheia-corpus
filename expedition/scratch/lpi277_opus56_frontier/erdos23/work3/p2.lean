
/-! ## Checked certificate blocks -/

/-- One root type: its code, the start of its table, its table width, the scale `c`, a weighted
Gram list `(D, b, L)` (fields of `L` have width `b` and offset `2 ^ (b - 1)`) and its rooted cuts
`(weight, states)`, where states 0, 1, 2 mean side probabilities 0, 1/2, 1. -/
structure Blk where
  t : Nat
  base : Nat
  w : Nat
  c : Nat
  gram : List (Nat × Nat × Nat)
  cuts : List (Nat × Nat)

/-- Four times the probability that independent points in states `a`, `b` are on the same side. -/
def qn (a b : Nat) : Nat := Nat.add (Nat.mul a b) (Nat.mul (Nat.sub 2 a) (Nat.sub 2 b))
def st (s i : Nat) : Nat := fld 2 s i
def cutK (cuts : List (Nat × Nat)) (i j : Nat) : Nat :=
  match cuts with
  | [] => 0
  | (lam, s) :: r => Nat.add (Nat.mul lam (qn (st s i) (st s j))) (cutK r i j)
def lamSum (cuts : List (Nat × Nat)) : Nat :=
  match cuts with
  | [] => 0
  | (lam, _) :: r => Nat.add lam (lamSum r)
def off (b : Nat) : Nat := Nat.pow 2 (Nat.pred b)
def gX (G : List (Nat × Nat × Nat)) (i j : Nat) : Nat :=
  match G with
  | [] => 0
  | (D, b, L) :: r => Nat.add (Nat.mul D (Nat.mul (off b) (Nat.add (fld b L i) (fld b L j)))) (gX r i j)
def gY (G : List (Nat × Nat × Nat)) (i j : Nat) : Nat :=
  match G with
  | [] => 0
  | (D, b, L) :: r =>
    Nat.add (Nat.mul D (Nat.add (Nat.mul (fld b L i) (fld b L j)) (Nat.mul (off b) (off b)))) (gY r i j)
/-- The Gram form `Σ D (L_i - o) (L_j - o)`. -/
def gP (G : List (Nat × Nat × Nat)) (i j : Nat) : Int :=
  match G with
  | [] => 0
  | (D, b, L) :: r =>
    (D : Int) * (((fld b L i : Nat) - (off b : Nat) : Int) * ((fld b L j : Nat) - (off b : Nat) : Int)) + gP r i j

theorem gP_eq (G : List (Nat × Nat × Nat)) (i j : Nat) : gP G i j = (gY G i j : Int) - (gX G i j : Int) := by
  induction G with
  | nil => rfl
  | cons g r ih =>
    obtain ⟨D, b, L⟩ := g
    simp only [gP, gX, gY, Nat.add_eq, Nat.mul_eq, Int.natCast_add, Int.natCast_mul, ih]
    grind

theorem gP_sum {β : Type} (G : List (Nat × Nat × Nat)) (l : List β) (ι : β → Nat) :
    0 ≤ lsum l fun x => lsum l fun y => gP G (ι x) (ι y) := by
  induction G with
  | nil => simp only [gP, lsum_zero]; exact Int.le_refl 0
  | cons g r ih =>
    obtain ⟨D, b, L⟩ := g
    simp only [gP, lsum_add, lsum_mul]
    rw [lsum_mul_lsum l fun x => ((fld b L (ι x) : Nat) - (off b : Nat) : Int)]
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (sq_nonneg _)) ih

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => and (p n) (allB n p)
theorem allB_spec {n : Nat} {p : Nat → Bool} (h : allB n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [allB, Bool.and_eq_true] at h
    by_cases e : i = n
    · rw [e]; exact h.1
    · exact ih h.2 i (by omega)

/-- `c * (v - OFF + 8 * lam) = gP G i j`, written in natural numbers. -/
def gramOk (c lam v : Nat) (G : List (Nat × Nat × Nat)) (i j : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.mul c (Nat.add v (Nat.mul 8 lam))) (gX G i j)) (Nat.add (Nat.mul c OFF) (gY G i j))

theorem gramOk_spec {c lam v : Nat} {G : List (Nat × Nat × Nat)} {i j : Nat} (h : gramOk c lam v G i j = true) :
    (c : Int) * ((v : Int) - OFF + 8 * lam) = gP G i j := by
  have h1 := Nat.eq_of_beq_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq] at h1
  have h2 : ((c * (v + 8 * lam) + gX G i j : Nat) : Int) = ((c * OFF + gY G i j : Nat) : Int) := by rw [h1]
  simp only [Int.natCast_add, Int.natCast_mul] at h2
  rw [gP_eq]
  grind

/-- Everything that is checked about a root type. -/
def blkOk (T : Tables) (kap : Nat) (B : Blk) : Bool :=
  and (Nat.blt 0 B.c) <|
  and (allB 27 fun i => and (Nat.blt (colAt B.t i T) B.w)
    (Nat.beq (rowAt B.t i T) (Nat.add B.base (Nat.mul 2 (Nat.mul B.w (colAt B.t i T)))))) <|
  and (allB B.w fun i => (B.cuts.all fun s => Nat.ble (st s.2 i) 2)) <|
  allB B.w fun i => allB B.w fun j =>
    and (gramOk B.c (lamSum B.cuts) (fld 42 T.val (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j)))) B.gram i j)
      (Nat.beq (fld 42 T.val (Nat.succ (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j)))))
        (Nat.add (fld 42 T.val (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j))))
          (Nat.mul kap (cutK B.cuts i j))))

theorem blk_value {T : Tables} {kap : Nat} {B : Blk} (h : blkOk T kap B = true) {i j e : Nat}
    (hi : i < 27) (hj : j < 27) (he : e ≤ 1) :
    ∃ v : Int, (B.c : Int) * v = gP B.gram (colAt B.t i T) (colAt B.t j T) ∧
      (hr T B.t i j e : Int) - OFF
        = v - 8 * lamSum B.cuts + e * (kap * cutK B.cuts (colAt B.t i T) (colAt B.t j T) : Nat) := by
  simp only [blkOk, Bool.and_eq_true] at h
  obtain ⟨_, h1, _, h3⟩ := h
  have a1 := allB_spec h1 i hi
  have a2 := allB_spec h1 j hj
  simp only [Bool.and_eq_true] at a1 a2
  have b1 : colAt B.t i T < B.w := Nat.le_of_ble_eq_true a1.1
  have b2 : colAt B.t j T < B.w := Nat.le_of_ble_eq_true a2.1
  have b3 := Nat.eq_of_beq_eq_true a1.2
  have c1 := allB_spec (allB_spec h3 _ b1) _ b2
  simp only [Bool.and_eq_true] at c1
  have d1 := gramOk_spec c1.1
  have d2 := Nat.eq_of_beq_eq_true c1.2
  refine ⟨_, d1, ?_⟩
  unfold hr
  rw [b3]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one] at d2 ⊢
  have e01 : e = 0 ∨ e = 1 := by omega
  rcases e01 with e0 | e0
  · subst e0
    have : B.base + 2 * (B.w * colAt B.t i T) + (2 * colAt B.t j T + 0)
        = B.base + 2 * (B.w * colAt B.t i T + colAt B.t j T) := by omega
    rw [this]; simp
  · subst e0
    have : B.base + 2 * (B.w * colAt B.t i T) + (2 * colAt B.t j T + 1)
        = B.base + 2 * (B.w * colAt B.t i T + colAt B.t j T) + 1 := by omega
    rw [this, d2]
    generalize kap * cutK B.cuts (colAt B.t i T) (colAt B.t j T) = z
    simp only [Int.natCast_add]
    omega

section Blocks
variable {α : Type}

/-- The hypothesis delivered by the rounding argument: every assignment of states has large cost. -/
def Costly (l : List α) (C : α → α → Nat) (kap : Nat) : Prop :=
  ∀ s : α → Nat, (∀ x, s x ≤ 2) →
    8 * ((l.length : Int) * l.length) + 1 ≤
      kap * lsum l fun x => lsum l fun y => ((C x y % 2 * qn (s x) (s y) : Nat) : Int)

theorem cuts_sum {l : List α} {C : α → α → Nat} {kap : Nat} (H : Costly l C kap) (ι : α → Nat)
    (cuts : List (Nat × Nat)) (h : ∀ p, p ∈ cuts → ∀ x, st p.2 (ι x) ≤ 2) :
    (lamSum cuts : Int) * (8 * ((l.length : Int) * l.length) + 1) ≤
      kap * lsum l fun x => lsum l fun y => ((C x y % 2 * cutK cuts (ι x) (ι y) : Nat) : Int) := by
  induction cuts with
  | nil => simp [cutK, lamSum, lsum_zero]
  | cons p r ih =>
    obtain ⟨lam, s⟩ := p
    have h1 := H (fun x => st s (ι x)) (h (lam, s) (by simp))
    have h2 := ih fun p hp => h p (by simp [hp])
    have h3 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg lam)
    have e : (lsum l fun x => lsum l fun y => ((C x y % 2 * cutK ((lam, s) :: r) (ι x) (ι y) : Nat) : Int))
        = lam * (lsum l fun x => lsum l fun y => ((C x y % 2 * qn (st s (ι x)) (st s (ι y)) : Nat) : Int))
          + lsum l fun x => lsum l fun y => ((C x y % 2 * cutK r (ι x) (ι y) : Nat) : Int) := by
      rw [← lsum_mul, ← lsum_add]
      apply lsum_ext; intro x
      rw [← lsum_mul, ← lsum_add]
      apply lsum_ext; intro y
      simp only [cutK, Nat.add_eq, Nat.mul_eq, Int.natCast_mul, Int.natCast_add]
      grind
    rw [e]
    simp only [lamSum, Nat.add_eq, Int.natCast_add, Int.add_mul, Int.mul_add] at *
    have e2 : ∀ X : Int, (kap : Int) * (lam * X) = lam * (kap * X) := fun X => by grind
    rw [e2]
    omega

theorem c3_lt {a b c : Nat} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) : c3 a b c < 27 := by
  simp only [c3, Nat.add_eq, Nat.mul_eq]; omega

/-- The rooted part of the row, summed over the two free points, is at least the cut weight. -/
theorem rooted_sum {T : Tables} {kap : Nat} {B : Blk} (hB : blkOk T kap B = true)
    {l : List α} {C : α → α → Nat} (hC : ∀ x y, C x y ≤ 2) (H : Costly l C kap) (a b c : α) :
    (lamSum B.cuts : Int) ≤ lsum l fun x => lsum l fun y =>
      (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF := by
  let ι : α → Nat := fun x => colAt B.t (c3 (C x a) (C x b) (C x c)) T
  have hlt : ∀ x, c3 (C x a) (C x b) (C x c) < 27 := fun x => c3_lt (hC _ _) (hC _ _) (hC _ _)
  have hb := hB
  simp only [blkOk, Bool.and_eq_true] at hb
  obtain ⟨hc, h1, h2, _⟩ := hb
  have hc0 : (0 : Int) < B.c := by
    have : 0 < B.c := Nat.le_of_ble_eq_true hc
    omega
  have hι : ∀ x, ι x < B.w := fun x => by
    have := allB_spec h1 _ (hlt x)
    simp only [Bool.and_eq_true] at this
    exact Nat.le_of_ble_eq_true this.1
  have hs : ∀ p, p ∈ B.cuts → ∀ x, st p.2 (ι x) ≤ 2 := fun p hp x =>
    Nat.le_of_ble_eq_true (List.all_eq_true.mp (allB_spec h2 _ (hι x)) p hp)
  have hcut := cuts_sum H ι B.cuts hs
  let V : α → α → Int := fun x y =>
    (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF
      + 8 * lamSum B.cuts - kap * ((C x y % 2 * cutK B.cuts (ι x) (ι y) : Nat) : Int)
  have hV : ∀ x y, (B.c : Int) * V x y = gP B.gram (ι x) (ι y) := by
    intro x y
    obtain ⟨v, v1, v2⟩ := blk_value hB (e := Nat.mod (C x y) 2) (hlt x) (hlt y)
      (by have := Nat.mod_lt (C x y) (show 0 < 2 by omega); show C x y % 2 ≤ 1; omega)
    have : V x y = v := by
      show (_ : Int) - OFF + 8 * lamSum B.cuts - _ = v
      rw [v2]
      have : (Nat.mod (C x y) 2) = C x y % 2 := rfl
      rw [this]
      simp only [Int.natCast_mul]
      grind
    rw [this]; exact v1
  have hpos : 0 ≤ lsum l fun x => lsum l fun y => V x y := by
    have h3 : 0 ≤ (B.c : Int) * lsum l fun x => lsum l fun y => V x y := by
      rw [← lsum_mul, lsum_ext l _ (fun x => lsum l fun y => gP B.gram (ι x) (ι y)) fun x => by
        rw [← lsum_mul]; exact lsum_ext _ _ _ fun y => hV x y]
      exact gP_sum _ _ _
    exact Int.nonneg_of_mul_nonneg_right h3 hc0
  have e : (lsum l fun x => lsum l fun y =>
      (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF)
      = (lsum l fun x => lsum l fun y => V x y)
        + (kap * (lsum l fun x => lsum l fun y => ((C x y % 2 * cutK B.cuts (ι x) (ι y) : Nat) : Int))
          + (l.length : Int) * ((l.length : Int) * (-(8 * lamSum B.cuts)))) := by
    rw [← lsum_const l ((l.length : Int) * (-(8 * lamSum B.cuts))), ← lsum_mul, ← lsum_add, ← lsum_add]
    apply lsum_ext; intro x
    rw [← lsum_const l (-(8 * (lamSum B.cuts : Int))), ← lsum_mul, ← lsum_add, ← lsum_add]
    apply lsum_ext; intro y
    show _ = (_ : Int) - OFF + 8 * lamSum B.cuts - _ + _
    omega
  rw [e]
  have e2 : (l.length : Int) * ((l.length : Int) * (-(8 * lamSum B.cuts)))
      = -(lamSum B.cuts * (8 * ((l.length : Int) * l.length))) := by grind
  rw [e2]
  rw [Int.mul_add, Int.mul_one] at hcut
  omega

/-- Root types without a block must have constant rows. -/
def restOk (T : Tables) (blocks : List Blk) : Bool :=
  and (and (Nat.beq (fld 42 T.val 0) OFF) (Nat.beq (fld 42 T.val 1) OFF)) <|
  allB 27 fun t => or (blocks.any fun B => Nat.beq B.t t)
    (allB 27 fun i => and (Nat.beq (rowAt t i T) 0) (Nat.beq (colAt t i T) 0))

theorem rooted_nonneg {T : Tables} {kap : Nat} {blocks : List Blk} (hB : ∀ B, B ∈ blocks → blkOk T kap B = true)
    (hr0 : restOk T blocks = true) {l : List α} {C : α → α → Nat} (hC : ∀ x y, C x y ≤ 2)
    (H : Costly l C kap) (a b c : α) :
    0 ≤ lsum l fun x => lsum l fun y => (hr T (c3 (C a b) (C a c) (C b c))
      (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF := by
  simp only [restOk, Bool.and_eq_true] at hr0
  obtain ⟨⟨z0, z1⟩, h1⟩ := hr0
  have h2 := allB_spec h1 _ (c3_lt (hC a b) (hC a c) (hC b c))
  rcases (Bool.or_eq_true _ _).mp h2 with h3 | h3
  · obtain ⟨B, m1, m2⟩ := List.any_eq_true.mp h3
    have m3 := Nat.eq_of_beq_eq_true m2
    have := rooted_sum (hB B m1) hC H a b c
    rw [m3] at this
    omega
  · have hlt : ∀ x, c3 (C x a) (C x b) (C x c) < 27 := fun x => c3_lt (hC _ _) (hC _ _) (hC _ _)
    apply Int.le_of_eq
    symm
    rw [lsum_ext l _ (fun _ => 0), lsum_zero]
    intro x
    rw [lsum_ext l _ (fun _ => 0), lsum_zero]
    intro y
    have k1 := allB_spec h3 _ (hlt x)
    have k2 := allB_spec h3 _ (hlt y)
    simp only [Bool.and_eq_true] at k1 k2
    unfold hr
    rw [Nat.eq_of_beq_eq_true k1.1, Nat.eq_of_beq_eq_true k2.2]
    have : (Nat.mod (C x y) 2) = 0 ∨ (Nat.mod (C x y) 2) = 1 := by
      show C x y % 2 = 0 ∨ C x y % 2 = 1
      omega
    rcases this with e | e <;> rw [e]
    · show ((fld 42 T.val 0 : Nat) : Int) - OFF = 0
      rw [Nat.eq_of_beq_eq_true z0]; omega
    · show ((fld 42 T.val 1 : Nat) : Int) - OFF = 0
      rw [Nat.eq_of_beq_eq_true z1]; omega

/-- The one-root block. -/
def oneOk (T : Tables) (B : Blk) : Bool :=
  and (Nat.blt 0 B.c) <| and (Nat.beq B.w T.oneW) <|
  and (allB 27 fun i => Nat.blt (fld 5 T.oneIdx i) B.w) <|
  allB B.w fun i => allB B.w fun j =>
    gramOk B.c 0 (fld 42 T.oneVal (Nat.add (Nat.mul B.w i) j)) B.gram i j

theorem one_nonneg {T : Tables} {B : Blk} (hB : oneOk T B = true) {l : List α} {C : α → α → Nat}
    (hC : ∀ x y, C x y ≤ 2) (a : α) :
    0 ≤ lsum l fun b => lsum l fun c => lsum l fun x => lsum l fun y =>
      (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF := by
  simp only [oneOk, Bool.and_eq_true] at hB
  obtain ⟨hc, hw, h1, h2⟩ := hB
  have hc0 : (0 : Int) < B.c := by
    have : 0 < B.c := Nat.le_of_ble_eq_true hc
    omega
  let ι : α × α → Nat := fun p => fld 5 T.oneIdx (c3 (C a p.1) (C a p.2) (C p.1 p.2))
  have hι : ∀ p, ι p < B.w := fun p =>
    Nat.le_of_ble_eq_true (allB_spec h1 _ (c3_lt (hC _ _) (hC _ _) (hC _ _)))
  let V : α × α → α × α → Int := fun p q =>
    (ho T (c3 (C a p.1) (C a p.2) (C p.1 p.2)) (c3 (C a q.1) (C a q.2) (C q.1 q.2)) : Int) - OFF
  have hV : ∀ p q, (B.c : Int) * V p q = gP B.gram (ι p) (ι q) := by
    intro p q
    have k := gramOk_spec (allB_spec (allB_spec h2 _ (hι p)) _ (hι q))
    rw [← k]
    show (B.c : Int) * ((ho T _ _ : Int) - OFF) = _
    unfold ho
    rw [← Nat.eq_of_beq_eq_true hw]
    simp [ι]
  have e : (lsum l fun b => lsum l fun c => lsum l fun x => lsum l fun y =>
      (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF)
      = lsum (pairs l l) fun p => lsum (pairs l l) fun q => V p q := by
    rw [lsum_pairs]
    apply lsum_ext; intro b
    apply lsum_ext; intro c
    rw [lsum_pairs]
  rw [e]
  have h3 : 0 ≤ (B.c : Int) * lsum (pairs l l) fun p => lsum (pairs l l) fun q => V p q := by
    rw [← lsum_mul, lsum_ext _ _ (fun x => lsum (pairs l l) fun y => gP B.gram (ι x) (ι y)) fun x => by
      rw [← lsum_mul]; exact lsum_ext _ _ _ fun y => hV x y]
    exact gP_sum _ _ _
  exact Int.nonneg_of_mul_nonneg_right h3 hc0

end Blocks
