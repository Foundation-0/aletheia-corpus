import Std

/-!
# Finite jets, Skolem certificates, and conditional analytic comparison

A and B prove finite identities and reductions. C names the unavailable
analytic and arithmetic inputs. D separates the exact positive-series
comparison from the external identification with Frobenius blocks.
The namespace Controls contains finite logical tests only.
-/

namespace Strike8A

/-! ## A. Finite jet flags at a single modification

The index N is terminal. Only i,j < N contribute cells. The two outside
edges give the dimensions of the individual flags. -/

structure JetGrid (N : Nat) where
  d : Fin (N+1) → Fin (N+1) → Nat
  downP : ∀ i k j, i ≤ k → d k j ≤ d i j
  downQ : ∀ i j l, j ≤ l → d i l ≤ d i j
  endP : ∀ j, d (Fin.last N) j = 0
  endQ : ∀ i, d i (Fin.last N) = 0
  rectangle : ∀ i k j l, i ≤ k → j ≤ l → d k j + d i l ≤ d i j + d k l

/-- The part of a ranked modular lattice used below. In the subspace
interpretation meet is intersection, join is sum, and rank is dimension. -/
structure RankedLattice (X : Type) where
  sub : X → X → Prop
  refl : ∀ x, sub x x
  trans : ∀ {x y z}, sub x y → sub y z → sub x z
  meet : X → X → X
  join : X → X → X
  left : ∀ x y, sub (meet x y) x
  right : ∀ x y, sub (meet x y) y
  intoMeet : ∀ {x y z}, sub x y → sub x z → sub x (meet y z)
  outOfJoin : ∀ {x y z}, sub x z → sub y z → sub (join x y) z
  rank : X → Nat
  mono : ∀ {x y}, sub x y → rank x ≤ rank y
  inclusionExclusion : ∀ x y, rank x + rank y = rank (join x y) + rank (meet x y)

namespace RankedLattice
variable {X : Type} (R : RankedLattice X)

theorem meet_mono {a b c d : X} (ac : R.sub a c) (bd : R.sub b d) :
    R.sub (R.meet a b) (R.meet c d) :=
  R.intoMeet (R.trans (R.left _ _) ac) (R.trans (R.right _ _) bd)

/-- The join of the two middle spaces lies in the upper left space.
Their meet lies in the lower right. Inclusion-exclusion does the rest. -/
theorem rank_rectangle {a b c d : X} (ca : R.sub c a) (db : R.sub d b) :
    R.rank (R.meet c b) + R.rank (R.meet a d) ≤
      R.rank (R.meet a b) + R.rank (R.meet c d) := by
  rw [R.inclusionExclusion]
  exact Nat.add_le_add
    (R.mono (R.outOfJoin (R.meet_mono ca (R.refl b)) (R.meet_mono (R.refl a) db)))
    (R.mono (R.intoMeet (R.trans (R.left _ _) (R.left _ _))
                        (R.trans (R.right _ _) (R.right _ _))))

end RankedLattice

structure SubspaceFlags {X : Type} (R : RankedLattice X) (N : Nat) where
  p : Fin (N+1) → X
  q : Fin (N+1) → X
  ambient : p 0 = q 0
  decP : ∀ i k, i ≤ k → R.sub (p k) (p i)
  decQ : ∀ j l, j ≤ l → R.sub (q l) (q j)
  lastP : R.rank (p (Fin.last N)) = 0
  lastQ : R.rank (q (Fin.last N)) = 0

namespace SubspaceFlags
variable {X : Type} {R : RankedLattice X} {N : Nat} (F : SubspaceFlags R N)

/-- No rectangle or cardinality information is required from the flags. -/
def grid : JetGrid N where
  d i j := R.rank (R.meet (F.p i) (F.q j))
  downP i k j h := R.mono (R.meet_mono (F.decP i k h) (R.refl (F.q j)))
  downQ i j l h := R.mono (R.meet_mono (R.refl (F.p i)) (F.decQ j l h))
  endP j := Nat.eq_zero_of_le_zero (F.lastP ▸ R.mono (R.left (F.p (Fin.last N)) (F.q j)))
  endQ i := Nat.eq_zero_of_le_zero (F.lastQ ▸ R.mono (R.right (F.p i) (F.q (Fin.last N))))
  rectangle i k j l h t := R.rank_rectangle (F.decP i k h) (F.decQ j l t)

theorem dim_ambient : F.grid.d 0 0 = R.rank (F.p 0) := by
  change R.rank (R.meet (F.p 0) (F.q 0)) = _
  rw [← F.ambient]
  exact Nat.le_antisymm (R.mono (R.left _ _)) (R.mono (R.intoMeet (R.refl _) (R.refl _)))

end SubspaceFlags

/-- Finite sums over initial segments, split off at the last index. -/
def jetSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => jetSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def jetCount : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => jetCount (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem jetCount_cast {n : Nat} (f : Fin n → Nat) :
    (jetCount f : Int) = jetSum (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jetCount, Int.natCast_add, ih, jetSum]

theorem jetSum_add {n : Nat} (f g : Fin n → Int) :
    jetSum (fun i => f i + g i) = jetSum f + jetSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [jetSum, ih] <;> omega

theorem jetSum_sub {n : Nat} (f g : Fin n → Int) :
    jetSum (fun i => f i - g i) = jetSum f - jetSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [jetSum, ih] <;> omega

theorem jetSum_scalar {n : Nat} (k : Int) (f : Fin n → Int) :
    jetSum (fun i => k * f i) = k * jetSum f := by
  induction n with
  | zero => simp [jetSum]
  | succ n ih => simp only [jetSum, ih, Int.mul_add]

theorem jetSum_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    jetSum (fun i => jetSum (f i)) = jetSum (fun j => jetSum (fun i => f i j)) := by
  induction n with
  | zero =>
    change (0 : Int) = jetSum (fun _ : Fin m => 0)
    clear f
    induction m with
    | zero => rfl
    | succ m ih => rw [jetSum, ← ih, Int.add_zero]
  | succ n ih =>
    rw [jetSum, ih (fun i : Fin n => f i.castSucc)]
    simp only [jetSum, jetSum_add]

theorem jet_telescope {n : Nat} (f : Fin (n+1) → Int) :
    jetSum (fun i : Fin n => f i.castSucc - f i.succ) = f 0 - f (Fin.last n) := by
  induction n with
  | zero => exact (Int.sub_self _).symm
  | succ n ih =>
    rw [jetSum]
    have h := ih (fun i => f i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h
    rw [h]
    simp only [Fin.succ_last, Nat.succ_eq_add_one]
    omega

theorem jet_weighted_telescope {n : Nat} (f : Fin (n+1) → Int) :
    jetSum (fun i : Fin n => (i.val : Int) * (f i.castSucc - f i.succ)) =
      jetSum (fun i : Fin n => f i.succ) - (n : Int) * f (Fin.last n) := by
  induction n with
  | zero => simp [jetSum]
  | succ n ih =>
    simp only [jetSum, Fin.val_castSucc]
    have h := ih (fun i => f i.castSucc)
    simp only [Fin.castSucc_succ] at h
    rw [h]
    simp only [Fin.succ_last, Nat.succ_eq_add_one, Fin.val_last, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul, Int.mul_sub]
    omega

namespace JetGrid
variable {N : Nat} (g : JetGrid N)

def P (i : Fin (N+1)) : Nat := g.d i 0
def Q (j : Fin (N+1)) : Nat := g.d 0 j

theorem P_decreasing (i k : Fin (N+1)) (h : i ≤ k) : g.P k ≤ g.P i :=
  g.downP _ _ _ h

theorem Q_decreasing (j l : Fin (N+1)) (h : j ≤ l) : g.Q l ≤ g.Q j :=
  g.downQ _ _ _ h

def m (i j : Fin N) : Nat :=
  (g.d i.castSucc j.castSucc + g.d i.succ j.succ) -
    (g.d i.succ j.castSucc + g.d i.castSucc j.succ)

/-- No information is lost by using a natural multiplicity. -/
theorem m_exact (i j : Fin N) :
    (g.m i j : Int) = (g.d i.castSucc j.castSucc : Int) - g.d i.succ j.castSucc -
                      g.d i.castSucc j.succ + g.d i.succ j.succ := by
  have h := g.rectangle i.castSucc i.succ j.castSucc j.succ (Nat.le_succ i.val) (Nat.le_succ j.val)
  unfold m
  omega

theorem row_mass (i : Fin N) :
    jetSum (fun j => (g.m i j : Int)) = (g.P i.castSucc : Int) - g.P i.succ := by
  have h := jet_telescope (fun j => (g.d i.castSucc j : Int) - g.d i.succ j)
  simp only [g.endQ, Int.natCast_zero, Int.sub_zero] at h
  unfold P
  rw [← h]
  apply congrArg jetSum
  funext j
  rw [g.m_exact]
  omega

theorem column_mass (j : Fin N) :
    jetSum (fun i => (g.m i j : Int)) = (g.Q j.castSucc : Int) - g.Q j.succ := by
  have h := jet_telescope (fun i => (g.d i j.castSucc : Int) - g.d i j.succ)
  simp only [g.endP, Int.natCast_zero, Int.sub_zero] at h
  unfold Q
  rw [← h]
  apply congrArg jetSum
  funext i
  rw [g.m_exact]
  omega

def mass : Nat := jetCount (fun i => jetCount (g.m i))
def shift : Int :=
  jetSum (fun i : Fin N => jetSum (fun j : Fin N => ((j.val : Int) - i.val) * g.m i j))
def degreeP : Int := jetSum (fun i : Fin N => (g.P i.succ : Int))
def degreeQ : Int := jetSum (fun j : Fin N => (g.Q j.succ : Int))

theorem conservation : g.mass = g.d 0 0 := by
  apply Int.ofNat_inj.mp
  simp only [mass, jetCount_cast, g.row_mass]
  have h := jet_telescope (fun i => (g.P i : Int))
  rw [h]
  simp [P, g.endP]

theorem relative_position_shift : g.shift = g.degreeQ - g.degreeP := by
  have hp := jet_weighted_telescope (fun i => (g.P i : Int))
  have hq := jet_weighted_telescope (fun j => (g.Q j : Int))
  have hp0 : g.P (Fin.last N) = 0 := g.endP _
  have hq0 : g.Q (Fin.last N) = 0 := g.endQ _
  simp only [hp0, hq0, Int.natCast_zero, Int.mul_zero, Int.sub_zero] at hp hq
  simp only [shift, Int.sub_mul, jetSum_sub]
  rw [jetSum_comm (fun i j : Fin N => (j.val : Int) * g.m i j)]
  simp only [jetSum_scalar, g.column_mass, g.row_mass]
  rw [hq, hp]
  rfl

end JetGrid

theorem SubspaceFlags.dimP {X : Type} {R : RankedLattice X} {N : Nat}
    (F : SubspaceFlags R N) (i : Fin (N+1)) : F.grid.P i = R.rank (F.p i) := by
  change R.rank (R.meet (F.p i) (F.q 0)) = _
  rw [← F.ambient]
  exact Nat.le_antisymm (R.mono (R.left _ _))
    (R.mono (R.intoMeet (R.refl _) (F.decP 0 i (Fin.zero_le _))))

theorem SubspaceFlags.dimQ {X : Type} {R : RankedLattice X} {N : Nat}
    (F : SubspaceFlags R N) (j : Fin (N+1)) : F.grid.Q j = R.rank (F.q j) := by
  change R.rank (R.meet (F.p 0) (F.q j)) = _
  rw [F.ambient]
  exact Nat.le_antisymm (R.mono (R.right _ _))
    (R.mono (R.intoMeet (F.decQ 0 j (Fin.zero_le _)) (R.refl _)))

theorem SubspaceFlags.conservation {X : Type} {R : RankedLattice X} {N : Nat}
    (F : SubspaceFlags R N) : F.grid.mass = R.rank (F.p 0) :=
  F.grid.conservation.trans F.dim_ambient


/-- A nonzero section represented by its effective zero divisor, allowing
a degree budget larger than the number of listed roots. -/
structure SectionDivisor (X : Type) (B : Nat) where
  zeros : List X
  degree : zeros.length ≤ B

namespace SectionDivisor
variable {X : Type} [DecidableEq X] {B : Nat}

def inJet (s : SectionDivisor X B) (M : Nat) (x : X) : Prop := M ≤ s.zeros.count x

def totalOrder (D points : List X) := (points.map (fun x => D.count x)).sum

theorem order_insert (a : X) (D points : List X) :
    totalOrder (a :: D) points = totalOrder D points + points.count a := by
  unfold totalOrder
  induction points with
  | nil => simp
  | cons x xs ih =>
    by_cases h : a = x
    · subst x
      simp only [List.map, List.sum_cons, List.count_cons_self, ih]
      omega
    · simp only [List.map, List.sum_cons, List.count_cons_of_ne h,
        List.count_cons_of_ne (Ne.symm h), ih]
      omega

theorem order_upper (D points : List X) (distinct : points.Nodup) :
    totalOrder D points ≤ D.length := by
  induction D with
  | nil =>
    clear distinct
    induction points with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simpa [totalOrder] using ih
  | cons a D ih =>
    rw [order_insert, List.length_cons]
    exact Nat.add_le_add ih (List.nodup_iff_count.mp distinct a)

theorem order_lower (s : SectionDivisor X B) (points : List X) (M : Nat)
    (vanish : ∀ x ∈ points, s.inJet M x) :
    points.length * M ≤ totalOrder s.zeros points := by
  induction points with
  | nil => simp [totalOrder]
  | cons x xs ih =>
    have hx : M ≤ s.zeros.count x := vanish x (by simp)
    have ht := ih (fun y hy => vanish y (List.mem_cons_of_mem _ hy))
    unfold totalOrder at *
    rw [List.length_cons, Nat.succ_mul, List.map, List.sum_cons, Nat.add_comm _ M]
    exact Nat.add_le_add hx ht

end SectionDivisor

/-- Point distinctness is used to charge each occurrence of a zero only once. -/
theorem stepanov_vanishing_bound {X : Type} [DecidableEq X] {N M B : Nat}
    (s : SectionDivisor X B) (points : List X) (size : points.length = N)
    (distinct : points.Nodup) (vanish : ∀ x ∈ points, s.inJet M x) : N * M ≤ B := by
  rw [← size]
  exact Nat.le_trans (s.order_lower points M vanish)
    (Nat.le_trans (SectionDivisor.order_upper s.zeros points distinct) s.degree)

namespace BinaryJets
/-- Concrete vectors over the field with two elements. -/
abbrev Vec (d : Nat) := Fin d → Bool

def prepend {d : Nat} (b : Bool) (v : Vec d) : Vec (d+1) :=
  fun i => Fin.cases b v i

theorem prepend_inj {d : Nat} (b : Bool) : Function.Injective (@prepend d b) := by
  intro x y e
  funext i
  exact congrFun e i.succ

def vectors : (d : Nat) → List (Vec d)
  | 0 => [fun _ => false]
  | d+1 => (vectors d).map (prepend false) ++ (vectors d).map (prepend true)

theorem length_vectors (d : Nat) : (vectors d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [vectors, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

theorem nodup_vectors (d : Nat) : (vectors d).Nodup := by
  induction d with
  | zero => simp [vectors]
  | succ d ih =>
    rw [vectors, List.nodup_append]
    refine ⟨ih.map _ (fun _ _ h e => h (prepend_inj _ e)),
            ih.map _ (fun _ _ h e => h (prepend_inj _ e)), ?_⟩
    intro a ha b hb e
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    have bad : false = true := congrFun e 0
    contradiction

theorem mem_vectors {d : Nat} (x : Vec d) : x ∈ vectors d := by
  induction d with
  | zero =>
    rw [vectors, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    let t : Vec d := fun i => x i.succ
    have e : prepend (x 0) t = x := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [vectors, List.mem_append]
    cases h : x 0 with
    | false => exact Or.inl (List.mem_map.mpr ⟨t, ih t, h ▸ e⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨t, ih t, h ▸ e⟩)

theorem pigeonhole {d r : Nat} (f : Vec d → Vec r) (h : r < d) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  apply Classical.byContradiction
  intro no
  have nd : ((vectors d).map f).Nodup :=
    (nodup_vectors d).map f (fun a b e eq => no ⟨a, b, e, eq⟩)
  have sub : (vectors d).map f ⊆ vectors r := fun _ _ => mem_vectors _
  have le := nd.length_le_of_subset sub
  rw [List.length_map, length_vectors, length_vectors] at le
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h) le

def zeroVec (d : Nat) : Vec d := fun _ => false
def addVec {d : Nat} (x y : Vec d) : Vec d := fun i => x i ^^ y i

/-- Matrix entry product is AND. The coordinate sum is XOR. -/
def dot : {d : Nat} → Vec d → Vec d → Bool
  | 0, _, _ => false
  | d+1, a, x => (a 0 && x 0) ^^ dot (d := d) (fun i => a i.succ) (fun i => x i.succ)

def evaluate {d r : Nat} (A : Fin r → Vec d) (x : Vec d) : Vec r := fun i => dot (A i) x

theorem xor_exchange (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem dot_add {d : Nat} (a x y : Vec d) :
    dot a (addVec x y) = (dot a x ^^ dot a y) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [dot]
    have h := ih (fun i => a i.succ) (fun i => x i.succ) (fun i => y i.succ)
    unfold addVec at *
    rw [h, Bool.and_xor_distrib_left, xor_exchange]

/-- An arbitrary r by d binary constraint matrix, with no independence
assumption. A collision yields a nonzero auxiliary section by subtraction. -/
theorem auxiliary_section_exists {d r : Nat} (A : Fin r → Vec d) (slack : r < d) :
    ∃ v : Vec d, v ≠ zeroVec d ∧ evaluate A v = zeroVec r := by
  obtain ⟨x, y, ne, eq⟩ := pigeonhole (evaluate A) slack
  refine ⟨addVec x y, ?_, ?_⟩
  · intro z
    apply ne
    funext i
    have hi : (x i ^^ y i) = false := congrFun z i
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
  · funext i
    have hi : dot (A i) x = dot (A i) y := congrFun eq i
    unfold evaluate zeroVec
    rw [dot_add, hi, Bool.xor_self]

/-- If a geometric interpretation sends every nonzero kernel section to
a divisor with the required jets, excessive vanishing forces at least d
constraints. The interpretation is a separate, explicit input. -/
theorem stepanov_elimination {X : Type} [DecidableEq X] {d r N M B : Nat}
    (A : Fin r → Vec d) (points : List X) (size : points.length = N)
    (distinct : points.Nodup)
    (realize : ∀ v, v ≠ zeroVec d → evaluate A v = zeroVec r →
      ∃ s : SectionDivisor X B, ∀ x ∈ points, s.inJet M x)
    (over : B < N * M) : d ≤ r := by
  apply Nat.le_of_not_gt
  intro slack
  obtain ⟨v, ne, hv⟩ := auxiliary_section_exists A slack
  obtain ⟨s, vanish⟩ := realize v ne hv
  exact Nat.not_le_of_gt over (stepanov_vanishing_bound s points size distinct vanish)

/-- Constraint rows (1,1,0,1) and (0,1,1,1), with four columns. -/
def sampleMatrix : Fin 2 → Vec 4 := fun i j => decide (j.val ≠ (if i.val = 0 then 2 else 0))
def sampleSection : Vec 4 := fun j => decide (j.val < 3)

theorem sample_section :
    sampleSection ≠ zeroVec 4 ∧ evaluate sampleMatrix sampleSection = zeroVec 2 := by
  constructor
  · intro eq
    have bad : true = false := congrFun eq 0
    contradiction
  · funext i
    have h : i = 0 ∨ i = 1 := by omega
    cases h with
    | inl h => subst i; rfl
    | inr h => subst i; rfl

end BinaryJets

/-- Direct sums of two coordinate flags, ordered componentwise. -/
def coordinateLattice : RankedLattice (Nat × Nat) where
  sub a b := a.1 ≤ b.1 ∧ a.2 ≤ b.2
  refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  trans := by intro a b c h k; omega
  meet a b := (min a.1 b.1, min a.2 b.2)
  join a b := (max a.1 b.1, max a.2 b.2)
  left := by intro a b; omega
  right := by intro a b; omega
  intoMeet := by intro a b c h k; omega
  outOfJoin := by intro a b c h k; omega
  rank a := a.1 + a.2
  mono := by intro a b h; omega
  inclusionExclusion := by intro a b; omega

/-- Opposite intermediate subspaces of dimensions 1 and 2 in dimension 3. -/
def crossingFlags : SubspaceFlags coordinateLattice 2 where
  p i := (min 1 (2 - i.val), 2 - 2 * i.val)
  q i := (1 - i.val, 2 * min 1 (2 - i.val))
  ambient := rfl
  decP := by
    intro i k h
    simp only [coordinateLattice]
    omega
  decQ := by
    intro i k h
    simp only [coordinateLattice]
    omega
  lastP := rfl
  lastQ := rfl

theorem crossing_example :
    crossingFlags.grid.m 0 1 = 2 ∧ crossingFlags.grid.m 1 0 = 1 ∧
    crossingFlags.grid.mass = 3 ∧ crossingFlags.grid.shift = 1 := by decide

end Strike8A

namespace Strike8A

/-! ## B. Effective primitive subsums, residue classes and a kernel Skolem search -/

/-- The inclusive ceiling is *data*. A bare assertion of finiteness cannot supply it. -/
structure EffectiveSkolemBound (f : Nat → Int) where
  N0 : Nat
  above : ∀ n, N0 < n → f n ≠ 0

def decideSkolemBounded (f : Nat → Int) : Nat → Bool
  | 0 => decide (f 0 = 0)
  | k + 1 => decideSkolemBounded f k || decide (f (k+1) = 0)

theorem skolem_window_iff (f : Nat → Int) (k : Nat) :
    decideSkolemBounded f k = true ↔ ∃ n, n ≤ k ∧ f n = 0 := by
  induction k with
  | zero => simp [decideSkolemBounded]
  | succ k ih =>
    rw [decideSkolemBounded, Bool.or_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro (⟨n, hn, hz⟩ | hz)
      · exact ⟨n, Nat.le.step hn, hz⟩
      · exact ⟨k+1, Nat.le_refl _, hz⟩
    · rintro ⟨n, hn, hz⟩
      by_cases h : n = k + 1
      · exact .inr (h ▸ hz)
      · exact .inl ⟨n, by omega, hz⟩

theorem skolem_decidable_of_effective_bound (f : Nat → Int) (B : EffectiveSkolemBound f) :
    decideSkolemBounded f B.N0 = true ↔ ∃ n, f n = 0 := by
  rw [skolem_window_iff]
  constructor
  · rintro ⟨n, _, hz⟩
    exact ⟨n, hz⟩
  · rintro ⟨n, hz⟩
    exact ⟨n, Nat.le_of_not_gt (fun hn => B.above n hn hz), hz⟩

def skolemDecision {f : Nat → Int} (B : EffectiveSkolemBound f) :
    Decidable (∃ n, f n = 0) :=
  decidable_of_iff _ (skolem_decidable_of_effective_bound f B)

/- The terms can take values in a number field. The transfer to an integer
   evaluator only needs preservation of zero, not a field implementation. -/
section Subsum
variable {K : Type} [Zero K] [Add K]

def sumTerms (ts : List (Nat → K)) (n : Nat) : K :=
  (ts.map fun t => t n).sum

def PrimitiveZero (ts : List (Nat → K)) (n : Nat) : Prop :=
  ts ≠ [] ∧ sumTerms ts n = 0 ∧
  ∀ us, us.Sublist ts → us ≠ [] → us.length < ts.length → sumTerms us n ≠ 0

/-- Strict descent on length. Each selected zero has the *same* index. -/
theorem primitive_subsum_of_zero {ts : List (Nat → K)} {n : Nat}
    (hne : ts ≠ []) (hz : sumTerms ts n = 0) :
    ∃ us, us.Sublist ts ∧ PrimitiveZero us n := by
  by_cases smaller : ∃ us, us.Sublist ts ∧ us ≠ [] ∧ us.length < ts.length ∧ sumTerms us n = 0
  · obtain ⟨us, hs, hne', hlt, hz'⟩ := smaller
    obtain ⟨vs, hv, hvz⟩ := primitive_subsum_of_zero hne' hz'
    exact ⟨vs, hv.trans hs, hvz⟩
  · exact ⟨ts, List.Sublist.refl _, hne, hz,
      fun us hs hu hl h => smaller ⟨us, hs, hu, hl, h⟩⟩
termination_by ts.length

/-- Splitting a list at each entry preserves the multiplicity of repeated terms. -/
def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let ss := allSublists xs; ss ++ ss.map (x :: ·)

theorem mem_allSublists {α : Type} {us ts : List α} (h : us.Sublist ts) :
    us ∈ allSublists ts := by
  induction h with
  | slnil => simp [allSublists]
  | cons x _ ih => exact List.mem_append_left _ ih
  | cons_cons x _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

def maxIndex {α : Type} (b : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (b x) (maxIndex b xs)

theorem le_maxIndex {α : Type} (b : α → Nat) {x : α} {xs : List α} (hx : x ∈ xs) :
    b x ≤ maxIndex b xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [maxIndex]
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Needed effective S-unit consequence of a Subspace theorem.
    H is a natural-valued upper rounding of a scaled projective log height. -/
structure EffectiveSubspaceHypothesis (ts : List (Nat → K)) (H : List (Nat → K) → Nat → Nat) where
  cap : List (Nat → K) → Nat
  upper : ∀ us, us.Sublist ts → ∀ n, PrimitiveZero us n → H us n ≤ cap us

/-- Separate lower growth input for nontorsion ratios, independent of vanishing. -/
structure NontorsionHeightGrowth (ts : List (Nat → K)) (H : List (Nat → K) → Nat → Nat) where
  multiplier : List (Nat → K) → Nat
  offset : List (Nat → K) → Nat
  lower : ∀ us, us.Sublist ts → 2 ≤ us.length → ∀ n,
    n ≤ multiplier us * H us n + offset us

/-- Singleton sums must be nonzero. This convention even covers types with
    only zero and addition, where a right identity law is not built in. -/
def effectiveBoundOfSubspace {f : Nat → Int} {ts : List (Nat → K)}
    {H : List (Nat → K) → Nat → Nat} (hne : ts ≠ [])
    (transfer : ∀ n, f n = 0 → sumTerms ts n = 0)
    (single : ∀ x, x ∈ ts → ∀ n, sumTerms [x] n ≠ 0)
    (E : EffectiveSubspaceHypothesis ts H) (G : NontorsionHeightGrowth ts H) :
    EffectiveSkolemBound f where
  N0 := maxIndex (fun us => G.multiplier us * E.cap us + G.offset us) (allSublists ts)
  above := by
    intro n hn hf
    obtain ⟨us, hs, hp⟩ := primitive_subsum_of_zero hne (transfer n hf)
    have hlen : 2 ≤ us.length := by
      match us with
      | [] => exact False.elim (hp.1 rfl)
      | [x] => exact False.elim (single x (List.singleton_sublist.mp hs) n hp.2.1)
      | _ :: _ :: _ => simp
    have h₁ := G.lower us hs hlen n
    have h₂ := Nat.add_le_add_right (Nat.mul_le_mul_left (G.multiplier us) (E.upper us hs n hp)) (G.offset us)
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans h₁ h₂)
      (le_maxIndex (fun vs => G.multiplier vs * E.cap vs + G.offset vs) (mem_allSublists hs))) hn

end Subsum

def onResidue (f : Nat → Int) {L : Nat} (r : Fin L) (q : Nat) : Int :=
  f (q * L + r.val)

theorem skolem_iff_residue (f : Nat → Int) {L : Nat} (hL : 0 < L) :
    (∃ n, f n = 0) ↔ ∃ r : Fin L, ∃ q, onResidue f r q = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨⟨n % L, Nat.mod_lt n hL⟩, n / L, ?_⟩
    change f (n / L * L + n % L) = 0
    rw [Nat.add_comm, Nat.mod_add_div', hn]
  · rintro ⟨r, q, h⟩
    exact ⟨q * L + r.val, h⟩

theorem zero_of_identically_zero_residue {f : Nat → Int} {L : Nat} (r : Fin L)
    (h : ∀ q, onResidue f r q = 0) : f r.val = 0 := by
  simpa [onResidue] using h 0

def skolemDecisionOfResidues {f : Nat → Int} {L : Nat} (hL : 0 < L)
    (d : ∀ r : Fin L, Decidable (∃ q, onResidue f r q = 0)) :
    Decidable (∃ n, f n = 0) :=
  letI : DecidablePred (fun r : Fin L => ∃ q, onResidue f r q = 0) := d
  decidable_of_iff _ (skolem_iff_residue f hL).symm

/-- A single yes/no answer need not distinguish all residues. The reverse
    reduction uses a *uniform* algorithm and closure under taking each class. -/
abbrev UniformSkolem (C : (Nat → Int) → Prop) :=
  ∀ f, C f → Decidable (∃ n, f n = 0)

abbrev UniformResidueSkolem (C : (Nat → Int) → Prop) (L : Nat) :=
  ∀ f, C f → ∀ r : Fin L, Decidable (∃ q, onResidue f r q = 0)

@[instance_reducible] def restrictSkolem {C : (Nat → Int) → Prop} {L : Nat}
    (closed : ∀ f, C f → ∀ r : Fin L, C (onResidue f r))
    (d : UniformSkolem C) : UniformResidueSkolem C L :=
  fun f hf r => d (onResidue f r) (closed f hf r)

@[instance_reducible] def assembleSkolem {C : (Nat → Int) → Prop} {L : Nat} (hL : 0 < L)
    (d : UniformResidueSkolem C L) : UniformSkolem C :=
  fun f hf => skolemDecisionOfResidues hL (d f hf)

theorem uniform_skolem_iff_residues (C : (Nat → Int) → Prop) {L : Nat}
    (hL : 0 < L) (closed : ∀ f, C f → ∀ r : Fin L, C (onResidue f r)) :
    Nonempty (UniformSkolem C) ↔ Nonempty (UniformResidueSkolem C L) :=
  ⟨fun ⟨d⟩ => ⟨restrictSkolem closed d⟩, fun ⟨d⟩ => ⟨assembleSkolem hL d⟩⟩

/-- Class certificates allow infinite progressions of zeros. -/
inductive SkolemClass (g : Nat → Int) where
  | allZero (proof : ∀ q, g q = 0)
  | bounded (B : EffectiveSkolemBound g)

def SkolemClass.search {g : Nat → Int} : SkolemClass g → Bool
  | .allZero _ => true
  | .bounded B => decideSkolemBounded g B.N0

theorem SkolemClass.correct {g : Nat → Int} (c : SkolemClass g) :
    c.search = true ↔ ∃ q, g q = 0 := by
  cases c with
  | allZero proof => exact ⟨fun _ => ⟨0, proof 0⟩, fun _ => rfl⟩
  | bounded B => exact skolem_decidable_of_effective_bound _ B

def skolemClassSearch {f : Nat → Int} {L : Nat}
    (cert : ∀ r : Fin L, SkolemClass (onResidue f r)) : Bool :=
  decide (∃ r : Fin L, (cert r).search = true)

theorem skolem_class_search_iff {f : Nat → Int} {L : Nat} (hL : 0 < L)
    (cert : ∀ r : Fin L, SkolemClass (onResidue f r)) :
    skolemClassSearch cert = true ↔ ∃ n, f n = 0 := by
  rw [skolemClassSearch, decide_eq_true_eq, skolem_iff_residue f hL]
  exact exists_congr fun r => (cert r).correct

theorem skolem_true_of_zero_class {f : Nat → Int} {L : Nat} (r : Fin L)
    (h : ∀ q, onResidue f r q = 0) (cert : ∀ i : Fin L, SkolemClass (onResidue f i)) :
    skolemClassSearch cert = true :=
  (skolem_class_search_iff (Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt) cert).mpr
    ⟨r.val, zero_of_identically_zero_residue r h⟩

def SkolemClass.cutoff {g : Nat → Int} : SkolemClass g → Nat
  | .allZero _ => 0
  | .bounded B => B.N0

theorem SkolemClass.stable {g : Nat → Int} (c : SkolemClass g) {i j : Nat}
    (hi : c.cutoff < i) (hj : c.cutoff < j) : (g i = 0 ↔ g j = 0) := by
  cases c with
  | allZero h => exact ⟨fun _ => h j, fun _ => h i⟩
  | bounded B => exact ⟨fun h => False.elim (B.above i hi h), fun h => False.elim (B.above j hj h)⟩

def periodicStart {f : Nat → Int} {L : Nat}
    (cert : ∀ r : Fin L, SkolemClass (onResidue f r)) : Nat :=
  (maxIndex (fun r => (cert r).cutoff) (List.finRange L) + 1) * L

/-- Class certificates also give an effective tail period, even when
no bound on the final zero exists. -/
theorem periodic_tail {f : Nat → Int} {L : Nat} (hL : 0 < L)
    (cert : ∀ r : Fin L, SkolemClass (onResidue f r)) {n n' : Nat}
    (hn : periodicStart cert ≤ n) (hn' : periodicStart cert ≤ n')
    (hr : n % L = n' % L) : f n = 0 ↔ f n' = 0 := by
  let r : Fin L := ⟨n % L, Nat.mod_lt n hL⟩
  have hm := le_maxIndex (fun i => (cert i).cutoff) (List.mem_finRange r)
  have a : (cert r).cutoff < n / L :=
    Nat.lt_of_le_of_lt hm ((Nat.le_div_iff_mul_le hL).mpr hn)
  have b : (cert r).cutoff < n' / L :=
    Nat.lt_of_le_of_lt hm ((Nat.le_div_iff_mul_le hL).mpr hn')
  have h := (cert r).stable a b
  change f (n / L * L + n % L) = 0 ↔ f (n' / L * L + n % L) = 0 at h
  rw [Nat.div_add_mod', hr, Nat.div_add_mod'] at h
  exact h

/-- Integer recurrence in companion form. Coefficients start at the oldest term. -/
structure LinearRecurrence where
  order : Nat
  positiveOrder : 0 < order
  initial : Fin order → Int
  coeff : Fin order → Int

def LinearRecurrence.step (R : LinearRecurrence) (v : Fin R.order → Int)
    (i : Fin R.order) : Int :=
  if h : i.val + 1 < R.order then v ⟨i.val + 1, h⟩
  else ((List.finRange R.order).map fun j => R.coeff j * v j).sum

def LinearRecurrence.state (R : LinearRecurrence) : Nat → Fin R.order → Int
  | 0 => R.initial
  | n+1 => R.step (R.state n)

def evalRec (R : LinearRecurrence) (n : Nat) : Int := R.state n ⟨0, R.positiveOrder⟩

theorem positive_sum_of_nonempty {xs : List Int} (hne : xs ≠ []) (hp : ∀ x ∈ xs, 0 < x) :
    0 < xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have h := hp x List.mem_cons_self
    rw [List.sum_cons]
    by_cases hempty : xs = []
    · simpa [hempty] using h
    · have := ih hempty (fun y hy => hp y (List.mem_cons_of_mem x hy))
      omega

theorem positive_state (R : LinearRecurrence) (hi : ∀ i, 0 < R.initial i)
    (hc : ∀ i, 0 < R.coeff i) (n : Nat) : ∀ i, 0 < R.state n i := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    intro i
    rw [LinearRecurrence.state, LinearRecurrence.step]
    split
    · exact ih _
    · apply positive_sum_of_nonempty
      · intro he
        have h := congrArg List.length he
        simp only [List.length_map, List.length_finRange, List.length_nil] at h
        exact Nat.ne_of_gt R.positiveOrder h
      · intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact Int.mul_pos (hc j) (ih j)

/-- Characteristic roots 1, 2, 3. The initial values delay the first zero to 12. -/
def delayedThree : LinearRecurrence where
  order := 3
  positiveOrder := by decide
  initial := fun i => ([-535535, -535532, -535524] : List Int)[i.val]'i.isLt
  coeff := fun i => ([6, -11, 6] : List Int)[i.val]'i.isLt

def positiveFour : LinearRecurrence where
  order := 4
  positiveOrder := by decide
  initial := fun i => ([1, 2, 4, 8] : List Int)[i.val]'i.isLt
  coeff := fun _ => 1

theorem delayed_three_window :
    decideSkolemBounded (evalRec delayedThree) 11 = false ∧
    decideSkolemBounded (evalRec delayedThree) 12 = true ∧
    evalRec delayedThree 12 = 0 := by decide

theorem positive_four_window : decideSkolemBounded (evalRec positiveFour) 24 = false := by
  decide

theorem positive_four_no_zero (n : Nat) : evalRec positiveFour n ≠ 0 :=
  Int.ne_of_gt (positive_state positiveFour (by decide) (by decide) n ⟨0, by decide⟩)

/-- A forward invariant on two successive differences, valid even before crossing zero. -/
def GapInvariant (v : Fin 3 → Int) : Prop :=
  0 < v 1 - v 0 ∧ 2 * (v 1 - v 0) < v 2 - v 1

theorem delayed_three_gap (n : Nat) : GapInvariant (delayedThree.state n) := by
  induction n with
  | zero => unfold GapInvariant; decide
  | succ n ih =>
    let v : Fin 3 → Int := delayedThree.state n
    change 0 < v 1 - v 0 ∧ 2 * (v 1 - v 0) < v 2 - v 1 at ih
    change 0 < v 2 - v 1 ∧
      2 * (v 2 - v 1) < (6 * v 0 + (-11 * v 1 + (6 * v 2 + 0))) - v 2
    omega

theorem delayed_three_above (n : Nat) (hn : 12 < n) : 0 < evalRec delayedThree n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have gap : 0 < evalRec delayedThree (n+1) - evalRec delayedThree n :=
      (delayed_three_gap n).1
    have hz := delayed_three_window.2.2
    by_cases he : n = 12
    · subst n; omega
    · have := ih (by omega); omega

theorem delayed_three_exact (n : Nat) : evalRec delayedThree n = 0 ↔ n = 12 := by
  constructor
  · intro h
    by_cases h₁ : n ≤ 11
    · have hw := (skolem_window_iff _ _).mpr ⟨n, h₁, h⟩
      rw [delayed_three_window.1] at hw
      contradiction
    · by_cases h₂ : 12 < n
      · have := delayed_three_above n h₂; omega
      · omega
  · rintro rfl
    exact delayed_three_window.2.2

/- A mixed example exercises the whole reduction, including the infinite-zero
   branch. Its even terms vanish and its odd terms are 2^q - 4. -/
def mixedExample (n : Nat) : Int := if n % 2 = 0 then 0 else 2 ^ (n / 2) - 4

def oddTerms : List (Nat → Int) := [fun q => 2 ^ q, fun _ => -4]

/-- On the two-term list, |q-2| is the base-two log height of [2^q : -4]. -/
def oddHeight (us : List (Nat → Int)) (q : Nat) : Nat :=
  if 2 ≤ us.length then (q - 2) + (2 - q) else 0

def oddHeightCap : EffectiveSubspaceHypothesis oddTerms oddHeight where
  cap := fun _ => 0
  upper := by
    intro us hs q hp
    unfold oddHeight
    split
    next h =>
      have he := hs.eq_of_length_le (show oddTerms.length ≤ us.length from h)
      subst us
      have hz : (2 : Int) ^ q + (-4 + 0) = 0 := hp.2.1
      have hq : q = 2 := by
        by_cases hlt : q < 2
        · have : (2 : Int) ^ q < 4 := Int.pow_lt_pow_of_lt (a := 2) (by decide) hlt
          omega
        by_cases hgt : 2 < q
        · have : (4 : Int) < 2 ^ q := Int.pow_lt_pow_of_lt (a := 2) (by decide) hgt
          omega
        omega
      omega
    next => exact Nat.le_refl 0

def oddGrowth : NontorsionHeightGrowth oddTerms oddHeight where
  multiplier := fun _ => 1
  offset := fun _ => 2
  lower := by
    intro us _ h q
    simp only [oddHeight, ite_eq_left h, Nat.one_mul]
    omega

def mixedOddBound : EffectiveSkolemBound (onResidue mixedExample (1 : Fin 2)) :=
  effectiveBoundOfSubspace (by simp [oddTerms]) (by
    intro n h
    change mixedExample (n * 2 + 1) = 0 at h
    have ha : (n * 2 + 1) % 2 ≠ 0 := by omega
    have hb : (n * 2 + 1) / 2 = n := by omega
    rw [mixedExample, ite_eq_right ha, hb] at h
    change (2 : Int) ^ n + (-4 + 0) = 0
    omega) (by
      intro x hx n
      simp only [oddTerms, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change (2 : Int) ^ n + 0 ≠ 0
        have : 0 < (2 : Int) ^ n := Int.pow_pos (by decide)
        omega
      · exact (by decide : (-4 : Int) + 0 ≠ 0)) oddHeightCap oddGrowth

def mixedCertificate (r : Fin 2) : SkolemClass (onResidue mixedExample r) :=
  if h : r.val = 0 then
    .allZero (by
      intro q
      change mixedExample (q * 2 + r.val) = 0
      rw [mixedExample, ite_eq_left (by omega)])
  else
    have he : r = (1 : Fin 2) := Fin.ext (show r.val = 1 by omega)
    he.symm ▸ SkolemClass.bounded mixedOddBound

theorem mixed_certificate_check :
    mixedOddBound.N0 = 2 ∧ decideSkolemBounded (onResidue mixedExample (1 : Fin 2)) 2 = true ∧
    skolemClassSearch mixedCertificate = true := by decide

end Strike8A

namespace Strike8A

/-! ## C. Finite comparison and two conditional analytic routes

Rational cuts allow arbitrary real parts. Interpret above t as t < Re(s).
The predicates on zeros and completed functions are external inputs. -/

structure RealCut where
  above : Rat → Prop
  lower : ∀ {a b}, a < b → above b → above a
  openLeft : ∀ {a}, above a → ∃ b, a < b ∧ above b
  bounded : ∃ a b, above a ∧ ¬ above b

def rationalCut (a : Rat) : RealCut where
  above q := q < a
  lower := by intro a b h k; grind
  openLeft := by
    intro q h
    refine ⟨(q+a)/2, ?_, ?_⟩
    · rw [Rat.lt_div_iff (by decide : (0 : Rat) < 2)]
      grind
    · rw [Rat.div_lt_iff (by decide : (0 : Rat) < 2)]
      grind
  bounded := ⟨a-1, a, by grind, by grind⟩

def RealCut.onLine (z : RealCut) (a : Rat) : Prop := ∀ q, z.above q ↔ q < a

/-- Scalar data of one comparison in the finite-scale form of P124. -/
structure P124Parameters where
  ω : Rat
  γ : Rat
  ε : Rat
  weight : 0 < ω
  coercivity : 0 < γ
  loss : 0 ≤ ε
  strictGap : ε < ω * γ

def P124Parameters.margin (p : P124Parameters) := p.ω * p.γ - p.ε

structure P124Row where
  dist : Nat
  obs : Rat
  budget : Rat

def P124Row.lower (r : P124Row) (p : P124Parameters) : Prop :=
  0 < r.dist → p.ω * p.γ * r.dist ≤ r.obs

def P124Row.upper (r : P124Row) (p : P124Parameters) : Prop :=
  0 < r.dist → r.obs ≤ r.budget + p.ε * r.dist

theorem P124Row.rigidity (r : P124Row) (p : P124Parameters)
    (lo : r.lower p) (hi : r.upper p) (active : 0 < r.dist) :
    p.margin * r.dist ≤ r.budget := by
  have h := Rat.le_trans (lo active) (hi active)
  unfold P124Parameters.margin
  grind

theorem P124Row.extinction (r : P124Row) (p : P124Parameters)
    (lo : r.lower p) (hi : r.upper p) (small : r.budget < p.margin) : r.dist = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro active
  have step : ((1 : Nat) : Rat) ≤ (r.dist : Rat) := Rat.natCast_le_natCast.mpr active
  have pos : 0 ≤ p.margin := by
    have := p.strictGap
    unfold P124Parameters.margin
    grind
  have h := Rat.mul_le_mul_of_nonneg_left step pos
  have bound := r.rigidity p lo hi active
  change p.margin * 1 ≤ _ at h
  rw [Rat.mul_one] at h
  exact (Rat.not_lt.mpr (Rat.le_trans h bound)) small

/-- Floor and ceiling form of the comparison in PillarIntersection.
Restrict to the prescribed floor, retain the rank, and absorb the loss
in the ceiling. This change of variables really is invertible. -/
structure PillarRow (p : P124Parameters) where
  rank : Nat
  floor : Rat
  collected : Rat
  ceiling : Rat
  fixed : floor = p.ω * p.γ * rank

def P124Row.split (r : P124Row) (p : P124Parameters) : PillarRow p :=
  ⟨r.dist, p.ω * p.γ * r.dist, r.obs, r.budget + p.ε * r.dist, rfl⟩

def PillarRow.join {p : P124Parameters} (a : PillarRow p) : P124Row :=
  ⟨a.rank, a.collected, a.ceiling - p.ε * a.rank⟩

theorem P124Row.join_split (r : P124Row) (p : P124Parameters) :
    (r.split p).join = r := by
  cases r
  simp only [PillarRow.join, split]
  congr 1
  grind

theorem PillarRow.split_join {p : P124Parameters} (a : PillarRow p) :
    a.join.split p = a := by
  obtain ⟨rank, floor, val, cap, rfl⟩ := a
  simp only [join, P124Row.split]
  congr 1
  grind

theorem P124Row.strict_separation (r : P124Row) (p : P124Parameters) :
    (r.split p).ceiling < (r.split p).floor ↔ r.budget < p.margin * r.dist := by
  simp only [split, P124Parameters.margin]
  grind

/-- Freeze a scale and compare with a prescribed neutral rank.
The observable is signed. Its positivity on active tests is extra data. -/
structure JetTest where
  depth : Nat
  jets : JetGrid depth
  neutral : Nat
  budget : Rat

def JetTest.toMaster (t : JetTest) : P124Row :=
  ⟨t.jets.mass - t.neutral, t.jets.shift, t.budget⟩

def JetTest.byDegree (t : JetTest) : P124Row :=
  ⟨t.jets.d 0 0 - t.neutral, (t.jets.degreeQ - t.jets.degreeP : Int), t.budget⟩

/-- Exact substitution of the two observations. No recovery of the flags
from a scalar comparison is implied. -/
theorem JetTest.identical_rows (t : JetTest) : t.toMaster = t.byDegree := by
  unfold toMaster byDegree
  rw [t.jets.conservation, t.jets.relative_position_shift]

theorem JetTest.eliminate (t : JetTest) (p : P124Parameters)
    (lo : t.toMaster.lower p) (hi : t.byDegree.upper p)
    (small : t.budget < p.margin) : t.jets.d 0 0 ≤ t.neutral := by
  rw [t.identical_rows] at lo
  exact Nat.sub_eq_zero_iff_le.mp (t.byDegree.extinction p lo hi small)


/-- A finite list of modifications, matched on intermediate degrees.
Actual matching of the intermediate filtrations suffices. -/
inductive DegreeWalk : Int → List JetTest → Int → Prop where
  | empty (a) : DegreeWalk a [] a
  | step {ts b} (t : JetTest) (tail : DegreeWalk t.jets.degreeQ ts b) :
      DegreeWalk t.jets.degreeP (t :: ts) b

theorem DegreeWalk.total {a b : Int} {ts : List JetTest} (h : DegreeWalk a ts b) :
    (ts.map fun t => t.jets.shift).sum = b - a := by
  induction h with
  | empty => simp
  | step t _ ih =>
    rw [List.map_cons, List.sum_cons, ih, t.jets.relative_position_shift]
    omega

/-- On a closed walk, any strictly positive shift must be paid for by
some strictly negative shift. This rules out unweighted positive
detection at every leg of a nontrivial cycle. -/
theorem DegreeWalk.cancellation {a : Int} {ts : List JetTest} (h : DegreeWalk a ts a)
    (active : ∃ t ∈ ts, 0 < t.jets.shift) : ∃ t ∈ ts, t.jets.shift < 0 := by
  have pos : ∀ xs : List JetTest, (∀ t ∈ xs, 0 ≤ t.jets.shift) →
      (∃ t ∈ xs, 0 < t.jets.shift) → 0 < (xs.map fun t => t.jets.shift).sum := by
    have nn : ∀ xs : List JetTest, (∀ t ∈ xs, 0 ≤ t.jets.shift) →
        0 ≤ (xs.map fun t => t.jets.shift).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro hx
        rw [List.map_cons, List.sum_cons]
        exact Int.add_nonneg (hx x (by simp)) (ih (fun t ht => hx t (by simp [ht])))
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rintro hx ⟨u, hu, hp⟩
      have ht : ∀ t ∈ xs, 0 ≤ t.jets.shift := fun t hmem => hx t (by simp [hmem])
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hu with rfl | hu
      · have := nn xs ht
        omega
      · have := ih ht ⟨u, hu, hp⟩
        have := hx x (by simp)
        omega
  apply Classical.byContradiction
  intro no
  have p := pos ts (fun t ht => Int.le_of_not_gt (fun neg => no ⟨t, ht, neg⟩)) active
  rw [h.total] at p
  omega

/-- Abstract target and fixed converse package. Twist indices cover
the precise required family including duals. Local matching includes
ramified and archimedean data. -/
structure MotivicLData where
  d : Nat
  N : Nat
  w : Int
  degree_pos : 0 < d
  conductor_pos : 0 < N
  Point : Type
  re : Point → RealCut
  nontrivialZero : Point → Prop
  Twist : Type
  hasTwist : Nonempty Twist
  candidate : Prop
  rightEuler : Twist → Prop
  holomorphicAcross : Twist → Rat → Prop
  entireCompleted : Twist → Prop
  growth : Twist → Prop
  epsilonFE : Twist → Prop
  localMatch : Prop
  automorphicGL : Nat → Nat → Prop
  ellipticOverQ : Prop
  Shtuka : Type
  realizes : Shtuka → Prop

namespace MotivicLData

def center (M : MotivicLData) : Rat := (M.w + 1 : Rat) / 2
def boundary (M : MotivicLData) : Rat := (M.w + 2 : Rat) / 2
def Automorphy (M : MotivicLData) : Prop := M.automorphicGL M.d M.N
def RH (M : MotivicLData) : Prop := ∀ s, M.nontrivialZero s → (M.re s).onLine M.center

theorem normalization (M : MotivicLData) :
    M.center - (M.w : Rat)/2 = 1/2 ∧ M.boundary - (M.w : Rat)/2 = 1 := by
  unfold center boundary
  have h := Rat.div_mul_cancel (a := (M.w : Rat)) (by decide : (2 : Rat) ≠ 0)
  have f := Rat.div_mul_cancel (a := (M.w : Rat)+1) (by decide : (2 : Rat) ≠ 0)
  have g := Rat.div_mul_cancel (a := (M.w : Rat)+2) (by decide : (2 : Rat) ≠ 0)
  have k := Rat.div_mul_cancel (a := 1) (by decide : (2 : Rat) ≠ 0)
  grind

end MotivicLData

structure AbsoluteShtukaExistence (M : MotivicLData) : Prop where
  realization : ∃ Z, M.realizes Z

structure TwistedFunctionalEquations (M : MotivicLData) : Prop where
  duality : ∀ χ, M.epsilonFE χ

/-- Crossing one line alone does not supply entire continuation or growth. -/
structure ContinuationOverTheLine (M : MotivicLData) : Prop where
  right : ∀ χ, M.rightEuler χ
  crossing : ∀ χ, M.holomorphicAcross χ M.boundary

structure ConversePackage (M : MotivicLData) : Prop where
  input : M.candidate
  entire : ∀ χ, M.entireCompleted χ
  vertical : ∀ χ, M.growth χ
  matchAll : M.localMatch
  equations : TwistedFunctionalEquations M

structure ConverseTheoremAutomorphy (M : MotivicLData) : Prop where
  recognize : 2 ≤ M.d → ConversePackage M → ContinuationOverTheLine M → M.Automorphy

structure EllipticCurveAutomorphyHypothesis (E : MotivicLData) : Prop where
  curve : E.ellipticOverQ
  degree : E.d = 2
  weight : E.w = 1
  wiles_BCDT : E.ellipticOverQ → E.Automorphy

/-- Missing arithmetic comparison. Each zero has a finite test, with
a positive rank excess required away from the center. The lower bound
and the upper bound see different presentations of the same test. -/
structure StepanovShtukaZeroLock (M : MotivicLData) where
  params : P124Parameters
  test : M.Shtuka → M.Point → JetTest
  detect : ∀ Z, M.realizes Z → ∀ s, ¬ (M.re s).onLine M.center →
    (test Z s).neutral < (test Z s).jets.d 0 0
  coercive : M.Automorphy → ∀ Z, M.realizes Z → ∀ s,
    (test Z s).toMaster.lower params
  capacity : ∀ Z, M.realizes Z → ∀ s, M.nontrivialZero s →
    (test Z s).byDegree.upper params
  gap : ∀ Z, M.realizes Z → ∀ s, M.nontrivialZero s → (test Z s).budget < params.margin

theorem StepanovShtukaZeroLock.zero_free {M : MotivicLData} (lock : StepanovShtukaZeroLock M)
    (abs : AbsoluteShtukaExistence M) (aut : M.Automorphy)
    (s : M.Point) (off : ¬ (M.re s).onLine M.center) : ¬ M.nontrivialZero s := by
  intro hz
  obtain ⟨Z, hZ⟩ := abs.realization
  have h := (lock.test Z s).eliminate lock.params (lock.coercive aut Z hZ s)
    (lock.capacity Z hZ s hz) (lock.gap Z hZ s hz)
  exact Nat.not_lt_of_ge h (lock.detect Z hZ s off)

theorem RH_of_automorphy {M : MotivicLData} (aut : M.Automorphy)
    (abs : AbsoluteShtukaExistence M) (lock : StepanovShtukaZeroLock M) : M.RH := by
  intro s hz
  exact Classical.byContradiction fun off => lock.zero_free abs aut s off hz

theorem RH_for_E_over_Q {E : MotivicLData} (modularity : EllipticCurveAutomorphyHypothesis E)
    (abs : AbsoluteShtukaExistence E) (lock : StepanovShtukaZeroLock E) :
    E.RH ∧ ∀ s, E.nontrivialZero s → (E.re s).onLine 1 := by
  have rh := RH_of_automorphy (modularity.wiles_BCDT modularity.curve) abs lock
  have c : E.center = 1 := by rw [MotivicLData.center, modularity.weight]; decide +kernel
  exact ⟨rh, fun s hz => c ▸ rh s hz⟩

theorem RH_for_Motive {M : MotivicLData} (hd : 2 ≤ M.d)
    (ct : ConverseTheoremAutomorphy M) (pack : ConversePackage M)
    (cont : ContinuationOverTheLine M) (abs : AbsoluteShtukaExistence M)
    (lock : StepanovShtukaZeroLock M) : M.RH :=
  RH_of_automorphy (ct.recognize hd pack cont) abs lock

/- Two finite controls for the logic of the lock. These are data models,
   with no interpretation as the L-function of an actual curve. -/
namespace Controls

def margins : P124Parameters :=
  ⟨1, 1, 1/4, by decide, by decide, by decide +kernel, by decide +kernel⟩

def activeTest (B : Rat) : JetTest := ⟨2, crossingFlags.grid, 2, B⟩

/-- Equality at the quantum threshold is insufficient, even for actual flags. -/
theorem sharp_threshold :
    let t := activeTest (3/4)
    t.toMaster.dist = 1 ∧ t.toMaster.lower margins ∧ t.byDegree.upper margins ∧
      t.budget = margins.margin := by
  dsimp only
  refine ⟨rfl, fun _ => ?_, fun _ => ?_, ?_⟩ <;> decide +kernel

def points : MotivicLData where
  d := 2
  N := 11
  w := 1
  degree_pos := by decide
  conductor_pos := by decide
  Point := Bool
  re b := rationalCut (if b then 2 else 1)
  nontrivialZero b := b = false
  Twist := Unit
  hasTwist := ⟨()⟩
  candidate := True
  rightEuler _ := True
  holomorphicAcross _ a := a = 3/2
  entireCompleted _ := True
  growth _ := True
  epsilonFE _ := True
  localMatch := True
  automorphicGL d N := d = 2 ∧ N = 11
  ellipticOverQ := True
  Shtuka := Unit
  realizes _ := True

def modelTest (b : Bool) : JetTest := ⟨2, crossingFlags.grid, if b then 2 else 3, 1/2⟩

def modelLock : StepanovShtukaZeroLock points where
  params := margins
  test _ := modelTest
  detect := by
    intro _ _ b h
    change Bool at b
    cases b with
    | false =>
      exact False.elim (h (by
        have e : points.center = 1 := by decide +kernel
        rw [e]
        intro q
        exact Iff.rfl))
    | true => decide +kernel
  coercive := by
    intro _ _ _ b
    change Bool at b
    cases b <;> intro _ <;> decide +kernel
  capacity := by
    intro _ _ b hz act
    change (b : Bool) = false at hz
    subst b
    exact False.elim (Nat.lt_irrefl 0 act)
  gap := by
    intro _ _ _ _
    exact (by decide +kernel : (1 : Rat)/2 < margins.margin)

/-- The model has both a zero on the line and a genuinely active off-line test. -/
theorem realized_model :
    points.nontrivialZero false ∧ 0 < (modelLock.test () true).toMaster.dist ∧
    AbsoluteShtukaExistence points ∧ points.Automorphy ∧ points.RH := by
  have real : AbsoluteShtukaExistence points := ⟨⟨(), trivial⟩⟩
  have aut : points.Automorphy := ⟨rfl, rfl⟩
  exact ⟨rfl, by decide +kernel, real, aut, RH_of_automorphy aut real modelLock⟩

end Controls
end Strike8A

namespace Strike8A

/-! ## D. Direct prime blocks and finite flags

Work with rational lower approximations to the nonnegative m-moment
of each block. For ordinary real moments, uniform boundedness over
all such approximations and finite dyadic cutoffs is the positive
series criterion. No infinite-dimensional operator library is imported. -/

def ratPartial (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => ratPartial f n + f n

theorem ratPartial_upper (f : Nat → Rat) (b : Rat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ b) : ratPartial f n ≤ (n : Rat) * b := by
  induction n with
  | zero => simp [ratPartial]
  | succ n ih =>
    have hi := ih (fun i lt => h i (by omega))
    have last := h n (by omega)
    rw [ratPartial, Rat.natCast_add]
    change _ ≤ ((n : Rat) + 1) * b
    grind

def slab (f : Nat → Rat) (k : Nat) := ratPartial (fun i => f (2^k+i)) (2^k)
def dyadic (f : Nat → Rat) (n : Nat) := ratPartial (slab f) n

/-- A local majorant pays for all 2^k slots, even the composite ones. -/
theorem slab_upper (f : Nat → Rat) (k : Nat) (b : Rat)
    (h : ∀ i, i < 2^k → ((2^k : Nat) : Rat) * f (2^k+i) ≤ b) : slab f k ≤ b := by
  have pos : ((0 : Nat) : Rat) < ((2^k : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
  change (0 : Rat) < _ at pos
  have upper := ratPartial_upper (fun i => f (2^k+i)) (b / ((2^k : Nat) : Rat)) (2^k)
  have point : ∀ i, i < 2^k → f (2^k+i) ≤ b / ((2^k : Nat) : Rat) := by
    intro i hi
    have eq := Rat.div_mul_cancel (a := b) (Rat.ne_of_gt pos)
    have hb := h i hi
    apply Rat.not_lt.mp
    intro bad
    have := Rat.mul_lt_mul_of_pos_right bad pos
    grind
  have z := upper point
  rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt pos)] at z
  exact z

theorem dyadic_majorant (f : Nat → Rat) {r : Rat} (hr : 0 ≤ r) (lt : r < 1)
    (h : ∀ k i, i < 2^k → ((2^k : Nat) : Rat) * f (2^k+i) ≤ 2 * r^k)
    (n : Nat) : dyadic f n ≤ 2 / (1-r) := by
  have gap : 0 < 1-r := by grind
  have aux : ∀ k, dyadic f k * (1-r) ≤ 2 - 2*r^k := by
    intro k
    induction k with
    | zero => simp [dyadic, ratPartial]; grind
    | succ k ih =>
      have u := Rat.mul_le_mul_of_nonneg_right (slab_upper f k _ (h k)) (Rat.le_of_lt gap)
      change (dyadic f k + slab f k) * (1-r) ≤ _
      rw [Rat.pow_succ]
      grind
  have nn := Rat.pow_nonneg (n := n) hr
  have bound := aux n
  have eq := Rat.div_mul_cancel (a := 2) (Rat.ne_of_gt gap)
  apply Rat.not_lt.mp
  intro bad
  have := Rat.mul_lt_mul_of_pos_right bad gap
  grind

def reciprocalGood (good : Nat → Bool) (p : Nat) : Rat := if good p then 1 / p else 0

/-- Euler divergence after deletion of finitely many bad primes. -/
structure PrimeReciprocalDivergence (good : Nat → Bool) : Prop where
  unbounded : ∀ B : Rat, ∃ n, B < dyadic (reciprocalGood good) n

/-- The intended reading of below m p q is
0 ≤ q ≤ 2 p^(-m (σ - 1/2)) for good primes, and q = 0 elsewhere. -/
structure PrimeDiagonal where
  σ : RealCut
  good : Nat → Bool
  below : Nat → Nat → Rat → Prop

def PrimeDiagonal.Schatten (D : PrimeDiagonal) (m : Nat) : Prop :=
  ∃ B : Rat, ∀ f : Nat → Rat, (∀ p, D.below m p (f p)) → ∀ n, dyadic f n ≤ B

def momentExponent (m : Nat) (s : Rat) : Rat := m * (s - 1/2)
def criticalAbscissa (m : Nat) : Rat := 1/2 + 1/(m : Rat)

/-- External pointwise power estimates, with no summability assumption.
For t < σ and a = m(t-1/2) > 1 choose rational 2^(1-a) < r < 1. -/
structure HasseBlockComparison (D : PrimeDiagonal) : Prop where
  minorize : ∀ m, 0 < m → ∀ t, ¬ D.σ.above t → momentExponent m t ≤ 1 →
    ∀ p, D.below m p (reciprocalGood D.good p)
  majorize : ∀ m, 0 < m → ∀ t, D.σ.above t → 1 < momentExponent m t →
    ∃ r : Rat, 0 ≤ r ∧ r < 1 ∧ ∀ k i, i < 2^k → ∀ q,
      D.below m (2^k+i) q → ((2^k : Nat) : Rat) * q ≤ 2 * r^k

theorem exponent_at_boundary {m : Nat} (hm : 0 < m) :
    momentExponent m (criticalAbscissa m) = 1 := by
  have pos : ((0 : Nat) : Rat) < (m : Rat) := Rat.natCast_lt_natCast.mpr hm
  have eq := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt pos)
  unfold momentExponent criticalAbscissa
  grind

theorem exponent_above_boundary {m : Nat} (hm : 0 < m) {t : Rat}
    (ht : criticalAbscissa m < t) : 1 < momentExponent m t := by
  have pos : ((0 : Nat) : Rat) < (m : Rat) := Rat.natCast_lt_natCast.mpr hm
  have inc := Rat.mul_lt_mul_of_pos_left ht pos
  have eq := exponent_at_boundary hm
  unfold momentExponent at *
  grind

theorem PrimeDiagonal.schatten_iff (D : PrimeDiagonal) (p : PrimeReciprocalDivergence D.good)
    (h : HasseBlockComparison D) {m : Nat} (hm : 0 < m) :
    D.Schatten m ↔ D.σ.above (criticalAbscissa m) := by
  constructor
  · rintro ⟨B, hb⟩
    apply Classical.byContradiction
    intro le
    obtain ⟨n, hn⟩ := p.unbounded B
    have lo := h.minorize m hm _ le (by rw [exponent_at_boundary hm]; exact Rat.le_refl)
    exact (Rat.not_lt.mpr (hb _ lo n)) hn
  · intro gt
    obtain ⟨t, ht, hs⟩ := D.σ.openLeft gt
    obtain ⟨r, hr, lt, hi⟩ := h.majorize m hm t hs (exponent_above_boundary hm ht)
    exact ⟨2/(1-r), fun f hf => dyadic_majorant f hr lt
      (fun k i hk => hi k i hk _ (hf _))⟩

theorem central_schatten (D : PrimeDiagonal) (p : PrimeReciprocalDivergence D.good)
    (h : HasseBlockComparison D) (central : D.σ.onLine 1) :
    ¬ D.Schatten 1 ∧ ¬ D.Schatten 2 ∧ D.Schatten 3 := by
  rw [D.schatten_iff p h (by decide : 0 < 1), D.schatten_iff p h (by decide : 0 < 2),
      D.schatten_iff p h (by decide : 0 < 3), central, central, central]
  decide +kernel

theorem finite_jet_separation {n : Nat} (g : JetGrid n) (D : PrimeDiagonal)
    (p : PrimeReciprocalDivergence D.good) (h : HasseBlockComparison D)
    (central : D.σ.onLine 1) :
    g.mass = g.d 0 0 ∧ g.shift = g.degreeQ - g.degreeP ∧
      ¬ D.Schatten 1 ∧ ¬ D.Schatten 2 ∧ D.Schatten 3 :=
  ⟨g.conservation, g.relative_position_shift, central_schatten D p h central⟩


/- At the central point one can eliminate the power comparison hypothesis.
Use q² p^m ≤ 4 to encode q ≤ 2 p^(-m/2) without real powers. -/
def centralBlocks (good : Nat → Bool) : PrimeDiagonal where
  σ := rationalCut 1
  good := good
  below m p q := 0 ≤ q ∧ if good p then (p : Rat)^m * (q*q) ≤ 4 else q = 0

theorem central_minorant (good : Nat → Bool) (pos : ∀ p, good p = true → 1 ≤ p)
    {m : Nat} (hm : m = 1 ∨ m = 2) (p : Nat) :
    (centralBlocks good).below m p (reciprocalGood good p) := by
  simp only [centralBlocks, reciprocalGood]
  split
  next hp =>
    have h : ((1 : Nat) : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (pos p hp)
    change (1 : Rat) ≤ _ at h
    have hp' : 0 < (p : Rat) := by grind
    have cancel := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hp')
    have nonneg : 0 ≤ 1/(p : Rat) := by
      apply Rat.le_of_mul_le_mul_right _ hp'
      rw [cancel, Rat.zero_mul]
      decide
    have one : 1/(p : Rat) ≤ 1 := by
      apply Rat.le_of_mul_le_mul_right _ hp'
      rw [cancel, Rat.one_mul]
      exact h
    refine ⟨nonneg, ?_⟩
    rcases hm with rfl | rfl
    · rw [Rat.pow_one, ← Rat.mul_assoc, Rat.mul_comm (p : Rat), cancel]
      grind
    · rw [Rat.pow_succ, Rat.pow_one]
      calc
        _ = (1 / (p : Rat) * p) * (1 / (p : Rat) * p) := by grind
        _ ≤ 4 := by rw [cancel]; decide +kernel
  next => simp

theorem central_decay (k : Nat) :
    1 ≤ ((2^k : Nat) : Rat) * (((3/4 : Rat)^k) * (3/4 : Rat)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ]
    have h : (3/4 : Rat) = 3 * (1/4 : Rat) := by decide +kernel
    have f : (1/4 : Rat) * 4 = 1 := by decide +kernel
    change 1 ≤ ((2^k : Nat) : Rat) * 2 * _
    grind

theorem central_cube (a p q r : Rat) (ha : 0 < a) (le : a ≤ p)
    (hr : 0 ≤ r) (geo : 1 ≤ a * (r*r)) (hq : 0 ≤ q) (u : p^3 * (q*q) ≤ 4) :
    a * q ≤ 2 * r := by
  have an := Rat.le_of_lt ha
  have pn := Rat.le_trans an le
  have sq : a*a ≤ p*p := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right le an)
    (Rat.mul_le_mul_of_nonneg_left le pn)
  have cube : a*a*a ≤ p*p*p := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right sq an)
    (Rat.mul_le_mul_of_nonneg_left le (Rat.mul_nonneg pn pn))
  have c := Rat.mul_le_mul_of_nonneg_right cube (Rat.mul_nonneg hq hq)
  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_one] at u
  apply Rat.not_lt.mp
  intro bad
  have v := Rat.mul_lt_mul_of_pos_right bad (Rat.mul_pos ha
    (show 0 < q by
      apply Rat.lt_of_le_of_ne hq
      intro h
      rw [← h, Rat.mul_zero] at bad
      grind))
  have w := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt bad)
    (show 0 ≤ 2*r by grind)
  have t := Rat.mul_lt_mul_of_pos_left (show 2*r*(2*r) < a*q*(a*q) by grind) ha
  grind

theorem central_cubic_summable (good : Nat → Bool) : (centralBlocks good).Schatten 3 := by
  refine ⟨2/(1-3/4), fun f hf => dyadic_majorant f
    (by decide +kernel : (0 : Rat) ≤ 3/4) (by decide +kernel) ?_⟩
  intro k i _
  have h := hf (2^k+i)
  have hr : 0 ≤ (3/4 : Rat)^k := Rat.pow_nonneg (by decide +kernel)
  simp only [centralBlocks] at h
  obtain ⟨hq, hu⟩ := h
  split at hu
  · have pos : ((0 : Nat) : Rat) < ((2^k : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
    exact central_cube _ _ _ _ pos (Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _))
      hr (central_decay k) hq hu
  · rw [hu, Rat.mul_zero]
    grind

theorem central_exact (good : Nat → Bool) (pos : ∀ p, good p = true → 1 ≤ p)
    (p : PrimeReciprocalDivergence good) :
    ¬ (centralBlocks good).Schatten 1 ∧ ¬ (centralBlocks good).Schatten 2 ∧
      (centralBlocks good).Schatten 3 := by
  have no : ∀ m, m = 1 ∨ m = 2 → ¬ (centralBlocks good).Schatten m := by
    rintro m hm ⟨B, hB⟩
    obtain ⟨n, hn⟩ := p.unbounded B
    exact (Rat.not_lt.mpr (hB _ (central_minorant good pos hm) n)) hn
  exact ⟨no 1 (.inl rfl), no 2 (.inr rfl), central_cubic_summable good⟩

end Strike8A

/- Dependency audit of every named theorem and executable definition. -/
#print axioms Strike8A.RankedLattice.meet_mono
#print axioms Strike8A.RankedLattice.rank_rectangle
#print axioms Strike8A.SubspaceFlags.grid
#print axioms Strike8A.SubspaceFlags.dim_ambient
#print axioms Strike8A.jetSum
#print axioms Strike8A.jetCount
#print axioms Strike8A.jetCount_cast
#print axioms Strike8A.jetSum_add
#print axioms Strike8A.jetSum_sub
#print axioms Strike8A.jetSum_scalar
#print axioms Strike8A.jetSum_comm
#print axioms Strike8A.jet_telescope
#print axioms Strike8A.jet_weighted_telescope
#print axioms Strike8A.JetGrid.P
#print axioms Strike8A.JetGrid.Q
#print axioms Strike8A.JetGrid.P_decreasing
#print axioms Strike8A.JetGrid.Q_decreasing
#print axioms Strike8A.JetGrid.m
#print axioms Strike8A.JetGrid.m_exact
#print axioms Strike8A.JetGrid.row_mass
#print axioms Strike8A.JetGrid.column_mass
#print axioms Strike8A.JetGrid.mass
#print axioms Strike8A.JetGrid.shift
#print axioms Strike8A.JetGrid.degreeP
#print axioms Strike8A.JetGrid.degreeQ
#print axioms Strike8A.JetGrid.conservation
#print axioms Strike8A.JetGrid.relative_position_shift
#print axioms Strike8A.SubspaceFlags.dimP
#print axioms Strike8A.SubspaceFlags.dimQ
#print axioms Strike8A.SubspaceFlags.conservation
#print axioms Strike8A.SectionDivisor.inJet
#print axioms Strike8A.SectionDivisor.totalOrder
#print axioms Strike8A.SectionDivisor.order_insert
#print axioms Strike8A.SectionDivisor.order_upper
#print axioms Strike8A.SectionDivisor.order_lower
#print axioms Strike8A.stepanov_vanishing_bound
#print axioms Strike8A.BinaryJets.Vec
#print axioms Strike8A.BinaryJets.prepend
#print axioms Strike8A.BinaryJets.prepend_inj
#print axioms Strike8A.BinaryJets.vectors
#print axioms Strike8A.BinaryJets.length_vectors
#print axioms Strike8A.BinaryJets.nodup_vectors
#print axioms Strike8A.BinaryJets.mem_vectors
#print axioms Strike8A.BinaryJets.pigeonhole
#print axioms Strike8A.BinaryJets.zeroVec
#print axioms Strike8A.BinaryJets.addVec
#print axioms Strike8A.BinaryJets.dot
#print axioms Strike8A.BinaryJets.evaluate
#print axioms Strike8A.BinaryJets.xor_exchange
#print axioms Strike8A.BinaryJets.dot_add
#print axioms Strike8A.BinaryJets.auxiliary_section_exists
#print axioms Strike8A.BinaryJets.stepanov_elimination
#print axioms Strike8A.BinaryJets.sampleMatrix
#print axioms Strike8A.BinaryJets.sampleSection
#print axioms Strike8A.BinaryJets.sample_section
#print axioms Strike8A.coordinateLattice
#print axioms Strike8A.crossingFlags
#print axioms Strike8A.crossing_example
#print axioms Strike8A.decideSkolemBounded
#print axioms Strike8A.skolem_window_iff
#print axioms Strike8A.skolem_decidable_of_effective_bound
#print axioms Strike8A.skolemDecision
#print axioms Strike8A.sumTerms
#print axioms Strike8A.PrimitiveZero
#print axioms Strike8A.primitive_subsum_of_zero
#print axioms Strike8A.allSublists
#print axioms Strike8A.mem_allSublists
#print axioms Strike8A.maxIndex
#print axioms Strike8A.le_maxIndex
#print axioms Strike8A.effectiveBoundOfSubspace
#print axioms Strike8A.onResidue
#print axioms Strike8A.skolem_iff_residue
#print axioms Strike8A.zero_of_identically_zero_residue
#print axioms Strike8A.skolemDecisionOfResidues
#print axioms Strike8A.UniformSkolem
#print axioms Strike8A.UniformResidueSkolem
#print axioms Strike8A.restrictSkolem
#print axioms Strike8A.assembleSkolem
#print axioms Strike8A.uniform_skolem_iff_residues
#print axioms Strike8A.SkolemClass.search
#print axioms Strike8A.SkolemClass.correct
#print axioms Strike8A.skolemClassSearch
#print axioms Strike8A.skolem_class_search_iff
#print axioms Strike8A.skolem_true_of_zero_class
#print axioms Strike8A.SkolemClass.cutoff
#print axioms Strike8A.SkolemClass.stable
#print axioms Strike8A.periodicStart
#print axioms Strike8A.periodic_tail
#print axioms Strike8A.LinearRecurrence.step
#print axioms Strike8A.LinearRecurrence.state
#print axioms Strike8A.evalRec
#print axioms Strike8A.positive_sum_of_nonempty
#print axioms Strike8A.positive_state
#print axioms Strike8A.delayedThree
#print axioms Strike8A.positiveFour
#print axioms Strike8A.delayed_three_window
#print axioms Strike8A.positive_four_window
#print axioms Strike8A.positive_four_no_zero
#print axioms Strike8A.GapInvariant
#print axioms Strike8A.delayed_three_gap
#print axioms Strike8A.delayed_three_above
#print axioms Strike8A.delayed_three_exact
#print axioms Strike8A.mixedExample
#print axioms Strike8A.oddTerms
#print axioms Strike8A.oddHeight
#print axioms Strike8A.oddHeightCap
#print axioms Strike8A.oddGrowth
#print axioms Strike8A.mixedOddBound
#print axioms Strike8A.mixedCertificate
#print axioms Strike8A.mixed_certificate_check
#print axioms Strike8A.rationalCut
#print axioms Strike8A.RealCut.onLine
#print axioms Strike8A.P124Parameters.margin
#print axioms Strike8A.P124Row.lower
#print axioms Strike8A.P124Row.upper
#print axioms Strike8A.P124Row.rigidity
#print axioms Strike8A.P124Row.extinction
#print axioms Strike8A.P124Row.split
#print axioms Strike8A.PillarRow.join
#print axioms Strike8A.P124Row.join_split
#print axioms Strike8A.PillarRow.split_join
#print axioms Strike8A.P124Row.strict_separation
#print axioms Strike8A.JetTest.toMaster
#print axioms Strike8A.JetTest.byDegree
#print axioms Strike8A.JetTest.identical_rows
#print axioms Strike8A.JetTest.eliminate
#print axioms Strike8A.DegreeWalk.total
#print axioms Strike8A.DegreeWalk.cancellation
#print axioms Strike8A.MotivicLData.center
#print axioms Strike8A.MotivicLData.boundary
#print axioms Strike8A.MotivicLData.Automorphy
#print axioms Strike8A.MotivicLData.RH
#print axioms Strike8A.MotivicLData.normalization
#print axioms Strike8A.StepanovShtukaZeroLock.zero_free
#print axioms Strike8A.RH_of_automorphy
#print axioms Strike8A.RH_for_E_over_Q
#print axioms Strike8A.RH_for_Motive
#print axioms Strike8A.Controls.margins
#print axioms Strike8A.Controls.activeTest
#print axioms Strike8A.Controls.sharp_threshold
#print axioms Strike8A.Controls.points
#print axioms Strike8A.Controls.modelTest
#print axioms Strike8A.Controls.modelLock
#print axioms Strike8A.Controls.realized_model
#print axioms Strike8A.ratPartial
#print axioms Strike8A.ratPartial_upper
#print axioms Strike8A.slab
#print axioms Strike8A.dyadic
#print axioms Strike8A.slab_upper
#print axioms Strike8A.dyadic_majorant
#print axioms Strike8A.reciprocalGood
#print axioms Strike8A.PrimeDiagonal.Schatten
#print axioms Strike8A.momentExponent
#print axioms Strike8A.criticalAbscissa
#print axioms Strike8A.exponent_at_boundary
#print axioms Strike8A.exponent_above_boundary
#print axioms Strike8A.PrimeDiagonal.schatten_iff
#print axioms Strike8A.central_schatten
#print axioms Strike8A.finite_jet_separation
#print axioms Strike8A.centralBlocks
#print axioms Strike8A.central_minorant
#print axioms Strike8A.central_decay
#print axioms Strike8A.central_cube
#print axioms Strike8A.central_cubic_summable
#print axioms Strike8A.central_exact
