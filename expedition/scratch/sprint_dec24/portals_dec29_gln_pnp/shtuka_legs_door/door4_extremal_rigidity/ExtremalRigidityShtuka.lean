import Init

/-!
Standalone finite operators. The first theorem works with arbitrary observable
equivalence. The specialization uses pointwise membership as its observation.
The second part models a finite chain by its intersection-rank tables.
-/

set_option autoImplicit false
namespace Door4

universe u v w

theorem fixed_of_unique {C : Type u} {P : C → Prop} {R : C → C → Prop}
    {z : C} (hz : P z) (unique : ∀ y, P y → R z y)
    (f : C → C) (preserve : ∀ y, P y → P (f y)) : R z (f z) :=
  unique _ (preserve z hz)

theorem fixed_iff_feasible {C : Type u} {P : C → Prop} {R : C → C → Prop}
    {z : C} (hz : P z) (unique : ∀ y, P y → R z y)
    (sat : ∀ x y, R x y → P x → P y) (f : C → C) : R z (f z) ↔ P (f z) :=
  ⟨fun h => sat _ _ h hz, unique _⟩

abbrev Family (S : Type u) (A : Type v) := S → Int → A → Prop

namespace Family
variable {S : Type u} {A : Type v} {G : Type w}

def Same (Y Z : Family S A) : Prop := ∀ s b x, Y s b x ↔ Z s b x

def insertOne (one : A) (Y : Family S A) : Family S A :=
  fun s a x => Y s a x ∨ (a = 0 ∧ x = one)

def cut (mul : A → A → A) (s : S) (a : Int) (x : A) (Y : Family S A) :
    Family S A := fun t b y => Y t b y ∧ (t = s → Y s (a+b) (mul x y))

/-- For an increasing filtration over a trivially valued field use
    test k z x := (k < 0 → trace (z*x) = 0). -/
def polar (test : Int → A → A → Prop) (Y : Family S A) : Family S A :=
  fun s a x => ∀ b z, Y s b z → test (a+b) z x

structure Laws (Y : Family S A) (one : A) (mul : A → A → A)
    (test : Int → A → A → Prop) (dilate : G → S → S) (conj : G → A → A) : Prop where
  transport : ∀ g s a x, Y (dilate g s) a x ↔ Y s a (conj g x)
  unit : ∀ s, Y s 0 one
  product : ∀ s a b x y, Y s a x → Y s b y → Y s (a+b) (mul x y)
  selfDual : Same Y (polar test Y)

/-- Pull back by inverse conjugation at the dilated scale. -/
def move (dilate : S → S) (inv : A → A) (Y : Family S A) : Family S A :=
  fun s a x => Y (dilate s) a (inv x)

theorem rigidity (low short : Family S A → Prop) (Z : Family S A)
    (hz : low Z ∧ short Z) (unique : ∀ Y, low Y ∧ short Y → Same Z Y)
    (one : A) (mul : A → A → A) (test : Int → A → A → Prop)
    (dilate : G → S → S) (conj inv : G → A → A)
    (undo : ∀ g x, inv g (conj g x) = x)
    (ht : ∀ g Y, low Y ∧ short Y →
      low (move (dilate g) (inv g) Y) ∧ short (move (dilate g) (inv g) Y))
    (hu : ∀ Y, low Y ∧ short Y → low (insertOne one Y) ∧ short (insertOne one Y))
    (hm : ∀ Y, low Y ∧ short Y → ∀ s a x, Y s a x →
      low (cut mul s a x Y) ∧ short (cut mul s a x Y))
    (hd : ∀ Y, low Y ∧ short Y → low (polar test Y) ∧ short (polar test Y)) :
    Laws Z one mul test dilate conj := by
  constructor
  · intro g s a x
    have h := (unique _ (ht g Z hz) s a (conj g x)).symm
    unfold move at h
    rwa [undo] at h
  · intro s
    exact (unique _ (hu Z hz) s 0 one).mpr (.inr ⟨rfl, rfl⟩)
  · intro s a b x y hx hy
    exact ((unique _ (hm Z hz s a x hx) s b y).mp hy).2 rfl
  · exact unique _ (hd Z hz)

end Family

/-! A nonconstant two-scale example. Four matrix units suffice. The trace
budget pairs *any* two members with negative total grade. No product
closure, dual equality or transport occurs in the predicate. -/
namespace Matrix2

abbrev M := Bool → Bool → Int
abbrev F := Family Bool M
def wt (s i : Bool) : Int := if i = s then 0 else 1
def deg (s i j : Bool) := wt s i - wt s j
def std : F := fun s a x => ∀ i j, a < deg s i j → x i j = 0
def unit : M := fun i j => if i = j then 1 else 0
def plus (x y : M) : M := fun i j => x i j + y i j
def mul (x y : M) : M := fun i j => x i false * y false j + x i true * y true j
def tr (x : M) := x false false + x true true
def test (k : Int) (z x : M) := k < 0 → tr (mul z x) = 0
def E (i j : Bool) (c : Int) : M := fun k l => if k = i ∧ l = j then c else 0
def flip (x : M) : M := fun i j => x (!i) (!j)

def J : M := fun i j => if i = j then 0 else 1

theorem flip_inner (x : M) : flip x = mul (mul J x) J := by
  funext i j
  cases i <;> cases j <;> simp [flip, mul, J]

theorem involution : mul J J = unit := by
  funext i j
  cases i <;> cases j <;> decide

theorem cyclic (x y : M) : tr (mul x y) = tr (mul y x) := by
  unfold tr mul
  simp only [Int.mul_comm]
  omega

def low (Y : F) : Prop :=
  (∀ s a x y, Y s a x → Y s a y → Y s a (plus x y)) ∧
  (∀ s a x, Y s a x → Family.polar test Y s a x)
def short (Y : F) : Prop :=
  ∀ s a i j c, (deg s i j ≤ a ∨ c = 0) → Y s a (E i j c)

/-- On submodule filtrations it suffices to check just the four
    generators at their assigned grades, for each scale. -/
theorem short_of_generators {Y : F}
    (zero : ∀ s a, Y s a (fun _ _ => 0))
    (inc : ∀ s a b x, a ≤ b → Y s a x → Y s b x)
    (smul : ∀ s a x (c : Int), Y s a x → Y s a (fun i j => c * x i j))
    (basis : ∀ s i j, Y s (deg s i j) (E i j 1)) : short Y := by
  intro s a i j c hc
  rcases hc with h | rfl
  · have e : E i j c = (fun k l => c * E i j 1 k l) := by
      funext k l
      unfold E
      split <;> simp
    rw [e]
    exact smul _ _ _ _ (inc _ _ _ _ h (basis s i j))
  · have e : E i j 0 = (fun _ _ => 0) := by funext k l; simp [E]
    rw [e]
    exact zero s a

theorem units : short std := by
  intro s a i j c hc k l h
  unfold E
  split
  · next p => obtain ⟨rfl, rfl⟩ := p; omega
  · rfl

theorem lower {Y : F} (hl : low Y) (hs : short Y) (s : Bool) (a : Int)
    (x : M) (hx : std s a x) : Y s a x := by
  have part (i j : Bool) : Y s a (E i j (x i j)) := by
    apply hs
    by_cases h : a < deg s i j
    · exact .inr (hx i j h)
    · exact .inl (by omega)
  have splitX : x = plus (plus (E false false (x false false)) (E false true (x false true)))
      (plus (E true false (x true false)) (E true true (x true true))) := by
    funext i j
    cases i <;> cases j <;> simp [plus, E]
  rw [splitX]
  exact hl.1 s a _ _ (hl.1 s a _ _ (part _ _) (part _ _)) (hl.1 s a _ _ (part _ _) (part _ _))

theorem upper {Y : F} (hs : short Y) (s : Bool) (a : Int)
    (x : M) (hx : Family.polar test Y s a x) : std s a x := by
  intro i j hij
  have hp : a + deg s j i < 0 := by unfold deg at *; omega
  have h := hx _ _ (hs s (deg s j i) j i 1 (.inl (Int.le_refl _))) hp
  cases i <;> cases j <;> simpa [tr, mul, E] using h

theorem product (s : Bool) (a b : Int) (x y : M) (hx : std s a x) (hy : std s b y) :
    std s (a+b) (mul x y) := by
  intro i j h
  have term (k : Bool) : x i k * y k j = 0 := by
    by_cases h₁ : a < deg s i k
    · rw [hx i k h₁, Int.zero_mul]
    · have h₂ : b < deg s k j := by unfold deg at *; omega
      rw [hy k j h₂, Int.mul_zero]
  simp [mul, term]

theorem budget : low std := by
  constructor
  · intro s a x y hx hy i j h
    simp [plus, hx i j h, hy i j h]
  · intro s a x hx b z hz h
    have mm := product s b a z x hz hx
    unfold tr
    rw [mm false false (by unfold deg; omega), mm true true (by unfold deg; omega)]
    rfl

theorem unique (Y : F) (h : low Y ∧ short Y) : Family.Same std Y :=
  fun s a x => ⟨lower h.1 h.2 s a x, fun hx => upper h.2 s a x (h.1.2 s a x hx)⟩

theorem eq_std (Y : F) (h : low Y ∧ short Y) : Y = std :=
  funext fun s => funext fun a => funext fun x => propext (unique Y h s a x).symm

/-- Stability under transport follows directly from the constraints,
    before invoking uniqueness or identifying the optimum. -/
theorem move_preserves (Y : F) (h : low Y ∧ short Y) :
    low (Family.move Bool.not flip Y) ∧ short (Family.move Bool.not flip Y) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s a x y hx hy
    exact h.1.1 (!s) a (flip x) (flip y) hx hy
  · intro s a x hx b z hz hab
    have pair := h.1.2 (!s) a (flip x) hx b (flip z) hz hab
    simp only [tr, mul, flip, Bool.not_false, Bool.not_true] at pair ⊢
    omega
  · intro s a i j c hc
    have sw : deg (!s) (!i) (!j) = deg s i j := by
      cases s <;> cases i <;> cases j <;> decide
    have change : flip (E i j c) = E (!i) (!j) c := by
      funext k l
      cases i <;> cases j <;> cases k <;> cases l <;> rfl
    unfold Family.move
    rw [change]
    exact h.2 (!s) a (!i) (!j) c (by rw [sw]; exact hc)

theorem witness : Family.Laws std unit mul test (fun _ : Unit => Bool.not) (fun _ => flip) := by
  have good : low std ∧ short std := ⟨budget, units⟩
  have ok (Y : F) (he : Y = std) : low Y ∧ short Y := he.symm ▸ good
  apply Family.rigidity low short std good unique unit mul test _ _ (fun _ => flip)
  · intro g x
    funext i j
    simp [flip]
  · exact fun _ => move_preserves
  · intro Y h
    rw [eq_std Y h]
    apply ok
    funext s a x
    apply propext
    refine ⟨?_, Or.inl⟩
    rintro (hx | ⟨rfl, rfl⟩)
    · exact hx
    · intro i j hij
      unfold unit
      split
      · next he => subst j; unfold deg at hij; omega
      · rfl
  · intro Y h s a x hx
    rw [eq_std Y h] at hx ⊢
    apply ok
    funext t b y
    apply propext
    exact ⟨And.left, fun hy => ⟨hy, fun he => product s a b x y hx (he ▸ hy)⟩⟩
  · intro Y h
    rw [eq_std Y h]
    apply ok
    funext s a x
    exact propext ⟨upper units s a x, budget.2 s a x⟩

theorem all_minimizers (Y : F) (h : low Y ∧ short Y) :
    Family.Laws Y unit mul test (fun _ : Unit => Bool.not) (fun _ => flip) := by
  rw [eq_std Y h]
  exact witness

theorem distinct_scales :
    std false (-1) (E false true 1) ∧ ¬std true (-1) (E false true 1) := by
  exact ⟨units _ _ _ _ _ (.inl (by decide)), fun h => absurd (h false true (by decide)) (by decide)⟩

end Matrix2

namespace Jets

/-- Integer summation over [0,h). -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | h+1, f => total h f + f h

theorem total_congr (h : Nat) {f g : Nat → Int} (e : ∀ i, f i = g i) :
    total h f = total h g := by rw [funext e]

theorem total_zero (h : Nat) : total h (fun _ => 0) = 0 := by
  induction h <;> simp_all [total]

theorem total_add (h : Nat) (f g : Nat → Int) :
    total h (fun i => f i + g i) = total h f + total h g := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [total, ih]; omega

theorem total_sub (h : Nat) (f g : Nat → Int) :
    total h (fun i => f i - g i) = total h f - total h g := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [total, ih]; omega

theorem total_mul (h : Nat) (f : Nat → Int) (k : Int) :
    total h (fun i => f i * k) = total h f * k := by
  induction h <;> simp_all [total, Int.add_mul]

theorem total_nonneg (h : Nat) (f : Nat → Int) (hf : ∀ i, 0 ≤ f i) : 0 ≤ total h f := by
  induction h with
  | zero => exact Int.le_refl _
  | succ h ih => exact Int.add_nonneg ih (hf h)

theorem exchange (h k : Nat) (f : Nat → Nat → Int) :
    total h (fun i => total k (f i)) = total k (fun j => total h (fun i => f i j)) := by
  induction h with
  | zero => exact (total_zero k).symm
  | succ h ih => simp only [total, ih, total_add]

theorem telescope (h : Nat) (p : Nat → Int) :
    total h (fun i => p i - p (i+1)) = p 0 - p h := by
  induction h with
  | zero => simp [total]
  | succ h ih => simp only [total, ih]; omega

def degree (h : Nat) (p : Nat → Int) := total h (fun i => p (i+1))

theorem moment (h : Nat) (p : Nat → Int) :
    total h (fun i => (p i - p (i+1)) * (i : Int)) = degree h p - p h * (h : Int) := by
  unfold degree
  induction h with
  | zero => simp [total]
  | succ h ih =>
    rw [total, ih, total]
    simp only [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.sub_mul]
    omega

/-- Pad both flags by zero at a common depth h. The diamond inequality
    follows from the subspace dimension formula. -/
structure Table (n h : Nat) where
  d : Nat → Nat → Int
  origin : d 0 0 = (n : Int)
  bottom : ∀ i, d i h = 0
  right : ∀ j, d h j = 0
  diamond : ∀ i j, d (i+1) j + d i (j+1) ≤ d i j + d (i+1) (j+1)

variable {n h : Nat}
namespace Table

def rev (t : Table n h) : Table n h where
  d i j := t.d j i
  origin := t.origin
  bottom := t.right
  right := t.bottom
  diamond i j := by have := t.diamond j i; omega

def first (t : Table n h) (i : Nat) := t.d i 0
def last (t : Table n h) (j : Nat) := t.d 0 j
def m (t : Table n h) (i j : Nat) :=
  t.d i j - t.d (i+1) j - t.d i (j+1) + t.d (i+1) (j+1)

theorem m_nonneg (t : Table n h) (i j : Nat) : 0 ≤ t.m i j := by
  have := t.diamond i j
  unfold m
  omega

theorem m_rev (t : Table n h) (i j : Nat) : t.rev.m j i = t.m i j := by
  simp only [m, rev]
  omega

theorem row (t : Table n h) (i : Nat) :
    total h (t.m i) = t.first i - t.first (i+1) := by
  have e := telescope h (fun j => t.d i j - t.d (i+1) j)
  rw [t.bottom, t.bottom] at e
  refine (total_congr h (f := t.m i)
    (g := fun j => (t.d i j - t.d (i+1) j) - (t.d i (j+1) - t.d (i+1) (j+1)))
    (by intro j; unfold m; omega)).trans ?_
  unfold first
  omega

theorem column (t : Table n h) (j : Nat) :
    total h (fun i => t.m i j) = t.last j - t.last (j+1) := by
  refine (total_congr h (g := t.rev.m j) (fun i => (t.m_rev i j).symm)).trans ?_
  exact t.rev.row j

theorem mass (t : Table n h) : total h (fun i => total h (t.m i)) = (n : Int) := by
  rw [total_congr h t.row, telescope]
  simp [first, t.right, t.origin]

/-- A finite multiset via integration against integer test functions.
    Indicators recover its counts, id its weight, and constant 1 its size. -/
def pos (t : Table n h) (f : Int → Int) : Int :=
  total h fun i => total h fun j => t.m i j * f ((j : Int) - (i : Int))

def count (t : Table n h) (v : Int) := t.pos (fun k => if k = v then 1 else 0)

theorem count_nonneg (t : Table n h) (v : Int) : 0 ≤ t.count v := by
  apply total_nonneg
  intro i
  apply total_nonneg
  intro j
  dsimp only
  split
  · simpa using t.m_nonneg i j
  · simp

theorem size (t : Table n h) : t.pos (fun _ => 1) = (n : Int) := by
  simpa [pos] using t.mass

theorem antisymmetry (t : Table n h) (f : Int → Int) :
    t.rev.pos f = t.pos (fun k => f (-k)) := by
  unfold pos
  rw [exchange]
  apply total_congr
  intro i
  apply total_congr
  intro j
  simp only [m_rev, Int.neg_sub]

theorem count_rev (t : Table n h) (v : Int) : t.rev.count v = t.count (-v) := by
  unfold count
  rw [antisymmetry]
  apply congrArg t.pos
  funext k
  by_cases e : -k = v
  · simp [show k = -v by omega]
  · simp [e, show k ≠ -v by omega]

theorem weight (t : Table n h) : t.pos id = degree h t.last - degree h t.first := by
  have r : total h (fun i => total h (fun j => t.m i j * (i : Int))) = degree h t.first := by
    simp only [total_mul, row, moment]
    simp [first, t.right]
  have c : total h (fun i => total h (fun j => t.m i j * (j : Int))) = degree h t.last := by
    rw [exchange]
    simp only [total_mul, column, moment]
    simp [last, t.bottom]
  unfold pos
  simp only [id, Int.mul_sub, total_sub, c, r]

end Table

/-- One table per leg, with the same profile at the exit of one leg and
    entrance of the next. No weight or degree identity is assumed. -/
structure Steps (n h r : Nat) where
  profile : Nat → Nat → Int
  edge : Nat → Table n h
  input : ∀ k, k < r → (edge k).first = profile k
  output : ∀ k, k < r → (edge k).last = profile (k+1)

theorem boundary {r : Nat} (s : Steps n h r) (k : Nat) (hk : k ≤ r) :
    total k (fun i => (s.edge i).pos id) = degree h (s.profile k) - degree h (s.profile 0) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih (by omega), Table.weight, s.input k hk, s.output k hk]
    omega

theorem compact_support {r : Nat} (s : Steps n h r)
    (closed : s.profile r = s.profile 0) :
    total r (fun i => (s.edge i).pos id) = 0 := by
  rw [boundary s r (Nat.le_refl _), closed, Int.sub_self]

theorem total_congr_lt (h : Nat) {f g : Nat → Int} (e : ∀ i, i < h → f i = g i) :
    total h f = total h g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [total, total, ih (fun i hi => e i (by omega)), e h (by omega)]

theorem single (h k : Nat) (hk : k < h) (f : Nat → Int)
    (e : ∀ i, i < h → i ≠ k → f i = 0) : total h f = f k := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [total]
    by_cases he : h = k
    · have hz : total h f = 0 :=
        (total_congr_lt h (g := fun _ => 0) (fun i hi => e i (by omega) (by omega))).trans
          (total_zero h)
      rw [hz, he, Int.zero_add]
    · rw [ih (by omega) (fun i hi => e i (by omega)), e h (by omega) he, Int.add_zero]

/-- The window (a_j,t*a_j] is crossed exactly when the predicate
    mu_i > a_j changes from false to true at the next orbit point. -/
def crosses (past : Nat → Nat → Bool) (i j : Nat) : Prop :=
  past i j = false ∧ past (i+1) j = true

/-- Sample the dilation condition on any finite orbit mu_i = t^i mu_0
    bracketing the compact support and all legs. The leg type is its action
    on integer test functions. Off windows, equality of profiles suffices. -/
structure Orbit (n h ticks legs : Nat) extends Steps n h ticks where
  past : Nat → Nat → Bool
  leg : Nat → (Int → Int) → Int
  below : ∀ j, j < legs → past 0 j = false
  above : ∀ j, j < legs → past ticks j = true
  monotone : ∀ i j, i < ticks → j < legs → past i j = true → past (i+1) j = true
  disjoint : ∀ i j k, i < ticks → j < legs → k < legs →
    crosses past i j → crosses past i k → j = k
  invariant : ∀ i, i < ticks → (∀ j, j < legs → ¬crosses past i j) →
    profile (i+1) = profile i
  modification : ∀ i j, i < ticks → j < legs → crosses past i j → (edge i).pos = leg j
  compact : profile ticks = profile 0

namespace Orbit
variable {ticks legs : Nat} (o : Orbit n h ticks legs)

def residual (i j : Nat) : Int := if o.past i j then 0 else o.leg j id
def charge (i j : Nat) := o.residual i j - o.residual (i+1) j

theorem off (i j : Nat) (hi : i < ticks) (hj : j < legs) (h₀ : ¬crosses o.past i j) :
    o.charge i j = 0 := by
  have a := o.monotone i j hi hj
  unfold crosses at h₀
  unfold charge residual
  cases h₁ : o.past i j <;> cases h₂ : o.past (i+1) j <;> simp_all

theorem per_tick (i : Nat) (hi : i < ticks) :
    total legs (o.charge i) = (o.edge i).pos id := by
  by_cases e : ∃ j, j < legs ∧ crosses o.past i j
  · obtain ⟨j,hj,hc⟩ := e
    have hz (k : Nat) (hk : k < legs) (hne : k ≠ j) : o.charge i k = 0 :=
      o.off i k hi hk (fun h' => hne (o.disjoint i k j hi hk hj h' hc))
    rw [single legs j hj _ hz, o.modification i j hi hj hc]
    simp [charge, residual, hc.1, hc.2]
  · have hn (j : Nat) (hj : j < legs) : ¬crosses o.past i j :=
      fun hc => e ⟨j,hj,hc⟩
    rw [total_congr_lt legs (g := fun _ => 0) (fun j hj => o.off i j hi hj (hn j hj)),
        total_zero, Table.weight, o.input i hi, o.output i hi, o.invariant i hi hn, Int.sub_self]

theorem per_leg (j : Nat) (hj : j < legs) :
    total ticks (fun i => o.charge i j) = o.leg j id := by
  unfold charge
  rw [telescope ticks (fun i => o.residual i j)]
  simp [residual, o.below j hj, o.above j hj]

theorem dilation_conservation : total legs (fun j => o.leg j id) = 0 := by
  have hc := compact_support o.toSteps o.compact
  rw [← total_congr_lt ticks o.per_tick, exchange, total_congr_lt legs o.per_leg] at hc
  exact hc

end Orbit

/-- A line moves up at one leg and down at the other. -/
def up : Table 1 2 where
  d i j := if i = 0 ∧ j ≤ 1 then 1 else 0
  origin := rfl
  bottom i := by simp
  right j := by simp
  diamond i j := by split <;> split <;> split <;> split <;> omega

theorem two_legs : up.count 1 = 1 ∧ up.rev.count (-1) = 1 ∧
    up.pos id = 1 ∧ up.rev.pos id = -1 := by decide

def lineEdge (i : Nat) : Table 1 2 := if i = 0 then up else up.rev

theorem crossed_iff (i j : Nat) :
    crosses (fun a b => decide (b < a)) i j ↔ i = j := by
  simp [crosses]
  omega

/-- A closed orbit with two nonzero, opposite modifications. -/
def lineOrbit : Orbit 1 2 2 2 where
  profile i := if i = 1 then up.last else up.first
  edge := lineEdge
  input i hi := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  output i hi := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  past i j := decide (j < i)
  leg j := (lineEdge j).pos
  below j _ := by simp
  above j hj := by simpa using hj
  monotone i j _ _ := by simp; omega
  disjoint i j k _ _ _ hj hk := ((crossed_iff i j).mp hj).symm.trans ((crossed_iff i k).mp hk)
  invariant i hi hn := False.elim (hn i hi ((crossed_iff i i).mpr rfl))
  modification i j _ _ hij := by rw [(crossed_iff i j).mp hij]
  compact := rfl

theorem lineOrbit_checked : total 2 (fun j => lineOrbit.leg j id) = 0 :=
  lineOrbit.dilation_conservation

end Jets
end Door4
