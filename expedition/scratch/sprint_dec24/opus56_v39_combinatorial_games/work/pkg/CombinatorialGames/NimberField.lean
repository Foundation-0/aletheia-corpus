import CombinatorialGames.Impartial

/-!
# Conway's nim multiplication

The product is defined by the mex recursion on all natural numbers. The ring laws, the absence of
zero divisors, inverses, the Fermat blocks `2 ^ 2 ^ k`, and the exact list of closed initial
blocks are proved without any size limit.
-/

namespace CombinatorialGames

/-- Conway's product: `a ⊗ b` is the mex of `x ⊗ b ^^^ a ⊗ y ^^^ x ⊗ y` over `x < a`, `y < b`. -/
def nimMul (a b : Nat) : Nat :=
  mex ((List.range a).attach.flatMap fun x => (List.range b).attach.map fun y =>
    nimMul x.1 b ^^^ nimMul a y.1 ^^^ nimMul x.1 y.1)
termination_by a + b
decreasing_by
  · have := List.mem_range.mp x.2; omega
  · have := List.mem_range.mp y.2; omega
  · have := List.mem_range.mp x.2; have := List.mem_range.mp y.2; omega

@[inherit_doc] infixl:70 " ⊗ " => nimMul

theorem nimMul_eq_iff {a b m : Nat} : a ⊗ b = m ↔
    (∀ x, x < a → ∀ y, y < b → x ⊗ b ^^^ a ⊗ y ^^^ x ⊗ y ≠ m) ∧
    (∀ k, k < m → ∃ x, x < a ∧ ∃ y, y < b ∧ x ⊗ b ^^^ a ⊗ y ^^^ x ⊗ y = k) := by
  have hmem : ∀ k, k ∈ ((List.range a).attach.flatMap fun x => (List.range b).attach.map fun y =>
      nimMul x.1 b ^^^ nimMul a y.1 ^^^ nimMul x.1 y.1) ↔
      ∃ x, x < a ∧ ∃ y, y < b ∧ x ⊗ b ^^^ a ⊗ y ^^^ x ⊗ y = k := by
    intro k
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨x, _, h⟩
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
      exact ⟨x.1, List.mem_range.mp x.2, y.1, List.mem_range.mp y.2, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨⟨x, List.mem_range.mpr hx⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨⟨y, List.mem_range.mpr hy⟩, List.mem_attach _ _, rfl⟩⟩
  rw [nimMul, mex_eq_iff, hmem]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx y hy he => h1 ⟨x, hx, y, hy, he⟩, fun k hk => (hmem k).mp (h2 k hk)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun ⟨x, hx, y, hy, he⟩ => h1 x hx y hy he, fun k hk => (hmem k).mpr (h2 k hk)⟩

theorem nimMul_option_ne {a b x y : Nat} (hx : x < a) (hy : y < b) :
    x ⊗ b ^^^ a ⊗ y ^^^ x ⊗ y ≠ a ⊗ b := (nimMul_eq_iff.mp rfl).1 x hx y hy

theorem exists_of_lt_nimMul {a b k : Nat} (h : k < a ⊗ b) :
    ∃ x, x < a ∧ ∃ y, y < b ∧ x ⊗ b ^^^ a ⊗ y ^^^ x ⊗ y = k := (nimMul_eq_iff.mp rfl).2 k h

theorem nimMul_le {a b m : Nat}
    (h : ∀ x, x < a → ∀ y, y < b → x ⊗ b ^^^ a ⊗ y ^^^ x ⊗ y ≠ m) : a ⊗ b ≤ m :=
  Nat.le_of_not_lt fun hlt => by
    obtain ⟨x, hx, y, hy, he⟩ := exists_of_lt_nimMul hlt
    exact h x hx y hy he

theorem nimMul_zero (a : Nat) : a ⊗ 0 = 0 :=
  nimMul_eq_iff.mpr ⟨fun _ _ y hy => absurd hy (Nat.not_lt_zero y),
    fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem zero_nimMul (a : Nat) : 0 ⊗ a = 0 :=
  nimMul_eq_iff.mpr ⟨fun x hx => absurd hx (Nat.not_lt_zero x),
    fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem nimMul_comm (a b : Nat) : a ⊗ b = b ⊗ a := by
  refine nimMul_eq_iff.mpr ⟨fun x hx y hy he => ?_, fun k hk => ?_⟩
  · rw [nimMul_comm x b, nimMul_comm a y, nimMul_comm x y, Nat.xor_comm (b ⊗ x)] at he
    exact nimMul_option_ne hy hx he
  · obtain ⟨y, hy, x, hx, he⟩ := exists_of_lt_nimMul hk
    refine ⟨x, hx, y, hy, ?_⟩
    rw [nimMul_comm x b, nimMul_comm a y, nimMul_comm x y, Nat.xor_comm (b ⊗ x)]
    exact he
termination_by a + b

theorem nimMul_one (a : Nat) : a ⊗ 1 = a := by
  refine nimMul_eq_iff.mpr ⟨fun x hx y hy => ?_, fun k hk => ⟨k, hk, 0, Nat.one_pos, ?_⟩⟩
  · obtain rfl : y = 0 := by omega
    rw [nimMul_one x, nimMul_zero, nimMul_zero, Nat.xor_zero, Nat.xor_zero]; omega
  · rw [nimMul_one k, nimMul_zero, nimMul_zero, Nat.xor_zero, Nat.xor_zero]
termination_by a

theorem one_nimMul (a : Nat) : 1 ⊗ a = a := by rw [nimMul_comm, nimMul_one]

theorem nimAdd_left_comm (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a, Nat.xor_assoc]

/-- Transfer an equation of XOR sums along a rearrangement. -/
theorem xor_transfer {p q l r : Nat} (h : p = q) (e : l ^^^ r = p ^^^ q) : l = r := by
  rw [h, Nat.xor_self] at e; exact nimAdd_eq_zero_iff.mp e

/-- Rearranges and cancels XOR sums. -/
macro "xor_ac" : tactic => `(tactic|
  simp only [Nat.xor_assoc, Nat.xor_comm, nimAdd_left_comm, Nat.xor_self, nimAdd_cancel_left,
    Nat.xor_zero, Nat.zero_xor])

/-- The key inequality: the four corner products of a proper rectangle never cancel. -/
theorem nimMul_cross_ne {a b x y : Nat} (hx : x ≠ a) (hy : y ≠ b) :
    a ⊗ b ^^^ x ⊗ b ^^^ a ⊗ y ^^^ x ⊗ y ≠ 0 := by
  intro h
  rcases Nat.lt_or_gt_of_ne hx with hx | hx <;> rcases Nat.lt_or_gt_of_ne hy with hy | hy
  · exact nimMul_option_ne hx hy (xor_transfer h (by xor_ac))
  · exact nimMul_option_ne hx hy (xor_transfer h (by xor_ac))
  · exact nimMul_option_ne hx hy (xor_transfer h (by xor_ac))
  · exact nimMul_option_ne hx hy (xor_transfer h (by xor_ac))

/-- **Distributivity** over XOR. -/
theorem nimMul_xor (a b c : Nat) : a ⊗ (b ^^^ c) = a ⊗ b ^^^ a ⊗ c := by
  apply Nat.le_antisymm
  · refine nimMul_le fun x hx y hy he => ?_
    rcases lt_nimAdd_cases hy with h | h
    · have h1 := nimMul_xor x b c
      have h2 := nimMul_xor a (y ^^^ c) c
      have h3 := nimMul_xor x (y ^^^ c) c
      rw [nimAdd_cancel_right] at h2 h3
      rw [h1, h2, h3] at he
      exact nimMul_option_ne hx h (xor_transfer he (by xor_ac))
    · have h1 := nimMul_xor x b c
      have h2 := nimMul_xor a b (b ^^^ y)
      have h3 := nimMul_xor x b (b ^^^ y)
      rw [nimAdd_cancel_left] at h2 h3
      rw [h1, h2, h3] at he
      exact nimMul_option_ne hx h (xor_transfer he (by xor_ac))
  · refine Nat.le_of_not_lt fun hlt => ?_
    rcases lt_nimAdd_cases hlt with h | h
    · obtain ⟨x, hx, y, hy, he⟩ := exists_of_lt_nimMul h
      have h1 := nimMul_xor x b c
      have h2 := nimMul_xor a y c
      have h3 := nimMul_xor x y c
      have hc := nimMul_cross_ne (a := a) (b := b ^^^ c) (x := x) (y := y ^^^ c)
        (Nat.ne_of_lt hx) (fun h => Nat.ne_of_lt hy (nimAdd_right_inj.mp h))
      rw [h1, h2, h3] at hc
      exact hc (xor_transfer he (by xor_ac))
    · obtain ⟨x, hx, y, hy, he⟩ := exists_of_lt_nimMul h
      have h1 := nimMul_xor x b c
      have h2 := nimMul_xor a b y
      have h3 := nimMul_xor x b y
      have hc := nimMul_cross_ne (a := a) (b := b ^^^ c) (x := x) (y := b ^^^ y)
        (Nat.ne_of_lt hx) (fun h => Nat.ne_of_lt hy (nimAdd_left_inj.mp h))
      rw [h1, h2, h3] at hc
      exact hc (xor_transfer he (by xor_ac))
termination_by a + b + c

theorem xor_nimMul (a b c : Nat) : (a ^^^ b) ⊗ c = a ⊗ c ^^^ b ⊗ c := by
  rw [nimMul_comm, nimMul_xor, nimMul_comm c, nimMul_comm c]

theorem nimMul_assoc_le (a b c : Nat)
    (ih : ∀ a' b' c', a' ≤ a → b' ≤ b → c' ≤ c → a' + b' + c' < a + b + c →
      (a' ⊗ b') ⊗ c' = a' ⊗ (b' ⊗ c')) :
    (a ⊗ b) ⊗ c ≤ a ⊗ (b ⊗ c) := by
  refine nimMul_le fun u hu z hz he => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_lt_nimMul hu
  have hc1 := nimMul_cross_ne (a := b) (b := c) (x := y) (y := z)
    (Nat.ne_of_lt hy) (Nat.ne_of_lt hz)
  have hw : y ⊗ c ^^^ b ⊗ z ^^^ y ⊗ z ≠ b ⊗ c := fun h => hc1 (xor_transfer h (by xor_ac))
  have hc2 := nimMul_cross_ne (a := a) (b := b ⊗ c) (Nat.ne_of_lt hx) hw
  simp only [nimMul_xor] at hc2
  simp only [xor_nimMul] at he
  rw [ih x b c (by omega) (by omega) (by omega) (by omega),
    ih a y c (by omega) (by omega) (by omega) (by omega),
    ih x y c (by omega) (by omega) (by omega) (by omega),
    ih a b z (by omega) (by omega) (by omega) (by omega),
    ih x b z (by omega) (by omega) (by omega) (by omega),
    ih a y z (by omega) (by omega) (by omega) (by omega),
    ih x y z (by omega) (by omega) (by omega) (by omega)] at he
  exact hc2 (xor_transfer he (by xor_ac))

/-- **Associativity.** -/
theorem nimMul_assoc (a b c : Nat) : (a ⊗ b) ⊗ c = a ⊗ (b ⊗ c) := by
  apply Nat.le_antisymm
  · exact nimMul_assoc_le a b c fun a' b' c' _ _ _ _ => nimMul_assoc a' b' c'
  · have h := nimMul_assoc_le c b a fun a' b' c' _ _ _ _ => by
      have h := nimMul_assoc c' b' a'
      rw [nimMul_comm a' b', nimMul_comm (b' ⊗ a'), nimMul_comm b' c', nimMul_comm a']
      exact h.symm
    rw [nimMul_comm c b, nimMul_comm (b ⊗ c), nimMul_comm b a, nimMul_comm c] at h
    exact h
termination_by a + b + c

/-- **No zero divisors.** -/
theorem nimMul_ne_zero {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊗ b ≠ 0 := by
  have h := nimMul_option_ne (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
  rw [zero_nimMul, nimMul_zero, zero_nimMul] at h
  exact fun h0 => h h0.symm

theorem nimMul_eq_zero_iff {a b : Nat} : a ⊗ b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact .inl ha
    · by_cases hb : b = 0
      · exact .inr hb
      · exact absurd h (nimMul_ne_zero ha hb)
  · rintro (rfl | rfl)
    · exact zero_nimMul b
    · exact nimMul_zero a

theorem nimMul_left_cancel {a b c : Nat} (ha : a ≠ 0) (h : a ⊗ b = a ⊗ c) : b = c := by
  have h1 : a ⊗ (b ^^^ c) = 0 := by rw [nimMul_xor, h, Nat.xor_self]
  rcases nimMul_eq_zero_iff.mp h1 with h2 | h2
  · exact absurd h2 ha
  · exact nimAdd_eq_zero_iff.mp h2

/-! ## The commutative ring of nimbers

The wrapper lets the `grind` ring solver use the laws proved above. Numerals in this ring are read
modulo two, because the characteristic is two. -/

/-- A natural number with XOR as addition and Conway's product as multiplication. -/
@[ext] structure Nimber where
  /-- The underlying natural number. -/
  val : Nat

namespace Nimber

/-- Powers for the Conway product. -/
def npow (a : Nimber) : Nat → Nimber
  | 0 => ⟨1⟩
  | n + 1 => ⟨(npow a n).val ⊗ a.val⟩

instance : Add Nimber := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Mul Nimber := ⟨fun a b => ⟨a.val ⊗ b.val⟩⟩
instance : Neg Nimber := ⟨fun a => a⟩
instance : Sub Nimber := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : NatCast Nimber := ⟨fun n => ⟨n % 2⟩⟩
instance : IntCast Nimber := ⟨fun n => ⟨(n % 2).toNat⟩⟩
instance (n : Nat) : OfNat Nimber n := ⟨⟨n % 2⟩⟩
instance : HPow Nimber Nat Nimber := ⟨npow⟩
instance : SMul Nat Nimber := ⟨fun n a => ⟨n % 2 ⊗ a.val⟩⟩
instance : SMul Int Nimber := ⟨fun n a => ⟨(n % 2).toNat ⊗ a.val⟩⟩

theorem mod_two_succ (n : Nat) : (n + 1) % 2 = n % 2 ^^^ 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h, show (n + 1) % 2 = 1 by omega]; rfl
  · rw [h, show (n + 1) % 2 = 0 by omega]; rfl

instance : Lean.Grind.CommRing Nimber where
  add_zero a := Nimber.ext (Nat.xor_zero a.val)
  add_comm a b := Nimber.ext (Nat.xor_comm a.val b.val)
  add_assoc a b c := Nimber.ext (Nat.xor_assoc a.val b.val c.val)
  mul_assoc a b c := Nimber.ext (nimMul_assoc a.val b.val c.val)
  mul_one a := Nimber.ext (nimMul_one a.val)
  one_mul a := Nimber.ext (one_nimMul a.val)
  left_distrib a b c := Nimber.ext (nimMul_xor a.val b.val c.val)
  right_distrib a b c := Nimber.ext (xor_nimMul a.val b.val c.val)
  zero_mul a := Nimber.ext (zero_nimMul a.val)
  mul_zero a := Nimber.ext (nimMul_zero a.val)
  mul_comm a b := Nimber.ext (nimMul_comm a.val b.val)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := Nimber.ext (mod_two_succ n)
  neg_add_cancel a := Nimber.ext (Nat.xor_self a.val)
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    apply Nimber.ext
    show ((-i) % 2).toNat ⊗ a.val = (i % 2).toNat ⊗ a.val
    rw [show (-i) % 2 = i % 2 by omega]
  zsmul_natCast_eq_nsmul n a := by
    apply Nimber.ext
    show (((n : Int) % 2).toNat) ⊗ a.val = n % 2 ⊗ a.val
    rw [show ((n : Int) % 2).toNat = n % 2 by omega]
  intCast_ofNat n := by
    apply Nimber.ext
    show (((n : Int) % 2).toNat) = n % 2
    omega
  intCast_neg i := by
    apply Nimber.ext
    show ((-i) % 2).toNat = (i % 2).toNat
    omega

instance : Lean.Grind.IsCharP Nimber 2 where
  ofNat_ext_iff {x y} := by
    constructor
    · intro h; have h1 := congrArg Nimber.val h; exact h1
    · intro h; exact Nimber.ext h

end Nimber

/-- Turn a ring identity of nimbers into an identity of natural numbers. -/
theorem ofNimber {a b : Nat} (h : Nimber.mk a = Nimber.mk b) : a = b := congrArg Nimber.val h

theorem mk_xor (a b : Nat) : Nimber.mk (a ^^^ b) = Nimber.mk a + Nimber.mk b := rfl
theorem mk_nimMul (a b : Nat) : Nimber.mk (a ⊗ b) = Nimber.mk a * Nimber.mk b := rfl
theorem mk_one : Nimber.mk 1 = 1 := rfl
theorem mk_zero : Nimber.mk 0 = 0 := rfl

/-- Proves an identity between XOR sums of nim products with the ring solver. -/
macro "nim_ring" : tactic => `(tactic|
  (apply ofNimber; simp only [mk_xor, mk_nimMul, mk_one, mk_zero] at *; grind))

/-- Squaring is additive. -/
theorem nimSq_xor (a b : Nat) : (a ^^^ b) ⊗ (a ^^^ b) = a ⊗ a ^^^ b ⊗ b := by nim_ring

theorem nimSq_inj {a b : Nat} (h : a ⊗ a = b ⊗ b) : a = b := by
  have h1 : (a ^^^ b) ⊗ (a ^^^ b) = 0 := by rw [nimSq_xor, h, Nat.xor_self]
  rcases nimMul_eq_zero_iff.mp h1 with h2 | h2 <;> exact nimAdd_eq_zero_iff.mp h2

/-! ## Blocks of size a power of two -/

theorem xor_eq_add {n x y : Nat} (hy : y < 2 ^ n) : x * 2 ^ n ^^^ y = x * 2 ^ n + y := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have h1 : (x * 2 ^ n ^^^ y) / 2 ^ n = x := by
    rw [Nat.xor_div_two_pow, Nat.mul_div_cancel _ hp, Nat.div_eq_of_lt hy, Nat.xor_zero]
  have h2 : (x * 2 ^ n ^^^ y) % 2 ^ n = y := by
    rw [Nat.xor_mod_two_pow, Nat.mul_mod_left, Nat.zero_xor, Nat.mod_eq_of_lt hy]
  have h3 := Nat.div_add_mod (x * 2 ^ n ^^^ y) (2 ^ n)
  rw [h1, h2, Nat.mul_comm] at h3; exact h3.symm

theorem mul_two_pow_xor (n x y : Nat) : x * 2 ^ n ^^^ y * 2 ^ n = (x ^^^ y) * 2 ^ n := by
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_xor_distrib]

theorem split_two_pow (n a : Nat) : a = a / 2 ^ n * 2 ^ n ^^^ a % 2 ^ n := by
  rw [xor_eq_add (Nat.mod_lt _ (Nat.two_pow_pos n)), Nat.mul_comm]
  exact (Nat.div_add_mod a _).symm

/-- An injective map of an initial block into itself is onto. -/
theorem block_surjective {n : Nat} {f : Nat → Nat} (hf : ∀ x, x < n → f x < n)
    (hinj : ∀ x, x < n → ∀ y, y < n → f x = f y → x = y) {t : Nat} (ht : t < n) :
    ∃ x, x < n ∧ f x = t := by
  refine Classical.byContradiction fun hno => ?_
  have hnd : (t :: (List.range n).map f).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, hx, he⟩ := List.mem_map.mp h
      exact hno ⟨x, List.mem_range.mp hx, he⟩
    · refine List.pairwise_map.mpr ?_
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := n))
      intro a b ha hb hab he
      exact hab (hinj a (List.mem_range.mp ha) b (List.mem_range.mp hb) he)
  have hsub : (t :: (List.range n).map f) ⊆ List.range n := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_range.mpr ht
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact List.mem_range.mpr (hf x (List.mem_range.mp hx))
  have := List.Nodup.length_le_of_subset hnd hsub
  simp at this
  omega

/-- The Fermat 2-power `2 ^ 2 ^ k`: 2, 4, 16, 256, 65536 and so on. -/
def fermat (k : Nat) : Nat := 2 ^ 2 ^ k

theorem fermat_succ (k : Nat) : fermat (k + 1) = fermat k * fermat k := by
  rw [fermat, fermat, ← Nat.pow_add, Nat.pow_succ, Nat.mul_two]

theorem fermat_pos (k : Nat) : 0 < fermat k := Nat.two_pow_pos _

theorem fermat_eq_two_mul (k : Nat) : fermat k = 2 * 2 ^ (2 ^ k - 1) := by
  have : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [fermat, ← Nat.pow_succ']; congr 1; omega

theorem fermat_half (k : Nat) : fermat k / 2 = 2 ^ (2 ^ k - 1) := by
  rw [fermat_eq_two_mul]; omega

theorem fermat_half_lt (k : Nat) : fermat k / 2 < fermat k :=
  Nat.div_lt_self (fermat_pos k) (by omega)

theorem one_lt_fermat (k : Nat) : 1 < fermat k := by
  have h := fermat_eq_two_mul k
  have : 0 < 2 ^ (2 ^ k - 1) := Nat.two_pow_pos _
  omega

theorem fermat_strictMono {i j : Nat} (h : i < j) : fermat i < fermat j :=
  Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) h)

theorem fermat_mono {i j : Nat} (h : i ≤ j) : fermat i ≤ fermat j :=
  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) h)

theorem lt_fermat_self (n : Nat) : n < fermat n :=
  Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self

theorem xor_lt_fermat {k a b : Nat} (ha : a < fermat k) (hb : b < fermat k) :
    a ^^^ b < fermat k := Nat.xor_lt_two_pow ha hb

/-- What the induction over Fermat blocks carries: closure under the product, and the exact
image of `x ↦ x ⊗ x ^^^ x`, which is the lower half of the block. -/
structure BlockData (k : Nat) : Prop where
  closed : ∀ a, a < fermat k → ∀ b, b < fermat k → a ⊗ b < fermat k
  image_lt : ∀ x, x < fermat k → x ⊗ x ^^^ x < fermat k / 2
  image_onto : ∀ t, t < fermat k / 2 → ∃ x, x < fermat k ∧ x ⊗ x ^^^ x = t

namespace BlockData

theorem div_exists {k : Nat} (B : BlockData k) {a t : Nat} (ha : a < fermat k) (h0 : a ≠ 0)
    (ht : t < fermat k) : ∃ x, x < fermat k ∧ a ⊗ x = t :=
  block_surjective (fun x hx => B.closed a ha x hx)
    (fun _ _ _ _ he => nimMul_left_cancel h0 he) ht

theorem sqrt_exists {k : Nat} (B : BlockData k) {t : Nat} (ht : t < fermat k) :
    ∃ x, x < fermat k ∧ x ⊗ x = t :=
  block_surjective (fun x hx => B.closed x hx x hx) (fun _ _ _ _ he => nimSq_inj he) ht

/-- Below a Fermat 2-power, the nim product with it is the ordinary product. -/
theorem mul_fermat {k : Nat} (B : BlockData k) (x : Nat) (hx : x < fermat k) :
    x ⊗ fermat k = x * fermat k := by
  have hF := fermat_pos k
  refine nimMul_eq_iff.mpr ⟨fun u hu f hf he => ?_, fun t ht => ?_⟩
  · have huF : u < fermat k := by omega
    have e : u ⊗ fermat k ^^^ x ⊗ f ^^^ u ⊗ f = u * fermat k ^^^ (x ^^^ u) ⊗ f := by
      rw [mul_fermat B u huF, xor_nimMul, Nat.xor_assoc]
    have hlt : (x ^^^ u) ⊗ f < fermat k := B.closed _ (xor_lt_fermat hx huF) _ hf
    rw [e, fermat, xor_eq_add hlt, ← fermat] at he
    have h1 : (u + 1) * fermat k ≤ x * fermat k := Nat.mul_le_mul_right _ hu
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · have hu : t / fermat k < x := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have huF : t / fermat k < fermat k := by omega
    obtain ⟨f, hf, he⟩ := B.div_exists (a := x ^^^ t / fermat k) (t := t % fermat k)
      (xor_lt_fermat hx huF) (fun h => by have := nimAdd_eq_zero_iff.mp h; omega)
      (Nat.mod_lt _ hF)
    refine ⟨t / fermat k, hu, f, hf, ?_⟩
    rw [mul_fermat B _ huF, Nat.xor_assoc, ← xor_nimMul, he]
    exact (split_two_pow (2 ^ k) t).symm
termination_by x

/-- The square of a Fermat 2-power is three halves of it. -/
theorem fermat_sq {k : Nat} (B : BlockData k) :
    fermat k ⊗ fermat k = fermat k ^^^ fermat k / 2 := by
  have hF := one_lt_fermat k
  have hH := fermat_half_lt k
  have hadd : ∀ x y, y < fermat k → x * fermat k ^^^ y = x * fermat k + y :=
    fun x y hy => xor_eq_add hy
  have opt : ∀ u, u < fermat k → ∀ v, v < fermat k →
      u ⊗ fermat k ^^^ fermat k ⊗ v ^^^ u ⊗ v = (u ^^^ v) * fermat k + u ⊗ v := by
    intro u hu v hv
    rw [nimMul_comm (fermat k) v, B.mul_fermat u hu, B.mul_fermat v hv,
      ← hadd _ _ (B.closed u hu v hv)]
    congr 1
    exact mul_two_pow_xor _ _ _
  have hone : fermat k ^^^ fermat k / 2 = fermat k + fermat k / 2 := by
    have := hadd 1 _ hH; rwa [Nat.one_mul] at this
  rw [hone]
  refine nimMul_eq_iff.mpr ⟨fun u hu v hv he => ?_, fun t ht => ?_⟩
  · rw [opt u hu v hv] at he
    have h1 := B.closed u hu v hv
    have h2 : u ^^^ v = 1 := by
      have h3 := congrArg (· / fermat k) he
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1,
        Nat.add_div_left _ (by omega), Nat.div_eq_of_lt hH] at h3
      omega
    have h4 : v = u ^^^ 1 := by rw [← h2, nimAdd_cancel_left]
    have h5 := B.image_lt u hu
    rw [h2, Nat.one_mul] at he
    have h6 : u ⊗ v = u ⊗ u ^^^ u := by rw [h4, nimMul_xor, nimMul_one]
    omega
  · rcases Nat.lt_or_ge t (fermat k) with h | h
    · obtain ⟨x, hx, he⟩ := B.sqrt_exists h
      exact ⟨x, hx, x, hx, by rw [opt x hx x hx, Nat.xor_self, he, Nat.zero_mul, Nat.zero_add]⟩
    · obtain ⟨x, hx, he⟩ := B.image_onto (t - fermat k) (by omega)
      have hx1 : x ^^^ 1 < fermat k := xor_lt_fermat hx hF
      refine ⟨x, hx, x ^^^ 1, hx1, ?_⟩
      rw [opt x hx _ hx1, nimAdd_cancel_left, nimMul_xor, nimMul_one, he]
      omega

/-- The product of two numbers split at a Fermat 2-power. -/
theorem split_mul {k : Nat} (B : BlockData k) (a b c d : Nat) :
    (a ⊗ fermat k ^^^ b) ⊗ (c ⊗ fermat k ^^^ d) =
      (a ⊗ c ^^^ a ⊗ d ^^^ b ⊗ c) ⊗ fermat k ^^^ (b ⊗ d ^^^ (a ⊗ c) ⊗ (fermat k / 2)) := by
  have h := congrArg Nimber.mk B.fermat_sq
  generalize fermat k / 2 = e at *
  generalize fermat k = f at *
  nim_ring

theorem pack {k : Nat} (B : BlockData k) (a : Nat) (ha : a < fermat (k + 1)) :
    a / fermat k < fermat k ∧ a % fermat k < fermat k ∧
      a = (a / fermat k) ⊗ fermat k ^^^ a % fermat k := by
  rw [fermat_succ] at ha
  have h1 : a / fermat k < fermat k := Nat.div_lt_of_lt_mul ha
  exact ⟨h1, Nat.mod_lt _ (fermat_pos k), by
    rw [B.mul_fermat _ h1]; exact split_two_pow (2 ^ k) a⟩

theorem unpack {k : Nat} (B : BlockData k) {u v : Nat} (hu : u < fermat k) (hv : v < fermat k) :
    u ⊗ fermat k ^^^ v = u * fermat k + v := by
  rw [B.mul_fermat u hu]; exact xor_eq_add hv

theorem unpack_lt {k : Nat} (B : BlockData k) {u v m : Nat} (hu : u < m) (hm : m ≤ fermat k)
    (hv : v < fermat k) : u ⊗ fermat k ^^^ v < m * fermat k := by
  rw [B.unpack (by omega) hv]
  have h1 : (u + 1) * fermat k ≤ m * fermat k := Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem fermat_succ_half (k : Nat) : fermat (k + 1) / 2 = fermat k / 2 * fermat k := by
  have h := fermat_eq_two_mul k
  rw [fermat_succ, fermat_half]
  generalize 2 ^ (2 ^ k - 1) = m at *
  rw [show fermat k * fermat k = 2 * (m * fermat k) by
    rw [← Nat.mul_assoc, ← h]]
  omega

theorem zero : BlockData 0 := by
  have h11 : 1 ⊗ 1 = 1 := nimMul_one 1
  have h2 : fermat 0 = 2 := rfl
  refine ⟨fun a ha b hb => ?_, fun x hx => ?_, fun t ht => ⟨0, by rw [h2]; omega, ?_⟩⟩
  · rw [h2] at *
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [zero_nimMul]; omega
    · rw [one_nimMul]; exact hb
  · rw [h2] at *
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · rw [zero_nimMul]; decide
    · rw [h11]; decide
  · rw [h2] at ht
    rw [zero_nimMul, Nat.xor_self]; omega

theorem succ {k : Nat} (B : BlockData k) : BlockData (k + 1) := by
  have hH := fermat_half_lt k
  have hF := one_lt_fermat k
  refine ⟨fun a ha b hb => ?_, fun x hx => ?_, fun t ht => ?_⟩
  · obtain ⟨a1, a0, ea⟩ := B.pack a ha
    obtain ⟨b1, b0, eb⟩ := B.pack b hb
    rw [ea, eb, B.split_mul, fermat_succ]
    have c := B.closed
    exact B.unpack_lt
      (xor_lt_fermat (xor_lt_fermat (c _ a1 _ b1) (c _ a1 _ b0)) (c _ a0 _ b1)) (Nat.le_refl _)
      (xor_lt_fermat (c _ a0 _ b0) (c _ (c _ a1 _ b1) _ hH))
  · obtain ⟨h1, h0, e⟩ := B.pack x hx
    generalize x / fermat k = x1 at *
    generalize x % fermat k = x0 at *
    have e2 : x ⊗ x ^^^ x =
        (x1 ⊗ x1 ^^^ x1) ⊗ fermat k ^^^ (x0 ⊗ x0 ^^^ x0 ^^^ (x1 ⊗ x1) ⊗ (fermat k / 2)) := by
      rw [e, B.split_mul]
      generalize fermat k / 2 = g at *
      generalize fermat k = f at *
      clear e hx
      nim_ring
    rw [e2, fermat_succ_half]
    have c := B.closed
    exact B.unpack_lt (B.image_lt x1 h1) (by omega)
      (xor_lt_fermat (Nat.lt_trans (B.image_lt x0 h0) hH) (c _ (c _ h1 _ h1) _ hH))
  · rw [fermat_succ_half] at ht
    have hu : t / fermat k < fermat k / 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hv : t % fermat k < fermat k := Nat.mod_lt _ (fermat_pos k)
    have et : t = (t / fermat k) ⊗ fermat k ^^^ t % fermat k := by
      rw [B.mul_fermat _ (by omega)]; exact split_two_pow (2 ^ k) t
    generalize t / fermat k = u at *
    generalize t % fermat k = v at *
    -- it is enough to choose the upper half so that the remaining target is small
    have key : ∀ y, y < fermat k → y ⊗ y ^^^ y = u →
        v ^^^ (y ⊗ y) ⊗ (fermat k / 2) < fermat k / 2 →
        ∃ x, x < fermat (k + 1) ∧ x ⊗ x ^^^ x = t := by
      intro y hy hyu hsmall
      obtain ⟨z, hz, hzu⟩ := B.image_onto _ hsmall
      refine ⟨y ⊗ fermat k ^^^ z, ?_, ?_⟩
      · rw [fermat_succ]; exact B.unpack_lt hy (Nat.le_refl _) hz
      · rw [B.split_mul, et, ← hyu]
        have hzu' : v = z ⊗ z ^^^ z ^^^ (y ⊗ y) ⊗ (fermat k / 2) := by
          rw [hzu, nimAdd_cancel_right]
        rw [hzu']
        generalize fermat k / 2 = g at *
        generalize fermat k = f at *
        clear hzu' hzu hsmall hyu et ht hz hy hv hu B
        nim_ring
    obtain ⟨y, hy, hyu⟩ := B.image_onto u hu
    have c := B.closed
    have hw : v ^^^ (y ⊗ y) ⊗ (fermat k / 2) < fermat k :=
      xor_lt_fermat hv (c _ (c _ hy _ hy) _ hH)
    rcases Nat.lt_or_ge (v ^^^ (y ⊗ y) ⊗ (fermat k / 2)) (fermat k / 2) with h | h
    · exact key y hy hyu h
    · refine key (y ^^^ 1) (xor_lt_fermat hy hF) ?_ ?_
      · rw [← hyu]
        rw [nimSq_xor, nimMul_one]; xor_ac
      · have e : v ^^^ ((y ^^^ 1) ⊗ (y ^^^ 1)) ⊗ (fermat k / 2) =
            (v ^^^ (y ⊗ y) ⊗ (fermat k / 2)) ^^^ fermat k / 2 := by
          rw [nimSq_xor, nimMul_one, xor_nimMul, one_nimMul, Nat.xor_assoc]
        rw [e]
        have h2 := fermat_eq_two_mul k
        rw [fermat_half] at *
        refine xor_lt_of_top_bit h (by omega)
where
  xor_lt_of_top_bit {n w : Nat} (h1 : 2 ^ n ≤ w) (h2 : w < 2 * 2 ^ n) :
      w ^^^ 2 ^ n < 2 ^ n := by
    have h3 : w = 1 * 2 ^ n ^^^ (w - 2 ^ n) := by rw [xor_eq_add (by omega)]; omega
    rw [h3, Nat.one_mul, Nat.xor_comm (2 ^ n), nimAdd_cancel_right]; omega

end BlockData

theorem blockData (k : Nat) : BlockData k := by
  induction k with
  | zero => exact BlockData.zero
  | succ k ih => exact ih.succ

/-! ## Closed statements for every Fermat block -/

/-- **Closure.** Each block `{0, ..., 2 ^ 2 ^ k - 1}` is closed under the nim product. -/
theorem nimMul_lt_fermat {k a b : Nat} (ha : a < fermat k) (hb : b < fermat k) :
    a ⊗ b < fermat k := (blockData k).closed a ha b hb

/-- For `x < 2 ^ 2 ^ k` the nim product with `2 ^ 2 ^ k` is the ordinary product. -/
theorem nimMul_fermat {k x : Nat} (hx : x < fermat k) : x ⊗ fermat k = x * fermat k :=
  (blockData k).mul_fermat x hx

/-- **The square of a Fermat 2-power**: `F ⊗ F = F ⊕ F / 2`. -/
theorem fermat_nimMul_self (k : Nat) : fermat k ⊗ fermat k = fermat k ^^^ fermat k / 2 :=
  (blockData k).fermat_sq

theorem two_pow_two_pow_nimMul_self (k : Nat) :
    2 ^ 2 ^ k ⊗ 2 ^ 2 ^ k = 2 ^ 2 ^ k ^^^ 2 ^ (2 ^ k - 1) := by
  rw [← fermat_half]; exact fermat_nimMul_self k

/-- The same square in ordinary arithmetic: twice it is three times `F`. -/
theorem two_mul_fermat_nimMul_self (k : Nat) :
    2 * (fermat k ⊗ fermat k) = 3 * fermat k := by
  have h := xor_eq_add (n := 2 ^ k) (x := 1) (fermat_half_lt k)
  have h2 := fermat_eq_two_mul k
  have h3 := fermat_half k
  rw [Nat.one_mul, ← fermat] at h
  rw [fermat_nimMul_self, h]; omega

theorem two_nimMul_two : 2 ⊗ 2 = 3 := fermat_nimMul_self 0
theorem four_nimMul_four : 4 ⊗ 4 = 6 := fermat_nimMul_self 1
theorem sixteen_nimMul_sixteen : 16 ⊗ 16 = 24 := fermat_nimMul_self 2

/-- In the block of level `k`, `x ⊗ x ⊕ x = t` is solvable exactly for the lower half. -/
theorem artinSchreier_solvable_iff {k t : Nat} :
    (∃ x, x < fermat k ∧ x ⊗ x ^^^ x = t) ↔ t < fermat k / 2 :=
  ⟨fun ⟨x, hx, he⟩ => he ▸ (blockData k).image_lt x hx, (blockData k).image_onto t⟩

/-- Every nimber has exactly one square root. -/
theorem nimSqrt_exists_unique (t : Nat) : ∃ x, x ⊗ x = t ∧ ∀ y, y ⊗ y = t → y = x := by
  obtain ⟨x, _, he⟩ := (blockData t).sqrt_exists (lt_fermat_self t)
  exact ⟨x, he, fun y hy => nimSq_inj (hy.trans he.symm)⟩

/-- **Inverses inside a block.** -/
theorem exists_nimInv_lt {k a : Nat} (ha : a < fermat k) (h0 : a ≠ 0) :
    ∃ b, b < fermat k ∧ a ⊗ b = 1 := (blockData k).div_exists ha h0 (one_lt_fermat k)

/-- **Every nonzero natural number has exactly one nim inverse.** -/
theorem nimInv_exists_unique {a : Nat} (h0 : a ≠ 0) : ∃ b, a ⊗ b = 1 ∧ ∀ c, a ⊗ c = 1 → c = b := by
  obtain ⟨b, _, hb⟩ := exists_nimInv_lt (lt_fermat_self a) h0
  exact ⟨b, hb, fun c hc => nimMul_left_cancel h0 (hc.trans hb.symm)⟩

/-! ## A fast algorithm that agrees with the mex definition -/

/-- Nim product by splitting at Fermat 2-powers, correct below `2 ^ 2 ^ k`. -/
def mulF : Nat → Nat → Nat → Nat
  | 0, a, b => a * b
  | k + 1, a, b =>
    if a = 0 then 0 else if b = 0 then 0 else
      let f := 2 ^ 2 ^ k
      let l := mulF k (a % f) (b % f)
      (mulF k (a / f ^^^ a % f) (b / f ^^^ b % f) ^^^ l) * f +
        (l ^^^ mulF k (mulF k (a / f) (b / f)) (f / 2))

/-- **The splitting algorithm computes the mex product.** -/
theorem mulF_eq {k a b : Nat} (ha : a < fermat k) (hb : b < fermat k) : mulF k a b = a ⊗ b := by
  induction k generalizing a b with
  | zero =>
    have h2 : fermat 0 = 2 := rfl
    rw [h2] at ha hb
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [zero_nimMul, mulF, Nat.zero_mul]
    · rw [one_nimMul, mulF, Nat.one_mul]
  | succ k ih =>
    rw [mulF]
    split
    · rename_i h; rw [h, zero_nimMul]
    split
    · rename_i h; rw [h, nimMul_zero]
    have B := blockData k
    obtain ⟨a1, a0, ea⟩ := B.pack a ha
    obtain ⟨b1, b0, eb⟩ := B.pack b hb
    have hH := fermat_half_lt k
    have c := B.closed
    simp only [show (2 : Nat) ^ 2 ^ k = fermat k from rfl]
    rw [ih a0 b0, ih (xor_lt_fermat a1 a0) (xor_lt_fermat b1 b0), ih a1 b1,
      ih (c _ a1 _ b1) hH]
    rw [← B.unpack (xor_lt_fermat (c _ (xor_lt_fermat a1 a0) _ (xor_lt_fermat b1 b0))
      (c _ a0 _ b0)) (xor_lt_fermat (c _ a0 _ b0) (c _ (c _ a1 _ b1) _ hH))]
    conv => rhs; rw [ea, eb]
    rw [B.split_mul]
    congr 2
    clear ea eb
    generalize a / fermat k = p at *
    generalize a % fermat k = q at *
    generalize b / fermat k = r at *
    generalize b % fermat k = s at *
    clear ih c hH B a1 a0 b1 b0
    nim_ring

theorem nimMul_eq_mulF (a b : Nat) : a ⊗ b = mulF (max a b) a b :=
  (mulF_eq
    (Nat.lt_of_lt_of_le (lt_fermat_self a) (fermat_mono (Nat.le_max_left a b)))
    (Nat.lt_of_lt_of_le (lt_fermat_self b) (fermat_mono (Nat.le_max_right a b)))).symm

/-- The inverse inside the block of level `k`, from the norm to the block below. -/
def invF : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a =>
    let f := 2 ^ 2 ^ k
    let p := a / f
    let q := a % f
    let i := invF k (mulF k q (q ^^^ p) ^^^ mulF k (mulF k p p) (f / 2))
    mulF k p i * f + mulF k (q ^^^ p) i

/-- **Explicit inverse** for every nonzero element of every Fermat block. -/
theorem invF_spec {k a : Nat} (ha : a < fermat k) (h0 : a ≠ 0) :
    invF k a < fermat k ∧ a ⊗ invF k a = 1 := by
  induction k generalizing a with
  | zero =>
    have h2 : fermat 0 = 2 := rfl
    rw [h2] at ha
    obtain rfl : a = 1 := by omega
    exact ⟨by rw [invF, h2]; omega, nimMul_one 1⟩
  | succ k ih =>
    have B := blockData k
    obtain ⟨h1, h2, e⟩ := B.pack a ha
    have hH := fermat_half_lt k
    have c := B.closed
    rw [invF]
    simp only [show (2 : Nat) ^ 2 ^ k = fermat k from rfl]
    generalize a / fermat k = p at *
    generalize a % fermat k = q at *
    have hqp := xor_lt_fermat h2 h1
    rw [mulF_eq h2 hqp, mulF_eq h1 h1, mulF_eq (c _ h1 _ h1) hH]
    have hN : q ⊗ (q ^^^ p) ^^^ (p ⊗ p) ⊗ (fermat k / 2) < fermat k :=
      xor_lt_fermat (c _ h2 _ hqp) (c _ (c _ h1 _ h1) _ hH)
    have hconj : a ⊗ (p ⊗ fermat k ^^^ (q ^^^ p)) =
        q ⊗ (q ^^^ p) ^^^ (p ⊗ p) ⊗ (fermat k / 2) := by
      rw [e, B.split_mul]
      generalize fermat k / 2 = g at *
      generalize fermat k = f at *
      clear e ih h1 h2 c hqp hN hH B
      nim_ring
    have hN0 : q ⊗ (q ^^^ p) ^^^ (p ⊗ p) ⊗ (fermat k / 2) ≠ 0 := by
      rw [← hconj]
      refine nimMul_ne_zero h0 fun h => ?_
      rw [B.unpack h1 hqp] at h
      have h3 : p * fermat k = 0 := by omega
      have h4 : p = 0 := by
        rcases Nat.mul_eq_zero.mp h3 with h | h
        · exact h
        · have := fermat_pos k; omega
      have h5 : q = 0 := by rw [h4, Nat.xor_zero] at h; omega
      apply h0
      rw [e, h4, h5, zero_nimMul, Nat.xor_self]
    obtain ⟨i1, i2⟩ := ih hN hN0
    generalize invF k (q ⊗ (q ^^^ p) ^^^ (p ⊗ p) ⊗ (fermat k / 2)) = i at *
    rw [mulF_eq h1 i1, mulF_eq hqp i1, ← B.unpack (c _ h1 _ i1) (c _ hqp _ i1)]
    refine ⟨?_, ?_⟩
    · rw [fermat_succ]; exact B.unpack_lt (c _ h1 _ i1) (Nat.le_refl _) (c _ hqp _ i1)
    · have e3 : (p ⊗ i) ⊗ fermat k ^^^ (q ^^^ p) ⊗ i = (p ⊗ fermat k ^^^ (q ^^^ p)) ⊗ i := by
        generalize fermat k = f
        nim_ring
      rw [e3, ← nimMul_assoc, hconj, i2]

/-! ## The finite fields with 2, 4, 16 and 256 elements -/

/-- The first `n` numbers form a field under XOR and the nim product. -/
structure IsFieldBlock (n : Nat) : Prop where
  one_lt : 1 < n
  add_closed : ∀ a, a < n → ∀ b, b < n → a ^^^ b < n
  mul_closed : ∀ a, a < n → ∀ b, b < n → a ⊗ b < n
  no_zero_div : ∀ a, a < n → ∀ b, b < n → a ≠ 0 → b ≠ 0 → a ⊗ b ≠ 0
  inverse : ∀ a, a < n → a ≠ 0 → ∃ b, b < n ∧ a ⊗ b = 1

/-- **Every Fermat block is a field with `2 ^ 2 ^ k` elements.** -/
theorem isFieldBlock_fermat (k : Nat) : IsFieldBlock (fermat k) where
  one_lt := one_lt_fermat k
  add_closed _ ha _ hb := xor_lt_fermat ha hb
  mul_closed _ ha _ hb := nimMul_lt_fermat ha hb
  no_zero_div _ _ _ _ := nimMul_ne_zero
  inverse _ ha h0 := exists_nimInv_lt ha h0

theorem field_2 : IsFieldBlock 2 := isFieldBlock_fermat 0
theorem field_4 : IsFieldBlock 4 := isFieldBlock_fermat 1
theorem field_16 : IsFieldBlock 16 := isFieldBlock_fermat 2
theorem field_256 : IsFieldBlock 256 := isFieldBlock_fermat 3

/-- Inverses in the field with 256 elements. Entry `0` is a placeholder. The first 2, 4 and 16
entries are the inverses in the three smaller fields. -/
def invTable : List Nat := [
  0, 1, 3, 2, 15, 12, 9, 11, 10, 6, 8, 7, 5, 14, 13, 4,
  170, 160, 109, 107, 131, 139, 116, 115, 228, 234, 92, 89, 73, 77, 220, 209,
  85, 214, 80, 219, 199, 179, 203, 184, 66, 226, 70, 236, 156, 247, 149, 248,
  255, 182, 189, 240, 120, 164, 174, 127, 142, 100, 98, 134, 193, 152, 145, 205,
  119, 207, 40, 227, 112, 195, 42, 237, 76, 28, 186, 97, 72, 29, 177, 103,
  34, 218, 104, 253, 215, 32, 242, 110, 93, 27, 151, 123, 26, 88, 124, 158,
  187, 75, 58, 135, 57, 143, 176, 79, 82, 252, 108, 19, 106, 18, 87, 243,
  68, 194, 117, 23, 22, 114, 206, 64, 52, 165, 150, 91, 94, 159, 175, 55,
  238, 146, 138, 20, 196, 222, 59, 99, 224, 155, 130, 21, 200, 211, 56, 101,
  204, 62, 129, 239, 249, 46, 122, 90, 61, 192, 225, 137, 44, 246, 95, 125,
  17, 171, 181, 212, 53, 121, 244, 232, 190, 217, 16, 161, 251, 230, 54, 126,
  102, 78, 198, 37, 213, 162, 49, 254, 39, 202, 74, 96, 241, 50, 168, 216,
  153, 60, 113, 69, 132, 223, 178, 36, 140, 210, 185, 38, 144, 63, 118, 65,
  221, 31, 201, 141, 163, 180, 33, 84, 191, 169, 81, 35, 30, 208, 133, 197,
  136, 154, 41, 67, 24, 235, 173, 250, 167, 245, 25, 229, 43, 71, 128, 147,
  51, 188, 86, 111, 166, 233, 157, 45, 47, 148, 231, 172, 105, 83, 183, 48]

/-- **The inverse table is right.** One table serves all four fields. -/
theorem invTable_spec : ∀ k, k < 4 → ∀ a, a < fermat k → a ≠ 0 →
    invTable.getD a 0 < fermat k ∧ a ⊗ invTable.getD a 0 = 1 := by
  have h : ∀ k, k < 4 → ∀ a, a < fermat k → invTable.getD a 0 = invF k a := by decide +kernel
  intro k hk a ha h0
  rw [h k hk a ha]
  exact invF_spec ha h0

/-! ## Which blocks are closed -/

/-- The product that leaves a block whose exponent is not a power of two. -/
theorem nimMul_escape {k r : Nat} (hr : r < 2 ^ k) : 2 ^ r ⊗ 2 ^ 2 ^ k = 2 ^ (2 ^ k + r) := by
  have h : 2 ^ r < fermat k := Nat.pow_lt_pow_right (by omega) hr
  have h2 := nimMul_fermat h
  rw [fermat] at h2
  rw [h2, Nat.pow_add, Nat.mul_comm]

/-- **Non-Fermat obstruction.** If `2 ^ k < m < 2 ^ (k + 1)` then the block below `2 ^ m` is not
closed: `2 ^ (m - 2 ^ k)` and `2 ^ 2 ^ k` lie in it, their product is exactly `2 ^ m`. -/
theorem block_not_closed {k m : Nat} (h1 : 2 ^ k < m) (h2 : m < 2 ^ (k + 1)) :
    2 ^ (m - 2 ^ k) < 2 ^ m ∧ 2 ^ 2 ^ k < 2 ^ m ∧ 2 ^ (m - 2 ^ k) ⊗ 2 ^ 2 ^ k = 2 ^ m := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.pow_succ] at h2
  refine ⟨Nat.pow_lt_pow_right (by omega) (by omega), Nat.pow_lt_pow_right (by omega) h1, ?_⟩
  rw [nimMul_escape (by omega)]; congr 1; omega

theorem exists_two_pow_bracket {m : Nat} (h : m ≠ 0) : ∃ k, 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) :=
  ⟨m.log2, Nat.log2_self_le h, Nat.lt_log2_self⟩

/-- **Exact classification of closed 2-power blocks.** -/
theorem two_pow_block_closed_iff (m : Nat) :
    (∀ a, a < 2 ^ m → ∀ b, b < 2 ^ m → a ⊗ b < 2 ^ m) ↔ m = 0 ∨ ∃ k, m = 2 ^ k := by
  constructor
  · intro h
    by_cases h0 : m = 0
    · exact .inl h0
    obtain ⟨k, h1, h2⟩ := exists_two_pow_bracket h0
    rcases Nat.eq_or_lt_of_le h1 with he | hlt
    · exact .inr ⟨k, he.symm⟩
    · obtain ⟨ha, hb, hab⟩ := block_not_closed hlt h2
      have := h _ ha _ hb
      omega
  · rintro (rfl | ⟨k, rfl⟩)
    · intro a ha b _
      obtain rfl : a = 0 := by simpa using ha
      rw [zero_nimMul]; exact Nat.two_pow_pos 0
    · exact (blockData k).closed

/-- Every odd exponent above one gives a block that is not closed. -/
theorem odd_block_not_closed {m : Nat} (hodd : m % 2 = 1) (hm : 1 < m) :
    ∃ a, a < 2 ^ m ∧ ∃ b, b < 2 ^ m ∧ a ⊗ b = 2 ^ m := by
  obtain ⟨k, h1, h2⟩ := exists_two_pow_bracket (m := m) (by omega)
  have hne : 2 ^ k ≠ m := by
    intro he
    cases k with
    | zero => rw [Nat.pow_zero] at he; omega
    | succ k => rw [Nat.pow_succ] at he; omega
  obtain ⟨ha, hb, hab⟩ := block_not_closed (Nat.lt_of_le_of_ne h1 hne) h2
  exact ⟨_, ha, _, hb, hab⟩

theorem two_nimMul_four : 2 ⊗ 4 = 8 := nimMul_fermat (k := 1) (x := 2) (by decide)
theorem two_nimMul_sixteen : 2 ⊗ 16 = 32 := nimMul_fermat (k := 2) (x := 2) (by decide)
theorem four_nimMul_sixteen : 4 ⊗ 16 = 64 := nimMul_fermat (k := 2) (x := 4) (by decide)
theorem eight_nimMul_sixteen : 8 ⊗ 16 = 128 := nimMul_fermat (k := 2) (x := 8) (by decide)

/-- An initial block closed under XOR has size zero or a power of two. -/
theorem xor_closed_size {n : Nat} (h : ∀ a, a < n → ∀ b, b < n → a ^^^ b < n) :
    n = 0 ∨ ∃ m, n = 2 ^ m := by
  by_cases h0 : n = 0
  · exact .inl h0
  right
  obtain ⟨j, h1, h2⟩ := exists_two_pow_bracket h0
  refine ⟨j, Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) h1⟩
  have h3 : n - 2 ^ j < 2 ^ j := by rw [Nat.pow_succ] at h2; omega
  have h4 := h (2 ^ j) hlt (n - 2 ^ j) (by omega)
  have h5 := xor_eq_add (x := 1) h3
  rw [Nat.one_mul] at h5
  omega

/-- **Initial subfields.** The first `n` numbers form a field exactly for `n = 2 ^ 2 ^ k`. -/
theorem isFieldBlock_iff (n : Nat) : IsFieldBlock n ↔ ∃ k, n = fermat k := by
  constructor
  · intro h
    have h1 := h.one_lt
    rcases xor_closed_size h.add_closed with h0 | ⟨m, rfl⟩
    · omega
    · rcases (two_pow_block_closed_iff m).mp h.mul_closed with rfl | ⟨k, rfl⟩
      · exact absurd h1 (by decide)
      · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact isFieldBlock_fermat k

end CombinatorialGames
