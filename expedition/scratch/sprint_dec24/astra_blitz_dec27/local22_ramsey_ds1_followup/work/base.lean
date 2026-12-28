import Init

namespace SquareClique

inductive Colour where
  | red | green | blue | black
  deriving DecidableEq

abbrev Paint (n : Nat) := Fin n → Fin n → Colour

def Symmetric {n : Nat} (f : Paint n) := ∀ x y, f x y = f y x

def Distinct {n : Nat} (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- The opposite vertices are a and c. The two diagonals are unrestricted. -/
def Square {n : Nat} (f : Paint n) (a b c d : Fin n) (k : Colour) : Prop :=
  f a b = k ∧ f a d = k ∧ f c b = k ∧ f c d = k

def Forbidden {n : Nat} (f : Paint n) : Prop :=
  ∃ a b c d, Distinct a b c d ∧
    ((∃ k, k ≠ .black ∧ Square f a b c d k) ∨
     (Square f a b c d .black ∧ f a c = .black ∧ f b d = .black))

/-- Every symmetric four-colouring of the complete graph has a forbidden copy. -/
def Forces (n : Nat) : Prop := ∀ f : Paint n, Symmetric f → Forbidden f

def size : Nat := 36

/-- Bit (size * i + j) records the ordered pair (i,j). -/
def board : Colour → Nat
  | .red => 0x11042004002400120000008010c8207000000680600000802a80005880102008000364000a0004800400805080001200b800024042000044580009018800001421080001002400182404000050809000098d0000080030808100040a1004001d000000010001c0040400280000a00300001000220042300040020201008800602011180000802300000004a0001000862001401202000800120000000740000c00c0
  | .green => 0x60808080009002400000100051098088000100518000808c4000080002d8001080012005500204000024007400048014004002031008423000000c40500000018b00002808000031002400120404800300282100400806200809a0000100020002a0040100420003300000002000440040e00080001400600000500806280001000e2040201100000401052000c00480000000940000000a9000180180200100024
  | .blue => 0x882101000120048000000400a2040870000810a800001301100000500024004e000880080001b200001202800400406040004800cc01810a0000002328000884440000040480024080900028300200006100c0810094800004001842008040200140002e00000000800460041500020002100500000800180080002001520100806000301008c20018009000000012100008004300014014020004000900000011a
  | .black => 0x6071c7e3fbc0ff81ffdffe3fe00607007fff607007fff607007fff207fc01ff207fc01ff207fc01ffbf81f803fbf81f803fbf81f803f638007fff638007fff638007fffc3f03ffc0c3f03ffc0c3f03ffc06071c7e3f6071c7e3f6071c7e3fbc0ff81ffbc0ff81ffbc0ff81ffbc0ff81ffbc0ff81ffbc0ff81ff5f8fc7e005f8fc7e005f8fc7e00dffe3fe00dffe3fe00dffe3fe00dffe3fe00dffe3fe00dffe3fe00

def row (k : Colour) (i : Nat) : Nat :=
  (board k >>> (size * i)) &&& ((1 <<< size) - 1)

def read (i j : Nat) : Colour :=
  if (row .red i).testBit j then .red
  else if (row .green i).testBit j then .green
  else if (row .blue i).testBit j then .blue
  else .black

def witness : Paint size := fun i j => read i.val j.val

def common (k : Colour) (i j : Nat) : Nat := row k i &&& row k j

def sparse (m : Nat) : Bool := m == 0 || m == 2 ^ m.log2

def independent (m : Nat) : Bool :=
  (List.range size).all fun z =>
    if m.testBit z then (m &&& row .black z) == 0 else true

def checkPair (i j : Nat) : Bool :=
  if i == j then true else
    decide (read i j = read j i) &&
    ((row (read i j) i).testBit j &&
    (sparse (common .red i j) &&
    (sparse (common .green i j) &&
    (sparse (common .blue i j) &&
    (if (row .black i).testBit j then independent (common .black i j) else true)))))

set_option maxHeartbeats 5000000 in
theorem checked :
    (List.range size).all (fun i => (List.range size).all (checkPair i)) = true := by
  decide +kernel

theorem pair {i j : Fin size} (hne : i ≠ j) :
    witness i j = witness j i ∧
    (row (witness i j) i.val).testBit j.val = true ∧
    sparse (common .red i.val j.val) = true ∧
    sparse (common .green i.val j.val) = true ∧
    sparse (common .blue i.val j.val) = true ∧
    ((row .black i.val).testBit j.val = true →
      independent (common .black i.val j.val) = true) := by
  have hi := List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt)
  have h := List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt)
  have ne : i.val ≠ j.val := fun e => hne (Fin.ext e)
  simp only [checkPair, Nat.beq_eq_true_eq, ne, ite_false, Bool.and_eq_true,
    decide_eq_true_eq] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  intro hb
  have q := h.2.2.2.2.2
  rw [ite_eq_left hb] at q
  exact q

theorem symmetric : Symmetric witness := by
  intro i j
  by_cases h : i = j
  · rw [h]
  · exact (pair h).1

theorem member {i j : Fin size} {k : Colour} (ne : i ≠ j) (e : witness i j = k) :
    (row k i.val).testBit j.val = true := by
  rw [← e]
  exact (pair ne).2.1

theorem uniqueBit {m x y : Nat} (hs : sparse m = true)
    (hx : m.testBit x = true) (hy : m.testBit y = true) : x = y := by
  simp only [sparse, Bool.or_eq_true, Nat.beq_eq_true_eq] at hs
  cases hs with
  | inl h =>
    rw [h, Nat.zero_testBit] at hx
    contradiction
  | inr h =>
    rw [h, Nat.testBit_two_pow] at hx hy
    exact (of_decide_eq_true hx).symm.trans (of_decide_eq_true hy)

theorem noBlackEdge {m : Nat} {x y : Fin size} (h : independent m = true)
    (hx : m.testBit x.val = true) (hy : m.testBit y.val = true) (ne : x ≠ y) :
    witness x y ≠ .black := by
  intro e
  have hz := List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt)
  rw [ite_eq_left hx, Nat.beq_eq_true_eq] at hz
  have hb := congrArg (fun u : Nat => u.testBit y.val) hz
  change (m &&& row .black x.val).testBit y.val = (0 : Nat).testBit y.val at hb
  rw [Nat.testBit_and, hy, member ne e, Nat.zero_testBit] at hb
  contradiction

theorem opposite {a b c d : Fin size} {k : Colour} (h : Distinct a b c d)
    (s : Square witness a b c d k) :
    (common k a.val c.val).testBit b.val = true ∧
    (common k a.val c.val).testBit d.val = true := by
  obtain ⟨ab, _, ad, bc, _, cd⟩ := h
  obtain ⟨u, v, w, z⟩ := s
  simp only [common, Nat.testBit_and, member ab u, member ad v,
    member (Ne.symm bc) w, member cd z, Bool.and_self, and_self]

theorem avoids : ¬ Forbidden witness := by
  rintro ⟨a, b, c, d, distinct, bad⟩
  have ac := distinct.2.1
  have bd := distinct.2.2.2.2.1
  obtain ⟨_, _, hr, hg, hb, hk⟩ := pair ac
  cases bad with
  | inl cycle =>
    obtain ⟨k, nk, s⟩ := cycle
    obtain ⟨u, v⟩ := opposite distinct s
    have sp : sparse (common k a.val c.val) = true := by
      cases k with
      | red => exact hr
      | green => exact hg
      | blue => exact hb
      | black => exact False.elim (nk rfl)
    exact bd (Fin.ext (uniqueBit sp u v))
  | inr clique =>
    obtain ⟨s, e, f⟩ := clique
    obtain ⟨u, v⟩ := opposite distinct s
    exact noBlackEdge (hk (member ac e)) u v bd f

theorem counterexample : ∃ f : Paint 36, Symmetric f ∧ ¬ Forbidden f :=
  ⟨witness, symmetric, avoids⟩

/-- Restrict the colouring to the first n vertices. -/
theorem restriction {n : Nat} (h : n ≤ size) : ¬ Forces n := by
  intro force
  let up : Fin n → Fin size := Fin.castLE h
  have liftNe : ∀ {x y : Fin n}, x ≠ y → up x ≠ up y :=
    fun ne eq => ne (Fin.ext (congrArg (@Fin.val size) eq))
  obtain ⟨a, b, c, d, ⟨ab, ac, ad, bc, bd, cd⟩, bad⟩ :=
    force (fun x y => witness (up x) (up y)) (fun x y => symmetric (up x) (up y))
  exact avoids ⟨up a, up b, up c, up d,
    ⟨liftNe ab, liftNe ac, liftNe ad, liftNe bc, liftNe bd, liftNe cd⟩, bad⟩

/-- Every order forcing the required monochromatic subgraph is at least 37. -/
theorem ramsey_lower_bound {n : Nat} (h : Forces n) : 37 ≤ n :=
  Nat.le_of_not_lt (fun lt => restriction (Nat.lt_succ_iff.mp lt) h)

#print axioms checked
#print axioms avoids
#print axioms counterexample
#print axioms restriction
#print axioms ramsey_lower_bound

end SquareClique
