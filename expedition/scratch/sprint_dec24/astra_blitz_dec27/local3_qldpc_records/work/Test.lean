import Init
namespace Astra

-- Lists of monomials, with multiplicities reduced modulo two by the XOR sum.
def total {ι : Type} (s : List ι) (f : ι → Bool) : Bool :=
  s.foldr (fun i t => f i ^^ t) false

theorem exchange {ι κ : Type} (s : List ι) (t : List κ) (f : ι → κ → Bool) :
    total s (fun i => total t (f i)) = total t (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil =>
    induction t with
    | nil => rfl
    | cons _ _ ih => exact ih.trans (Bool.false_xor _).symm
  | cons i s ih =>
    change (total t (f i) ^^ total s (fun k => total t (f k))) = _
    rw [ih]
    clear ih
    induction t with
    | nil => rfl
    | cons j t ht =>
      change ((f i j ^^ total t (f i)) ^^
        (total s (fun k => f k j) ^^ total t (fun l => total s (fun k => f k l)))) =
        ((f i j ^^ total s (fun k => f k j)) ^^ total t (fun l => total (i :: s) (fun k => f k l)))
      rw [← ht, Bool.xor_assoc, Bool.xor_assoc (f i j), ← Bool.xor_assoc (total t (f i)),
          Bool.xor_comm (total t (f i)), Bool.xor_assoc]

-- The two mixed products of [A B] and the transpose of [Bᵀ Aᵀ].
theorem css {V : Type} (A B : V → V) (comm : ∀ v, A (B v) = B (A v))
    (coeff : V → Bool) (v : V) :
    (coeff (A (B v)) ^^ coeff (B (A v))) = false := by
  rw [comm, Bool.xor_self]

structure GroupOps (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  oneL : ∀ x, mul one x = x
  oneR : ∀ x, mul x one = x
  invL : ∀ x, mul (inv x) x = one
  invR : ∀ x, mul x (inv x) = one

variable {G : Type} (g : GroupOps G)

def left (a : List G) (f : G → Bool) (x : G) :=
  total a (fun u => f (g.mul u x))
def right (b : List G) (f : G → Bool) (x : G) :=
  total b (fun v => f (g.mul x v))

theorem commute (a b : List G) (f : G → Bool) :
    left g a (right g b f) = right g b (left g a f) := by
  funext x
  unfold left right
  simp only [g.assoc]
  exact exchange a b (fun u v => f (g.mul u (g.mul x v)))

theorem antipodeL (u x y : G) : g.mul u x = y ↔ g.mul (g.inv u) y = x := by
  constructor
  · rintro rfl
    rw [← g.assoc, g.invL, g.oneL]
  · intro e
    rw [← e, ← g.assoc, g.invR, g.oneL]

theorem antipodeR (u x y : G) : g.mul x u = y ↔ g.mul y (g.inv u) = x := by
  constructor
  · rintro rfl
    rw [g.assoc, g.invR, g.oneR]
  · intro e
    rw [← e, g.assoc, g.invL, g.oneR]

def delta [DecidableEq G] (y x : G) : Bool := decide (x = y)

theorem transposeL [DecidableEq G] (a : List G) (x y : G) :
    left g (a.map g.inv) (delta x) y = left g a (delta y) x := by
  induction a with
  | nil => rfl
  | cons u a ih =>
    change (decide (g.mul (g.inv u) y = x) ^^ left g (a.map g.inv) (delta x) y) =
      (decide (g.mul u x = y) ^^ left g a (delta y) x)
    simp only [ih, antipodeL g u x y]

theorem transposeR [DecidableEq G] (b : List G) (x y : G) :
    right g (b.map g.inv) (delta x) y = right g b (delta y) x := by
  induction b with
  | nil => rfl
  | cons u b ih =>
    change (decide (g.mul y (g.inv u) = x) ^^ right g (b.map g.inv) (delta x) y) =
      (decide (g.mul x u = y) ^^ right g b (delta y) x)
    simp only [ih, antipodeR g u x y]

-- Evaluate the Z row at y as a column, then multiply by the X row at x.
theorem twoBlock [DecidableEq G] (a b : List G) (x y : G) :
    (left g a (fun t => right g (b.map g.inv) (delta t) y) x ^^
      right g b (fun t => left g (a.map g.inv) (delta t) y) x) = false := by
  simp only [transposeL, transposeR]
  exact css (left g a) (right g b) (commute g a b) (fun f => f x) (delta y)
#print axioms twoBlock

-- Concrete masks use Nat bit j for physical qubit j.
def clear (x : Nat) := x &&& (x - 1)

-- The fuel bound returns a sentinel above all checked weights.
def weight : Nat → Nat → Nat
  | 0, x => if x == 0 then 0 else 1
  | n+1, x => if x == 0 then 0 else weight n (clear x) + 1

def orth (a b : List Nat) :=
  a.all fun x => b.all fun y => weight 12 (x &&& y) % 2 == 0

def maxRow (rows : List Nat) : Nat :=
  rows.foldl (fun m x => max m (weight 12 x)) 0

-- Increment all binary column counters in parallel. Four planes plus overflow.
def bump (c : Nat × Nat × Nat × Nat × Nat) (v : Nat) :=
  let (a,b,d,e,o) := c
  let u := v &&& a
  let w := u &&& b
  let z := w &&& d
  (a ^^^ v, b ^^^ u, d ^^^ w, e ^^^ z, o ||| (e &&& z))

def maxCol (rows : List Nat) : Nat :=
  let (a,b,c,d,o) := rows.foldl bump (0,0,0,0,0)
  let pc := if d == 0 then c else c &&& d
  let pb := if d ||| c == 0 then b else b &&& (if pc == 0 then d else pc)
  let pa := if d ||| c ||| b == 0 then a
            else a &&& (if pb != 0 then pb else if pc != 0 then pc else d)
  if o != 0 then 16 else
    (if d != 0 then 8 else 0) + (if pc != 0 then 4 else 0) +
    (if pb != 0 then 2 else 0) + (if pa != 0 then 1 else 0)

def step (row x : Nat) : Nat :=
  if x &&& (row ^^^ clear row) == 0 then x else x ^^^ row

-- Oldest pivot first. Each new row vanishes at every earlier pivot.
def normal (basis : List Nat) (v : Nat) : Nat := basis.foldr step v

def insertRow (basis : List Nat) (v : Nat) :=
  let u := normal basis v
  if u == 0 then basis else u :: basis

def echelon (h : List Nat) := h.foldl insertRow []
def rank (h : List Nat) := (echelon h).length
def dimension (n : Nat) (x z : List Nat) := n - rank x - rank z

def logical (n d : Nat) (own opposite : List Nat) (v : Nat) : Bool :=
  v < 2^n && weight 12 v == d && orth [v] opposite && normal (echelon own) v != 0

def checks (n w cx cz ct : Nat) (x z : List Nat) : Bool :=
  (x ++ z).all (fun row => decide (row < 2^n)) &&
  maxRow x == w && maxRow z == w && maxCol x == cx && maxCol z == cz &&
  maxCol (x ++ z) == ct

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

-- The row space is the set of all XORs with one binary choice per row.
def extend (S : Nat → Prop) (u x : Nat) : Prop := S x ∨ S (x ^^^ u)
def rowSpace (rows : List Nat) := rows.foldl extend (fun x => x = 0)
def span : List Nat → Nat → Prop
  | [] => fun x => x = 0
  | u :: us => extend (span us) u

def independent : List Nat → Prop
  | [] => True
  | u :: us => independent us ∧ ¬span us u

def HasRank (rows : List Nat) (r : Nat) : Prop :=
  ∃ b : List Nat, b.length = r ∧ independent b ∧ span b = rowSpace rows

theorem cancel (x u : Nat) : x ^^^ u ^^^ u = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem swapLast (x u v : Nat) : x ^^^ u ^^^ v = x ^^^ v ^^^ u := by
  rw [Nat.xor_assoc, Nat.xor_comm u v, Nat.xor_assoc]

theorem flip (b : List Nat) (u : Nat) (hu : u ∈ b) (x : Nat) :
    span b (x ^^^ u) ↔ span b x := by
  induction b generalizing x with
  | nil => cases hu
  | cons v b ih =>
    simp only [span, extend]
    rcases List.mem_cons.mp hu with h | h
    · subst v
      rw [cancel, or_comm]
    · rw [swapLast, ih h, ih h]

theorem reducePreserves (b t : List Nat) (sub : ∀ y ∈ t, y ∈ b) (x v : Nat) :
    span b (x ^^^ normal t v) ↔ span b (x ^^^ v) := by
  induction t with
  | nil => rfl
  | cons u t ih =>
    have h := ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))
    change span b (x ^^^ step u (normal t v)) ↔ _
    unfold step
    split
    · exact h
    · rw [← Nat.xor_assoc, flip b u (sub u (List.mem_cons_self ..))]
      exact h

theorem insertPreserves (b : List Nat) (u : Nat) :
    span (insertRow b u) = extend (span b) u := by
  funext x
  apply propext
  have h := reducePreserves b b (fun _ hy => hy) x u
  unfold insertRow
  dsimp only
  split
  · rename_i hz
    rw [beq_iff_eq.mp hz, Nat.xor_zero] at h
    exact ⟨Or.inl, fun e => e.elim id h.mpr⟩
  · exact or_congr Iff.rfl h

theorem basisSpan (rows b : List Nat) :
    span (rows.foldl insertRow b) = rows.foldl extend (span b) := by
  induction rows generalizing b with
  | nil => rfl
  | cons a t ih => rw [List.foldl_cons, List.foldl_cons, ih, insertPreserves]

-- Certify all the pivot conditions, independently of how the rows were found.
def cleanAt (v r : Nat) := (v &&& (r ^^^ clear r)) == 0
def triangular : List Nat → Bool
  | [] => true
  | u :: t => triangular t && u != 0 && step u u == 0 && t.all (cleanAt u)

theorem normalZero (t : List Nat) : normal t 0 = 0 := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    change step r (normal t 0) = 0
    rw [ih]
    simp only [step, Nat.zero_and, BEq.rfl, ↓reduceIte]

theorem shiftNormal (t : List Nat) (v x : Nat) (h : t.all (cleanAt v) = true) :
    normal t (x ^^^ v) = normal t x ^^^ v := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    simp only [List.all_cons, Bool.and_eq_true, cleanAt, beq_iff_eq] at h
    change step r (normal t (x ^^^ v)) = step r (normal t x) ^^^ v
    rw [ih h.2]
    unfold step
    rw [Nat.and_xor_distrib_right, h.1, Nat.xor_zero]
    split
    · rfl
    · exact swapLast _ _ _

theorem sound (b : List Nat) (h : triangular b = true) :
    independent b ∧ ∀ x, span b x → normal b x = 0 := by
  induction b with
  | nil => exact ⟨True.intro, fun _ hx => hx⟩
  | cons u t ih =>
    simp only [triangular, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨ht, hn⟩, hs⟩, hc⟩ := h
    obtain ⟨ind, red⟩ := ih ht
    constructor
    · refine ⟨ind, fun hu => hn ?_⟩
      have eq := shiftNormal t u 0 hc
      rw [Nat.zero_xor, red _ hu, normalZero, Nat.zero_xor] at eq
      exact eq.symm
    · intro x hx
      change step u (normal t x) = 0
      rcases hx with h0 | h1
      · rw [red _ h0]
        simp [step]
      · have eq := shiftNormal t u (x ^^^ u) hc
        rw [cancel, red _ h1, Nat.zero_xor] at eq
        rw [eq, hs]

theorem rankCertificate (h : List Nat) (r : Nat) (ok : triangular (echelon h) = true)
    (len : rank h = r) : HasRank h r :=
  ⟨echelon h, len, (sound _ ok).1, basisSpan h []⟩

theorem outside (h : List Nat) (v : Nat) (ok : triangular (echelon h) = true)
    (nz : normal (echelon h) v ≠ 0) : ¬rowSpace h v := by
  intro hv
  have e : span (echelon h) = rowSpace h := basisSpan h []
  rw [← e] at hv
  exact nz ((sound _ ok).2 v hv)

#print axioms css
#print axioms commute
#print axioms transposeL
#print axioms transposeR
#print axioms rankCertificate
#print axioms outside

-- BEGIN DATA
namespace N116
def hX : List Nat := [
  0x800080002020200000002000,
  0x80100004040400000000200,
  0x100200000480800000000400,
  0x200020000900080000000800,
  0x400040001200100000001000,
  0x1002000040008000000004002,
  0x2004000008010000000008004,
  0x4000400010001000000010008,
  0x8000800020002000000020010,
  0x200010000400080000000800020,
  0x20020000800100000000080040,
  0x40040000080200000000100080,
  0x80008000100020000000200100,
  0x4000200008000000000010000204,
  0x400400010000000000001000408,
  0x800800001000000000002000810,
  0x1000080002000000000004001001,
  0x2000100004000000000008002002,
  0x80004000100000000000100004080,
  0x8008000200000000000020008100,
  0x10010000020000000000040010000,
  0x20001000040000000000000020020,
  0x40002000080000000000080040040,
  0x80002000004000002000080800,
  0x100004000000400000200101000,
  0x200000400000800000400202000,
  0x20000800001000000800400200,
  0x40001000002000001000800400,
  0x1000020000040000040001010000,
  0x2000040000008000004002020000,
  0x4000008000010000008004040000,
  0x20000400000800000800020200000,
  0x40000800000080000080040400000,
  0x80000080000100000100000800000,
  0x8000100000200000200080080000,
  0x10000200000400000400100100000,
  0x8000010001010000204000000,
  0x10000001002001000408000000,
  0x1000002004002000810000000,
  0x2000004000404001001000000,
  0x4000008000808002002000000,
  0x100000200020200004000000000,
  0x20000040040040010100000000,
  0x40000080008080020020000000,
  0x80000100010100040040000000,
  0x2000004000200000080800000010,
  0x4000000400400000101000000001,
  0x400000800800000202000000002,
  0x800001000080000400200000004,
  0x1000002000100000800400000008,
  0x40000040004000001010000000000,
  0x80000008008000002020000000020,
  0x10000010001000008004000000080,
  0x20000020002000010008000000100]
def vX : Nat := 0x10010000000081480010102081
def hZ : List Nat := [
  0x800000008008000020002000004,
  0x1000000010010000040004000008,
  0x2000000001020000004008000010,
  0x4000000002000000008010000001,
  0x400000004040000010001000002,
  0x10000000100080000400040000080,
  0x80000000040400000100100000020,
  0x8000000080800000200020000040,
  0x2001000808000400000800,
  0x4002001010000800001000,
  0x404002001001000002000,
  0x808004002002000000200,
  0x1010000404000200000400,
  0x20020010100008000010000,
  0x40040020200010000020000,
  0x8080000020020000040000,
  0x100040040040000004000,
  0x10200008080004000008000,
  0x400400100000100000200008,
  0x800800200000200000400010,
  0x81000400000400000800001,
  0x102000800000800000080002,
  0x204000080000080000100004,
  0x8008002000002000004000100,
  0x1010008000008000010000020,
  0x2020010000010000001000040,
  0x4040001000001000002000080,
  0x200100080000080000080002000,
  0x20200100000100000100000200,
  0x40400200000200000020000400,
  0x80800020000020000040000800,
  0x2001000800000000000800020002,
  0x4002001000000000001000040004,
  0x404002000000000002000004008,
  0x808004000000000000200008010,
  0x1010000400000000000400010001,
  0x40020000000000000010000400040,
  0x80040010000000000020000800080,
  0x8080020000000000040000080100,
  0x20200008000000000008000200020,
  0x400100000002000200008000400,
  0x800200000004000400010000800,
  0x1000400000000400800001001000,
  0x2000800000000800080002002000,
  0x4000080000001000100004000200,
  0x8002000000000004000080008000,
  0x10004000000040008000100010000,
  0x20008000000008010000020020000,
  0x40010000000010001000040040000,
  0x40000000400480001000100000,
  0x80000000800900002000200000,
  0x100000000081200000200400000,
  0x200000000102020000400800000,
  0x20000000204040000800080000]
def vZ : Nat := 0x80200210008000800100000101081
theorem orthogonal : orth hX hZ = true := by decide +kernel
#print axioms orthogonal
theorem weights : checks 116 6 3 3 6 hX hZ = true := by decide +kernel
#print axioms weights
theorem triX : triangular (echelon hX) = true := by decide +kernel
#print axioms triX
theorem triZ : triangular (echelon hZ) = true := by decide +kernel
#print axioms triZ
theorem ranks : rank hX = 54 ∧ rank hZ = 54 ∧ dimension 116 hX hZ = 8 := by decide +kernel
#print axioms ranks
theorem witnessX : logical 116 11 hX hZ vX = true := by decide +kernel
#print axioms witnessX
theorem witnessZ : logical 116 11 hZ hX vZ = true := by decide +kernel
#print axioms witnessZ
theorem bases : HasRank hX 54 ∧ HasRank hZ 54 :=
  ⟨rankCertificate _ _ triX ranks.1, rankCertificate _ _ triZ ranks.2.1⟩
#print axioms bases
theorem nontrivial : ¬rowSpace hX vX ∧ ¬rowSpace hZ vZ := by
  constructor
  · exact outside _ _ triX (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp witnessX).2)
  · exact outside _ _ triZ (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp witnessZ).2)
#print axioms nontrivial
end N116

end Astra
