import Init
namespace CyclicChecks
set_option Elab.async false

-- Concrete masks use Nat bit j for physical qubit j.
def clear (x : Nat) := x &&& (x - 1)

-- The fuel bound returns a sentinel above all checked weights.
def weight : Nat → Nat → Nat
  | 0, x => if x == 0 then 0 else 1
  | n+1, x => if x == 0 then 0 else weight n (clear x) + 1

-- Each lane has 1024 bits. Multiplication by the lane mask replicates x.
-- After ten XOR shifts, bit 1024*i is the parity of lane i.
def lanes (b : List Nat) : Nat := b.foldl (fun z y => (z <<< 1024) ||| y) 0
def broadcast (b : List Nat) : Nat := b.foldl (fun z _ => (z <<< 1024) ||| 1) 0
def parityLanes (x : Nat) :=
  let a := x ^^^ (x >>> 1)
  let b := a ^^^ (a >>> 2)
  let c := b ^^^ (b >>> 4)
  let d := c ^^^ (c >>> 8)
  let e := d ^^^ (d >>> 16)
  let f := e ^^^ (e >>> 32)
  let g := f ^^^ (f >>> 64)
  let h := g ^^^ (g >>> 128)
  let i := h ^^^ (h >>> 256)
  i ^^^ (i >>> 512)

def orth (a b : List Nat) :=
  let u := broadcast b
  let r := lanes b
  a.all fun x => (parityLanes ((x * u) &&& r) &&& u) == 0

def maxRow (rows : List Nat) : Nat :=
  rows.foldl (fun m x => max m (weight 24 x)) 0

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
  v < 2^n && weight 24 v == d && orth [v] opposite && normal (echelon own) v != 0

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
def pivots : List Nat → Nat
  | [] => 0
  | r :: t => (r ^^^ clear r) ||| pivots t

theorem clearPivots (v : Nat) (t : List Nat) :
    (v &&& pivots t) = 0 ↔ t.all (cleanAt v) = true := by
  induction t with
  | nil => simp [pivots]
  | cons r t ih =>
    simp only [pivots, Nat.and_or_distrib_left, Nat.or_eq_zero_iff, ih,
      List.all_cons, Bool.and_eq_true, cleanAt, beq_iff_eq]
#print axioms clearPivots

def triangular : List Nat → Bool
  | [] => true
  | u :: t => triangular t && u != 0 && step u u == 0 && (u &&& pivots t) == 0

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
    simp only [triangular, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, clearPivots] at h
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

#print axioms cancel
#print axioms swapLast
#print axioms flip
#print axioms reducePreserves
#print axioms insertPreserves
#print axioms basisSpan
#print axioms normalZero
#print axioms shiftNormal
#print axioms sound
#print axioms rankCertificate
#print axioms outside

-- Positive reduced fractions represent the equality of two rational numbers.
def score (n k d num den : Nat) : Prop :=
  n > 0 ∧ den > 0 ∧ Nat.gcd num den = 1 ∧ k * d^2 * den = num * n

instance (n k d num den : Nat) : Decidable (score n k d num den) := by
  unfold score
  infer_instance

-- A step on every circulant block moves its final bit to the first position.
def endBits (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (endBits p n <<< p) ^^^ (1 <<< (p-1))

def spin (p blocks v : Nat) :=
  let top := v &&& endBits p blocks
  ((v ^^^ top) <<< 1) ^^^ (top >>> (p-1))

def turns (p : Nat) : Nat → List Nat → List Nat
  | 0, a => a
  | _+1, [] => []
  | r+1, x :: xs => xs.take (p-1) ++ (x :: turns p r (xs.drop (p-1)))

theorem turnsSub (p r : Nat) (a : List Nat) (x : Nat)
    (h : x ∈ turns p r a) : x ∈ a := by
  induction r generalizing a with
  | zero => exact h
  | succ r ih =>
    cases a with
    | nil => exact h
    | cons y ys =>
      simp only [turns, List.mem_append, List.mem_cons] at h
      rcases h with e | e | e
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_take e)
      · simp [e]
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop (ih _ e))
#print axioms turnsSub

def closedRows (p blocks : Nat) (a : List Nat) :=
  a.map (spin p blocks) == turns p blocks a

theorem spinLinear (p b x y : Nat) :
    spin p b (x ^^^ y) = spin p b x ^^^ spin p b y := by
  unfold spin
  dsimp only
  rw [Nat.and_xor_distrib_right, Nat.shiftRight_xor_distrib]
  have shuffle (i j k l : Nat) :
      (i ^^^ j) ^^^ (k ^^^ l) = (i ^^^ k) ^^^ (j ^^^ l) := by
    rw [← Nat.xor_assoc, swapLast i j k, Nat.xor_assoc]
  rw [shuffle x y, Nat.shiftLeft_xor_distrib, shuffle]

theorem reverseSpan (a b : List Nat) :
    span (a.reverse ++ b) = a.foldl extend (span b) := by
  induction a generalizing b with
  | nil => rfl
  | cons u a ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih, List.foldl_cons]
    rfl

theorem zeroSpan (a : List Nat) : span a 0 := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

theorem pushRows (p b : Nat) (a t : List Nat)
    (h : ∀ q ∈ t, spin p b q ∈ a) (v : Nat) (hv : span t v) :
    span a (spin p b v) := by
  induction t generalizing v with
  | nil =>
    change v = 0 at hv
    subst v
    simpa [spin] using zeroSpan a
  | cons q t ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases hv with e | e
    · exact ht _ e
    · have hh := ht _ e
      rw [spinLinear] at hh
      exact (flip a _ (h q (by simp)) _).mp hh

theorem spinPreserves (p b : Nat) (a : List Nat) (h : closedRows p b a = true) :
    ∀ v, rowSpace a v → rowSpace a (spin p b v) := by
  have eq : span a.reverse = rowSpace a := by
    simpa only [List.append_nil, rowSpace, span] using reverseSpan a []
  rw [← eq]
  intro v hv
  apply pushRows p b a.reverse a.reverse _ v hv
  intro q hq
  apply List.mem_reverse.mpr
  have eq : a.map (spin p b) = turns p b a := beq_iff_eq.mp h
  apply turnsSub p b a
  rw [← eq]
  exact List.mem_map_of_mem (List.mem_reverse.mp hq)

-- Abstract exact search. A label contains all pairings with a kernel basis.
-- Its XOR is zero precisely for stabilisers when restricted to cycles.
namespace Search
variable {α : Type}
def total (c : α → Nat) : List α → Nat
  | [] => 0
  | q :: qs => c q ^^^ total c qs

theorem permTotal (c : α → Nat) {a b : List α} (h : a.Perm b) :
    total c a = total c b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap x y l => simp only [total, ← Nat.xor_assoc, Nat.xor_comm (c x) (c y)]
  | trans _ _ ih jh => exact ih.trans jh

theorem forced (c : α → Nat) (qs : List α) (i : Nat)
    (h : (total c qs).testBit i = true) : ∃ q ∈ qs, (c q).testBit i = true := by
  induction qs with
  | nil => simp [total] at h
  | cons a l ih =>
    cases e : (c a).testBit i with
    | true => exact ⟨a,by simp,e⟩
    | false =>
      simp [total,Nat.testBit_xor,e] at h
      obtain ⟨q,hq,hh⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ hq,hh⟩

-- If no qubit can cover two chosen checks, each consumes a distinct slot.
theorem packed [DecidableEq α] (c : α → Nat) (qs : List α) (I : List Nat) (hn : I.Nodup)
    (odd : ∀ i ∈ I, (total c qs).testBit i = true)
    (sep : ∀ q ∈ qs, ∀ i ∈ I, ∀ j ∈ I, (c q).testBit i = true →
      (c q).testBit j = true → i = j) : I.length ≤ qs.length := by
  induction I generalizing qs with
  | nil => simp
  | cons i I ih =>
    obtain ⟨q,hq,hit⟩ := forced c qs i (odd i (by simp))
    obtain ⟨hi,hn'⟩ := List.nodup_cons.mp hn
    have small := ih (qs.erase q) hn' (by
      intro j hj
      have hh := odd j (by simp [hj])
      have off : (c q).testBit j = false := by
        cases e : (c q).testBit j with
        | false => rfl
        | true =>
          have ij := sep q hq i (by simp) j (by simp [hj]) hit e
          exact (hi (ij.symm ▸ hj)).elim
      rw [permTotal c (List.perm_cons_erase hq), total, Nat.testBit_xor, off] at hh
      simpa using hh) (fun r hr a ha b hb =>
        sep r (List.mem_of_mem_erase hr) a (by simp [ha]) b (by simp [hb]))
    have pos := List.length_pos_of_mem hq
    rw [List.length_erase_of_mem hq] at small
    simp only [List.length_cons]
    omega

def minimal (c l : α → Nat) (size : Nat) : Prop :=
  ∀ xs, xs.Nodup → total c xs = 0 → total l xs ≠ 0 → size ≤ xs.length

-- Closed rules out all completions to a globally shortest logical support.
def Closed (c l : α → Nat) (live : α → Prop) (s z used left : Nat) : Prop :=
  ∀ xs : List α, xs.Nodup → (∀ q ∈ xs, live q) → xs.length ≤ left →
    total c xs = s → total l xs ≠ z → minimal c l (used + xs.length) → False

theorem stabiliserCut (c l : α → Nat) (live : α → Prop) (u b : Nat) (h : 0 < u) :
    Closed c l live 0 0 u b := by
  intro xs hn _ _ hs hz hm
  have := hm xs hn hs hz
  omega

theorem oddCut (c l : α → Nat) (live : α → Prop) (s z u b i : Nat)
    (hi : s.testBit i = true) (dead : ∀ q, live q → (c q).testBit i = false) :
    Closed c l live s z u b := by
  intro xs _ hv _ hs _ _
  rw [← hs] at hi
  obtain ⟨q,hq,h⟩ := forced c xs i hi
  rw [dead q (hv q hq)] at h
  contradiction

theorem packingCut [DecidableEq α] (c l : α → Nat) (live : α → Prop) (s z u b : Nat)
    (I : List Nat) (hn : I.Nodup) (odd : ∀ i ∈ I, s.testBit i = true)
    (sep : ∀ q, live q → ∀ i ∈ I, ∀ j ∈ I, (c q).testBit i = true →
      (c q).testBit j = true → i = j) (h : b < I.length) :
    Closed c l live s z u b := by
  intro xs _ hv hl hs _ _
  rw [← hs] at odd
  exact Nat.not_lt_of_ge (Nat.le_trans (packed c xs I hn odd
    (fun q hq => sep q (hv q hq))) hl) h

-- The excluded child keeps the same budget. Iterating this rule along an
-- odd check partitions completions by the first available qubit they use.
theorem branch [DecidableEq α] (c l : α → Nat) (live : α → Prop) (s z u b : Nat) (q : α)
    (takeQ : Closed c l (fun j => live j ∧ j ≠ q) (s ^^^ c q) (z ^^^ l q) (u+1) b)
    (skipQ : Closed c l (fun j => live j ∧ j ≠ q) s z u (b+1)) :
    Closed c l live s z u (b+1) := by
  intro xs hn hv hl hs hz hm
  by_cases h : q ∈ xs
  · have he := List.perm_cons_erase h
    have len := he.length_eq
    simp only [List.length_cons] at len
    apply takeQ (xs.erase q) (hn.erase q)
    · intro j hj
      exact ⟨hv j (List.mem_of_mem_erase hj),fun e => hn.not_mem_erase (e ▸ hj)⟩
    · omega
    · rw [← hs, permTotal c he, total, Nat.xor_comm (c q), cancel]
    · intro eq
      apply hz
      rw [permTotal l he, total, eq, Nat.xor_comm (l q), cancel]
    · rwa [show u+1+(xs.erase q).length = u+xs.length by omega]
  · exact skipQ xs hn (fun j hj => ⟨hv j hj,fun e => h (e ▸ hj)⟩) hl hs hz hm

theorem rootBound (c l : α → Nat) (b : Nat)
    (roots : ∀ q, Closed c l (fun j => j ≠ q) (c q) (l q) 1 b)
    (xs : List α) (hn : xs.Nodup) (hs : total c xs = 0) (hz : total l xs ≠ 0)
    (hm : minimal c l xs.length) : b+2 ≤ xs.length := by
  cases xs with
  | nil => exact (hz rfl).elim
  | cons q qs =>
    by_cases h : qs.length ≤ b
    · obtain ⟨hq,hnd⟩ := List.nodup_cons.mp hn
      apply False.elim
      apply roots q qs hnd (fun j hj e => hq (e ▸ hj)) h
      · rw [total, Nat.xor_comm] at hs
        rw [← cancel (total c qs) (c q), hs, Nat.zero_xor]
      · intro e
        exact hz (by rw [total,e,Nat.xor_self])
      · simpa [Nat.add_comm] using hm
    · simp only [List.length_cons]
      omega

#print axioms spinLinear
#print axioms reverseSpan
#print axioms zeroSpan
#print axioms pushRows
#print axioms spinPreserves
#print axioms permTotal
#print axioms forced
#print axioms packed
#print axioms stabiliserCut
#print axioms oddCut
#print axioms packingCut
#print axioms branch
#print axioms rootBound
-- A table of tails is complete when every short support with
-- the requested syndrome occurs in its bucket.
theorem tailCut (c l : α → Nat) (live : α → Prop) (s z u b : Nat)
    (bucket : List (List α))
    (cover : ∀ xs : List α, xs.Nodup → xs.length ≤ b → total c xs = s → xs ∈ bucket)
    (agree : ∀ xs ∈ bucket, (∀ q ∈ xs, live q) → total l xs = z) :
    Closed c l live s z u b := by
  intro xs hn hl hb he hz _
  exact hz (agree xs (cover xs hn hb he) hl)

-- When a linear combination of check bits is one on every column,
-- the parity of a word is the same combination of its syndrome bits.
theorem parityCut (c : α → Nat) (isOdd : Nat → Bool)
    (zero : isOdd 0 = false)
    (toggle : ∀ q x, isOdd (c q ^^^ x) = !isOdd x)
    (xs : List α) (cycle : total c xs = 0) : xs.length % 2 = 0 := by
  have h : ∀ ys : List α, isOdd (total c ys) = true ↔ ys.length % 2 = 1 := by
    intro ys
    induction ys with
    | nil => simp [total,zero]
    | cons q ys ih =>
      rw [total, toggle, List.length_cons]
      cases e : isOdd (total c ys) <;> simp [e] at ih ⊢ <;> omega
  have hh := h xs
  rw [cycle, zero] at hh
  simp at hh
  omega
#print axioms tailCut
#print axioms parityCut
end Search


-- Verify the entire orbit with a shared reduced basis.
def walk (f : Nat → Nat) (ok : Nat → Bool) : Nat → Nat → Nat
  | 0, x => x
  | m+1, x => if ok x then walk f ok m (f x) else 0

def iterate (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | m+1 => f (iterate f x m)

theorem walkSound (f : Nat → Nat) (ok : Nat → Bool) (m x : Nat)
    (h : walk f ok m x ≠ 0) :
    ∀ i, i < m → ok (iterate f x i) = true := by
  induction m generalizing x with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [walk] at h
    split at h
    · rename_i hx
      intro i hi
      cases i with
      | zero => exact hx
      | succ i =>
        have shift (j : Nat) :
            iterate f x (j+1) = iterate f (f x) j := by
          induction j with
          | zero => rfl
          | succ k hk => exact congrArg f hk
        rw [shift]
        exact ih _ h i (by omega)
    · contradiction

def orbit (n p b d : Nat) (a h : List Nat) (v : Nat) :=
  let basis := echelon a
  let ok := fun x => x < 2^n && weight 24 x == d && orth [x] h && normal basis x != 0
  walk (spin p b) ok p v == v && v != 0


theorem orbitSound (n p b d : Nat) (a h : List Nat) (v : Nat)
    (cert : orbit n p b d a h v = true) :
    ∀ i, i < p → logical n d a h (iterate (spin p b) v i) = true := by
  unfold orbit at cert
  dsimp only at cert
  obtain ⟨he,hv⟩ := (Bool.and_eq_true _ _).mp cert
  have eq := beq_iff_eq.mp he
  exact walkSound _ _ _ _ (fun h0 => (bne_iff_ne.mp hv) (eq.symm.trans h0))


#print axioms walkSound
#print axioms orbitSound

theorem combine (x z : List Nat) (n a b k : Nat) (rx : rank x = a)
    (rz : rank z = b) (h : n - a - b = k) :
    rank x = a ∧ rank z = b ∧ dimension n x z = k := by
  exact ⟨rx,rz,by unfold dimension; rw [rx,rz,h]⟩
#print axioms combine

-- Check the pairwise intersections directly as well as by packed parity.
def pairTest (a b : List Nat) : Bool :=
  a.all fun x => b.all fun y =>
    let u := x &&& y
    u == 0 || (clear u != 0 && clear (clear u) == 0)

theorem pairwise (a b : List Nat) (h : pairTest a b = true) :
    ∀ x ∈ a, ∀ y ∈ b, weight 24 (x &&& y) = 0 ∨ weight 24 (x &&& y) = 2 := by
  intro x hx y hy
  have v := List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
  dsimp only at v
  rcases Bool.or_eq_true _ _ |>.mp v with hz | ht
  · exact Or.inl (by rw [beq_iff_eq.mp hz]; rfl)
  · obtain ⟨hn,ht⟩ := (Bool.and_eq_true _ _).mp ht
    have nz : (x &&& y) ≠ 0 := by
      intro he
      rw [he] at hn
      contradiction
    right
    simp only [weight, beq_iff_eq, nz, ↓reduceIte, bne_iff_ne.mp hn, beq_iff_eq.mp ht]
#print axioms pairwise

end CyclicChecks
