import Init
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def allB (f : Nat → Bool) (k : Nat) : Bool :=
  Nat.rec true (fun i b => (f i && b)) k

def byte (g i : Nat) := Nat.mod (Nat.shiftRight g i) 256
def deg (g i : Nat) := byte g (264*i)
def hop (g i p : Nat) := byte g (264*i+8+16*p)
def rev (g i p : Nat) := byte g (264*i+16+16*p)
def dest (r k : Nat) := byte r (8*k)
def localOK (g n r i p : Nat) : Bool :=
  let j := hop g i p
  let q := rev g i p
  Nat.ble j.succ n && (!(Nat.beq j i) &&
   (Nat.ble q.succ (deg g j) && (Nat.beq (hop g j q) i &&
   (Nat.beq (rev g j q) p && (Nat.beq (dest r j) i &&
    allB (fun u =>
     let k := hop g j u
     Bool.rec (motive := fun _ => Bool) (Nat.beq (dest r k) j) (Nat.beq u q) (Nat.beq k i)) (deg g j))))))
def check (g n : Nat) : List Nat → Nat → Bool
 | [], k => Nat.beq k 0
 | r :: rs, k => allB (localOK g n r (k-1)) (deg g (k-1)) && check g n rs (k-1)

/-- Vertices are the natural numbers below n. The p-th entry in row i
is a neighbour of i, with p starting at zero. -/
def Adj (g i j : Nat) : Prop := ∃ p, p < deg g i ∧ hop g i p = j

def degreeSum (g : Nat) (n : Nat) : Nat :=
  Nat.rec 0 (fun i t => deg g i + t) n

def Simple (g n : Nat) : Prop :=
  (∀ i, i < n → ∀ p, p < deg g i → hop g i p < n) ∧
  (∀ i, i < n → ∀ p, p < deg g i → ∀ q, q < deg g i →
    hop g i p = hop g i q → p = q) ∧
  (∀ i, i < n → ¬Adj g i i) ∧
  (∀ i, i < n → ∀ j, Adj g i j → Adj g j i)

def NoThree (g n : Nat) : Prop :=
  ∀ i, i < n → ∀ j k, Adj g i j → Adj g j k → Adj g k i → False

def NoFour (g n : Nat) : Prop :=
  ∀ i, i < n → ∀ j k l, k ≠ i → j ≠ l →
    Adj g i j → Adj g j k → Adj g k l → Adj g l i → False

def HasFive (g n : Nat) : Prop :=
  ∃ a b c d e, a < n ∧ b < n ∧ c < n ∧ d < n ∧ e < n ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
    c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    Adj g a b ∧ Adj g b c ∧ Adj g c d ∧ Adj g d e ∧ Adj g e a

/-- All n rows describe a simple undirected graph. Since every
edge appears once at either end, the degree sum is twice its size. -/
def Witness (g n m : Nat) : Prop :=
  Simple g n ∧ degreeSum g n = 2*m ∧ NoThree g n ∧ NoFour g n ∧ HasFive g n

private theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl,rfl⟩

private theorem branch {a b : Bool} {x y : Nat}
    (h : Bool.rec (motive := fun _ => Bool) a b (Nat.beq x y) = true) :
    (x = y → b = true) ∧ (x ≠ y → a = true) := by
  cases e : Nat.beq x y with
  | false =>
    rw [e] at h
    exact ⟨fun hxy => False.elim (Nat.ne_of_beq_eq_false e hxy), fun _ => h⟩
  | true =>
    rw [e] at h
    exact ⟨fun _ => h, fun hxy => False.elim (hxy (Nat.eq_of_beq_eq_true e))⟩

private theorem negated {a : Bool} (h : (!a) = true) : a = false := by
  cases a
  · rfl
  · cases h

private theorem atIndex {f : Nat → Bool} {k : Nat} (h : allB f k = true)
    (i : Nat) (hi : i < k) : f i = true := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    have step : (f k && allB f k) = true := h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact ih (both step).2 hlt
    | inr he => exact he.symm ▸ (both step).1

private theorem rowOK {g n : Nat} {rs : List Nat} {k : Nat} (h : check g n rs k = true)
    {i : Nat} (hi : i < k) : ∃ r, ∀ p, p < deg g i → localOK g n r i p = true := by
  induction rs generalizing k with
  | nil =>
    have he : k = 0 := Nat.eq_of_beq_eq_true h
    exact False.elim (Nat.not_lt_zero i (he ▸ hi))
  | cons r rs ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero i hi)
    | succ k =>
      have step : (allB (localOK g n r k) (deg g k) && check g n rs k) = true := h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact ih (both step).2 hlt
      | inr he =>
        subst i
        exact ⟨r, atIndex (both step).1⟩

private structure Arc (g n r i j p : Nat) : Prop where
  bound : j < n
  diff : j ≠ i
  back : rev g i p < deg g j
  returns : hop g j (rev g i p) = i
  inverse : rev g j (rev g i p) = p
  direct : dest r j = i
  unique : ∀ u, u < deg g j → hop g j u = i → u = rev g i p
  via : ∀ k, Adj g j k → k ≠ i → dest r k = j

private theorem arcs {g n : Nat} {rs : List Nat} (h : check g n rs n = true)
    {i : Nat} (hi : i < n) : ∃ r, ∀ p, p < deg g i → Arc g n r i (hop g i p) p := by
  obtain ⟨r,hh⟩ := rowOK h hi
  refine ⟨r, fun p hp => ?_⟩
  have a := hh p hp
  unfold localOK at a
  obtain ⟨a1,a⟩ := both a
  obtain ⟨a2,a⟩ := both a
  obtain ⟨a3,a⟩ := both a
  obtain ⟨a4,a⟩ := both a
  obtain ⟨a5,a⟩ := both a
  obtain ⟨a6,a7⟩ := both a
  refine ⟨Nat.le_of_ble_eq_true a1, Nat.ne_of_beq_eq_false (negated a2),
    Nat.le_of_ble_eq_true a3, Nat.eq_of_beq_eq_true a4, Nat.eq_of_beq_eq_true a5,
    Nat.eq_of_beq_eq_true a6, ?_, ?_⟩
  · intro u hu e
    exact Nat.eq_of_beq_eq_true ((branch (atIndex a7 u hu)).1 e)
  rintro _ ⟨u,hu,rfl⟩ hne
  exact Nat.eq_of_beq_eq_true ((branch (atIndex a7 u hu)).2 hne)

private theorem simpleOK {g n : Nat} {rs : List Nat} (h : check g n rs n = true) :
    Simple g n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi p hp
    obtain ⟨_,f⟩ := arcs h hi
    exact (f p hp).bound
  · intro i hi p hp q hq e
    obtain ⟨_,f⟩ := arcs h hi
    have same : rev g i p = rev g i q := by
      exact (f q hq).unique _ (e ▸ (f p hp).back)
        ((congrArg (fun j => hop g j (rev g i p)) e.symm).trans (f p hp).returns)
    exact (f p hp).inverse.symm.trans ((congrArg (fun t => rev g (hop g i p) t) same).trans
      ((congrArg (fun j => rev g j (rev g i q)) e).trans (f q hq).inverse))
  · rintro i hi ⟨p,hp,e⟩
    obtain ⟨_,f⟩ := arcs h hi
    exact (f p hp).diff e
  · rintro i hi _ ⟨p,hp,rfl⟩
    obtain ⟨_,f⟩ := arcs h hi
    exact ⟨_,(f p hp).back,(f p hp).returns⟩

private theorem routeOK {g n : Nat} {rs : List Nat} (h : check g n rs n = true)
    {i : Nat} (hi : i < n) :
    ∃ r, ∀ j, Adj g i j → dest r j = i ∧ (∀ k, Adj g j k → k ≠ i → dest r k = j) := by
  obtain ⟨r,f⟩ := arcs h hi
  refine ⟨r, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨(f p hp).direct,(f p hp).via⟩

theorem certify {g n m : Nat} {rs : List Nat}
    (h : check g n rs n = true) (count : degreeSum g n = 2*m)
    (five : HasFive g n) : Witness g n m := by
  have s := simpleOK h
  have bound : ∀ i, i < n → ∀ j, Adj g i j → j < n := by
    rintro i hi _ ⟨p,hp,rfl⟩
    exact s.1 i hi p hp
  have loop := s.2.2.1
  have symm := s.2.2.2
  refine ⟨s,count,?_,?_,five⟩
  · intro i hi j k ij jk ki
    obtain ⟨r,f⟩ := routeOK h hi
    have hk := bound j (bound i hi j ij) k jk
    have ik := symm k hk i ki
    have ne : k ≠ i := fun e => loop i hi (e ▸ ik)
    have ji := ((f j ij).2 k jk ne).symm.trans (f k ik).1
    exact loop i hi (ji ▸ ij)
  · intro i hi j k l ki jl ij jk kl li
    obtain ⟨r,f⟩ := routeOK h hi
    have hk := bound j (bound i hi j ij) k jk
    have il := symm l (bound k hk l kl) i li
    exact jl (((f j ij).2 k jk ki).symm.trans ((f l il).2 k (symm k hk l kl) ki))

#print axioms certify
