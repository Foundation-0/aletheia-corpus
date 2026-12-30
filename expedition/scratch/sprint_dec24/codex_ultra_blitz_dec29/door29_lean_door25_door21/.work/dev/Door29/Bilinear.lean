import Door29.Tensors

/-!
# From tensor entries to identities on arbitrary integral inputs

The sum over the product list uses one multiplication of independent input
forms per term. First commute the two input sums past the product list.
Then expand the three multiplication laws in the standard basis.
-/

namespace Door25

def pairing : Nat → Vec → Vec → Int
  | 0, _, _ => 0
  | n+1, a, x => pairing n a x + a n * x n

def contract (n : Nat) (M : Nat → Vec) (x y : Vec) : Int :=
  pairing n (fun i => pairing n (M i) y) x

/-- The algorithm uses one product of input-dependent linear forms per term. -/
def evaluate (l : List Term) (D : Int) (n : Nat) (x y : Vec) (k : Nat) : Int :=
  (l.map fun t =>
    D / t.d * pairing n (coord t.u) x * pairing n (coord t.v) y * coord t.w k).sum

theorem pairing_add (n : Nat) (a b x : Vec) :
    pairing n (fun i => a i + b i) x = pairing n a x + pairing n b x := by
  induction n with
  | zero => simp [pairing]
  | succ n ih => simp only [pairing, ih, Int.add_mul]; omega

theorem pairing_scale (n : Nat) (s : Int) (a x : Vec) :
    pairing n (fun i => s * a i) x = s * pairing n a x := by
  induction n with
  | zero => simp [pairing]
  | succ n ih => simp only [pairing, ih, Int.mul_add, Int.mul_assoc]

theorem pairing_congr (n : Nat) {a b : Vec} (h : ∀ i : Fin n, a i = b i) (x : Vec) :
    pairing n a x = pairing n b x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlast : a n = b n := h ⟨n, Nat.lt_succ_self n⟩
    rw [pairing, pairing, hlast, ih (fun i => h (Fin.castSucc i))]

theorem pairing_zero (n : Nat) (x : Vec) : pairing n (fun _ => 0) x = 0 := by
  induction n <;> simp_all [pairing]

theorem contract_term (n : Nat) (t : Term) (D : Int) (x y : Vec) (k : Nat) :
    contract n (fun i j => D / t.d * coord t.u i * coord t.v j * coord t.w k) x y =
    D / t.d * pairing n (coord t.u) x * pairing n (coord t.v) y * coord t.w k := by
  unfold contract
  simp only [Int.mul_right_comm (_ * _) (coord t.v _) (coord t.w _), pairing_scale]
  simp only [Int.mul_right_comm (_ * _) (coord t.u _) _, Int.mul_right_comm (D / t.d)
    (coord t.u _) _, pairing_scale]
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem contract_entry (l : List Term) (D : Int) (n : Nat) (x y : Vec) (k : Nat) :
    contract n (fun i j => entry l D i j k) x y = evaluate l D n x y k := by
  induction l with
  | nil => simp [contract, entry, evaluate, pairing_zero]
  | cons t l ih =>
    have h := contract_term n t D x y k
    simp only [contract, entry, evaluate, List.map_cons, List.sum_cons, pairing_add] at *
    rw [h, ih]

abbrev Expands (n : Nat) (op : Vec → Vec → Vec) : Prop :=
  ∀ (x y : Vec) (k : Fin n), contract n (fun i j => op (unit i) (unit j) k) x y = op x y k

abbrev BilinearIdentity (l : List Term) (D : Int) (n : Nat) (op : Vec → Vec → Vec) : Prop :=
  ∀ (x y : Vec) (k : Fin n), evaluate l D n x y k = D * op x y k

theorem derive_identity {l : List Term} {D : Int} {n : Nat} {op : Vec → Vec → Vec}
    (he : Entrywise l D n op) (hm : Expands n op) : BilinearIdentity l D n op := by
  intro x y k
  rw [← contract_entry, ← hm]
  simp only [contract, ← pairing_scale]
  exact pairing_congr n (fun i => pairing_congr n (fun j => he i j k) y) x

section Expansions
set_option maxHeartbeats 5000000

theorem zorn_expands : Expands 8 zorn := by
  rintro x y ⟨k,hk⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [contract, pairing, zorn, unit, dot3, cross3, Int.neg_mul, Int.mul_neg, Int.mul_comm] <;> omega

theorem compact_expands : Expands 8 compact := by
  rintro x y ⟨k,hk⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [contract, pairing, compact, doubled, second4, hamilton, bar, unit,
      Int.neg_mul, Int.mul_neg, Int.mul_comm] <;> omega

theorem fano_expands : Expands 7 fano := by
  rintro x y ⟨k,hk⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [contract, pairing, fano, line, unit, Int.neg_mul, Int.mul_neg, Int.mul_comm] <;> omega

end Expansions

theorem z21_identity : BilinearIdentity Z21 1 8 zorn := derive_identity z21_exact zorn_expands
theorem f20_identity : BilinearIdentity F20 24 7 fano := derive_identity f20_exact fano_expands
theorem f21_identity : BilinearIdentity F21T 1 7 fano := derive_identity f21_exact fano_expands
theorem o24_identity : BilinearIdentity O24 24 8 compact := derive_identity o24_exact compact_expands
theorem o28_identity : BilinearIdentity O28T 1 8 compact := derive_identity o28_exact compact_expands

end Door25
