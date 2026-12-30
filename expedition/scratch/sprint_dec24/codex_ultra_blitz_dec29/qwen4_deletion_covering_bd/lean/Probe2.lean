import Init

abbrev CyclicWord (p : Nat) := Fin p → Bool

def window {p : Nat} (w : CyclicWord p) (a : Fin p) (k : Nat) : Fin (k+1) → Bool :=
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  fun i => w ⟨(a.val + i.val) % p, Nat.mod_lt _ hp⟩

def delAt {k : Nat} (x : Fin (k+1) → Bool) (d : Fin (k+1)) : Fin k → Bool :=
  fun i =>
    if h : i.val < d.val then
      x ⟨i.val, Nat.lt_trans h d.isLt⟩
    else
      x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩

def CoversByDeletion (k : Nat) {p : Nat} (w : CyclicWord p) : Prop :=
  ∀ y : Fin k → Bool, ∃ (a : Fin p) (d : Fin (k+1)), delAt (window w a k) d = y

-- encode: Fin k → Bool → Nat  (LSB = index 0)
def encode {k : Nat} (f : Fin k → Bool) : Nat :=
  (List.finRange k).foldl (fun acc i => acc + (if f i then 2 ^ i.val else 0)) 0

-- decode: Nat → Fin k → Bool  (bit i of n)
def decode {k : Nat} (n : Nat) : Fin k → Bool :=
  fun i => (n >>> i.val) % 2 == 1

-- test encode/decode
#eval encode (fun i : Fin 3 => i.val == 0 || i.val == 2)  -- bits 0 and 2 set = 0b101 = 5
#eval decode (k := 3) 5 ⟨0, by decide⟩
#eval decode (k := 3) 5 ⟨1, by decide⟩
#eval decode (k := 3) 5 ⟨2, by decide⟩

-- encode_lt lemma test
example (f : Fin 3 → Bool) : encode f < 2^3 := by
  unfold encode
  decide

-- Test: can we decide a forall over Fin (2^k) with encode equality inside?
def allTargetsCovered (k p : Nat) (w : CyclicWord p) : Prop :=
  ∀ j : Fin (2^k), ∃ (a : Fin p) (d : Fin (k+1)), encode (delAt (window w a k) d) = j.val

instance (k p : Nat) (w : CyclicWord p) : Decidable (allTargetsCovered k p w) :=
  inferInstanceAs (Decidable (∀ j : Fin (2^k), ∃ (a : Fin p) (d : Fin (k+1)),
    encode (delAt (window w a k) d) = j.val))

-- small test word: p=2, w = "01" i.e. w 0 = false, w 1 = true
def w2 : CyclicWord 2 := fun i => i.val == 1

#eval encode (delAt (window w2 ⟨0, by decide⟩ 1) ⟨0, by decide⟩)
#eval encode (delAt (window w2 ⟨0, by decide⟩ 1) ⟨1, by decide⟩)
#eval encode (delAt (window w2 ⟨1, by decide⟩ 1) ⟨0, by decide⟩)
#eval encode (delAt (window w2 ⟨1, by decide⟩ 1) ⟨1, by decide⟩)

-- allTargetsCovered 1 2 w2 should be true (targets are 1-bit: 0 and 1)
example : allTargetsCovered 1 2 w2 := by
  unfold allTargetsCovered
  decide
