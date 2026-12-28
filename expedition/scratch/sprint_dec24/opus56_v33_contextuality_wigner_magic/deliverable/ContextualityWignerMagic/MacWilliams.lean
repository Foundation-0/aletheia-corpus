import ContextualityWignerMagic.TriorthogonalCodes

/-!
# Acceptance probability of a parity check under independent noise

For a binary check matrix `H` with `m` rows and independent flips of probability `p`,
`2^m Pr[H e = 0] = Σ_c (1-2p)^{w(cᵀH)}`. This is the MacWilliams identity in the form needed for
distillation, proved for every rational `p`.
-/

namespace ContextualityWignerMagic

/-- Sum of a rational function over the Boolean cube. -/
def cubeSum : (n : Nat) → (Bits n → Rat) → Rat
  | 0, f => f (fun i => i.elim0)
  | n + 1, f => cubeSum n (fun x => f (bcons false x)) + cubeSum n (fun x => f (bcons true x))

theorem cubeSum_add : {n : Nat} → (f g : Bits n → Rat) →
    cubeSum n (fun x => f x + g x) = cubeSum n f + cubeSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [cubeSum, cubeSum_add]; grind

theorem cubeSum_mul : {n : Nat} → (c : Rat) → (f : Bits n → Rat) →
    cubeSum n (fun x => c * f x) = c * cubeSum n f
  | 0, _, _ => rfl
  | n + 1, c, f => by simp only [cubeSum, cubeSum_mul]; grind

theorem cubeSum_swap : {m n : Nat} → (f : Bits m → Bits n → Rat) →
    cubeSum m (fun x => cubeSum n (fun y => f x y))
      = cubeSum n (fun y => cubeSum m (fun x => f x y))
  | 0, _, _ => rfl
  | m + 1, n, f => by
    simp only [cubeSum, cubeSum_add]
    rw [cubeSum_swap (fun x y => f (bcons false x) y), cubeSum_swap (fun x y => f (bcons true x) y)]

/-- The character `(-1)^b`. -/
def chi (b : Bool) : Rat := if b then -1 else 1

theorem chi_xor (a b : Bool) : chi (a ^^ b) = chi a * chi b := by
  cases a <;> cases b <;> decide +kernel

/-- Probability of the error pattern `e` under independent flips with probability `p`. -/
def errProb (p : Rat) : {n : Nat} → Bits n → Rat
  | 0, _ => 1
  | _ + 1, e => (if e 0 then p else 1 - p) * errProb p (fun i => e i.succ)

/-- Boolean test for the zero vector. -/
def isZero : {n : Nat} → Bits n → Bool
  | 0, _ => true
  | _ + 1, v => !v 0 && isZero (fun i => v i.succ)

theorem isZero_iff : {n : Nat} → (v : Bits n) → (isZero v = true ↔ v = zeros n)
  | 0, v => ⟨fun _ => by funext i; exact i.elim0, fun _ => rfl⟩
  | n + 1, v => by
    simp only [isZero, Bool.and_eq_true, Bool.not_eq_true', isZero_iff (fun i => v i.succ)]
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      exact Fin.cases h0 (fun i => congrFun h1 i) i
    · intro h
      exact ⟨by rw [h]; rfl, by rw [h]; rfl⟩

theorem dot_bcons {n : Nat} (b : Bool) (c : Bits n) (s : Bits (n + 1)) :
    dot (bcons b c) s = ((b && s 0) ^^ dot c (fun i => s i.succ)) := rfl

private theorem char_step (a z : Bool) (m : Nat) :
    chi false * (if z = true then (2 : Rat) ^ m else 0) + chi a * (if z = true then 2 ^ m else 0)
      = if (!a && z) = true then 2 ^ (m + 1) else 0 := by
  cases a <;> cases z <;> simp [chi, Rat.pow_succ] <;> grind

private theorem noise_step (p : Rat) (a : Bool) (k : Nat) :
    (if false = true then p else 1 - p) * chi (a && false) * (1 - 2 * p) ^ k
      + (if true = true then p else 1 - p) * chi (a && true) * (1 - 2 * p) ^ k
      = (1 - 2 * p) ^ (a.toNat + k) := by
  cases a
  · simp [chi]; grind
  · have : (true).toNat + k = k + 1 := by simp [Nat.add_comm]
    rw [this, Rat.pow_succ]; simp [chi]; grind

/-- Character sum over the cube. -/
theorem char_sum : {m : Nat} → (s : Bits m) →
    cubeSum m (fun c => chi (dot c s)) = if isZero s then (2 : Rat) ^ m else 0
  | 0, _ => by simp [cubeSum, dot, xsum, isZero, chi]
  | m + 1, s => by
    have ih := char_sum (fun i => s i.succ)
    simp only [cubeSum, dot_bcons, chi_xor, cubeSum_mul, ih, isZero, Bool.false_and, Bool.true_and]
    exact char_step _ _ m

/-- Characteristic function of the noise. -/
theorem noise_char (p : Rat) : {n : Nat} → (t : Bits n) →
    cubeSum n (fun e => errProb p e * chi (dot t e)) = (1 - 2 * p) ^ wt t
  | 0, _ => by
    have : chi false = 1 := by decide +kernel
    simp [cubeSum, errProb, dot, xsum, wt, this]
  | n + 1, t => by
    have ih := noise_char p (fun i => t i.succ)
    have e : ∀ b (x : Bits n), errProb p (bcons b x) * chi (dot t (bcons b x))
        = ((if b then p else 1 - p) * chi (t 0 && b))
          * (errProb p x * chi (dot (fun i => t i.succ) x)) := by
      intro b x
      have h1 : dot t (bcons b x) = ((t 0 && b) ^^ dot (fun i => t i.succ) x) := rfl
      have h2 : errProb p (bcons b x) = (if b then p else 1 - p) * errProb p x := rfl
      rw [h1, h2, chi_xor]; grind
    simp only [cubeSum, e, cubeSum_mul, ih, wt]
    exact noise_step p (t 0) _

/-- Probability that the syndrome `H e` vanishes. -/
def acceptProb {m n : Nat} (H : BMat m n) (p : Rat) : Rat :=
  cubeSum n (fun e => if isZero (mulVec H e) then errProb p e else 0)

/-- MacWilliams identity for the acceptance probability. -/
theorem macwilliams {m n : Nat} (H : BMat m n) (p : Rat) :
    (2 : Rat) ^ m * acceptProb H p = cubeSum m (fun c => (1 - 2 * p) ^ wt (vecMul c H)) := by
  unfold acceptProb
  rw [← cubeSum_mul]
  have h1 : ∀ e : Bits n, (2 : Rat) ^ m * (if isZero (mulVec H e) then errProb p e else 0)
      = cubeSum m (fun c => errProb p e * chi (dot (vecMul c H) e)) := by
    intro e
    have : ∀ c, dot (vecMul c H) e = dot c (mulVec H e) := fun c => (dot_mulVec c H e).symm
    simp only [this]
    rw [cubeSum_mul, char_sum]
    split <;> grind
  simp only [h1]
  rw [cubeSum_swap]
  simp only [noise_char]

/-! ## Weight tables -/

/-- Table of `f` over the cube. -/
def wtTable : (m : Nat) → (Bits m → Nat) → List Nat
  | 0, f => [f (fun i => i.elim0)]
  | m + 1, f => wtTable m (fun c => f (bcons false c)) ++ wtTable m (fun c => f (bcons true c))

/-- `Σ θ^k` over a list of exponents. -/
def powSum (t : Rat) : List Nat → Rat
  | [] => 0
  | k :: l => t ^ k + powSum t l

theorem powSum_append (t : Rat) (l l' : List Nat) :
    powSum t (l ++ l') = powSum t l + powSum t l' := by
  induction l with
  | nil => simp only [List.nil_append, powSum]; grind
  | cons k l ih => simp only [List.cons_append, powSum, ih]; grind

theorem cubeSum_pow (t : Rat) : {m : Nat} → (f : Bits m → Nat) →
    cubeSum m (fun c => t ^ f c) = powSum t (wtTable m f)
  | 0, f => by simp only [cubeSum, wtTable, powSum]; grind
  | m + 1, f => by
    simp only [cubeSum, wtTable, powSum_append]
    rw [cubeSum_pow t (fun c => f (bcons false c)), cubeSum_pow t (fun c => f (bcons true c))]

end ContextualityWignerMagic
