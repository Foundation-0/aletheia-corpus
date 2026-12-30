import Door29.GramCoefficients

/-!
# Compact lower bounds from entrywise tensor decompositions

The only field-specific input is `Extension`. The tensor laws are
deduced from both orders of the checked integer Gram coefficients.
-/

namespace Door25.Pencil
open Door25.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (sub_eq_zero_iff)

variable {K R : Type} [Field K] [Field R] {n m r : Nat}

attribute [local instance] Ring.intCast
def scalar (op : Law) (rev : Bool) (x : V K n) : Mat K n n :=
  fun a b => fsum (fun i => x i * (IntCast.intCast (basis op rev i a b) : K))

def tensor (op : Law) : Slice K n := scalar op false

theorem scalar_rev (op : Law) (x : V K n) :
    scalar op true x = transpose (tensor op x) := rfl

def quad (x : V K n) (M : Mat K n n) :=
  fsum (fun i => fsum (fun j => x i * (x j * M i j)))

theorem quad_symm (x : V K n) (M : Mat K n n) :
    quad x (fun i j => M i j + M j i) = quad x M + quad x M := by
  simp only [quad, left_distrib, fsum_add]
  rw [fsum_comm (fun i j => x i * (x j * M j i))]
  apply congrArg (fun z => _ + z)
  apply congrArg fsum
  funext i
  apply congrArg fsum
  funext j
  exact mul_left_comm _ _ _

theorem quad_eq [IsCharP K 0] (x : V K n) (M N : Mat K n n)
    (h : ∀ i j, M i j + M j i = N i j + N j i) : quad x M = quad x N := by
  have he : quad x M + quad x M = quad x N + quad x N := by
    rw [← quad_symm, ← quad_symm, funext (fun i => funext (h i))]
  have two : (1 : K) + 1 ≠ 0 := by
    rw [← ofNat_add 1 1, ofNat_eq_natCast]
    exact natCast_ne_zero (n := 2) (by decide)
  have half (a : K) : ((1 : K) + 1)⁻¹ * (a+a) = a := by
    have e : a+a = (1+1)*a := by rw [right_distrib, one_mul]
    rw [e, ← mul_assoc, inv_mul_cancel two, one_mul]
  exact (half _).symm.trans ((congrArg (fun z => ((1 : K)+1)⁻¹ * z) he).trans (half _))

theorem cast_sumZ (f : Fin n → Int) : (IntCast.intCast (sumZ f) : K) = fsum (fun i => (IntCast.intCast (f i) : K)) := by
  induction n with
  | zero => exact intCast_zero
  | succ n ih => simp only [sumZ, fsum, intCast_add, ih]

theorem unit_ident (i j : Fin n) : (IntCast.intCast (unit i j) : K) = ident i j := by
  by_cases h : i = j
  · subst i; simp only [unit, ident, ite_true, intCast_one]
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp only [unit, ident, h, hn, ite_false, intCast_zero]

theorem quad_gram (op : Law) (rev : Bool) (x : V K n) (a b : Fin n) :
    mm (transpose (scalar op rev x)) (scalar op rev x) a b =
    quad x (fun i j => (IntCast.intCast (gramCoeff op rev i j a b) : K)) := by
  let B := fun i k j : Fin n => (IntCast.intCast (basis op rev i k j) : K)
  calc
    _ = fsum (fun k => fsum (fun i => fsum (fun j =>
        x i * B i k a * (x j * B j k b)))) := by
      simp only [mm, transpose, scalar, B, ← fsum_mul_right]
      simp only [← fsum_mul_left]
    _ = _ := by
      rw [fsum_comm (fun k i => fsum (fun j => x i * B i k a * (x j * B j k b)))]
      unfold quad
      apply congrArg fsum
      funext i
      rw [fsum_comm (fun k j => x i * B i k a * (x j * B j k b))]
      simp only [gramCoeff, cast_sumZ, intCast_mul, ← fsum_mul_left, B]
      apply congrArg fsum
      funext j
      apply congrArg fsum
      funext k
      simp only [mul_assoc, mul_left_comm]

theorem quad_rhs (c : Int) (x : V K n) (a b : Fin n) :
    quad x (fun i j => (IntCast.intCast (rhs c i j a b) : K)) =
    gram (IntCast.intCast c) x a b := by
  have hsingle (i : Fin n) : fsum (fun j => x j * ident i j) = x i := by
    simp only [mul_comm _ (ident _ _), fsum_ident]
  have h1 (i j : Fin n) : x i * (x j * (ident i j * (ident a b : K))) =
      x i * (x j * ident i j) * ident a b := by simp only [mul_assoc]
  have h2 (i j : Fin n) : x i * (x j * (IntCast.intCast c * ident a i * ident b j)) =
      IntCast.intCast c * (x i * ident a i) * (x j * ident b j) := by
    simp only [mul_assoc, mul_left_comm]
  simp only [quad, rhs, intCast_sub, intCast_mul, unit_ident]
  simp only [sub_eq_add_neg, left_distrib,
    mul_neg, fsum_add, fsum_neg, h1, h2]
  simp only [fsum_mul_right, fsum_mul_left, hsingle, gram, norm, sub_eq_add_neg]

theorem gram_eq [IsCharP K 0] {op : Law} {c : Int} (h : Verified op c n)
    (rev : Bool) (x : V K n) :
    mm (transpose (scalar op rev x)) (scalar op rev x) = gram (IntCast.intCast c) x := by
  funext a b
  rw [quad_gram, ← quad_rhs c x a b]
  apply quad_eq
  intro i j
  rw [← intCast_add, ← intCast_add, h rev i j a b]

theorem verified_laws [IsCharP K 0] {op : Law} {c : Int} (h : Verified op c n) :
    Laws (K := K) (n := n) (tensor op) (IntCast.intCast c) :=
  fun x => ⟨gram_eq h false x, gram_eq h true x⟩

theorem compact_laws [IsCharP K 0] : Laws (K := K) (n := 8) (tensor compact) 0 := by
  simpa only [intCast_zero] using verified_laws (K := K) compact_coeff

theorem fano_laws [IsCharP K 0] : Laws (K := K) (n := 7) (tensor fano) 1 := by
  simpa only [intCast_one] using verified_laws (K := K) fano_coeff

theorem cast_one (E : Extension R K n) : E.cast 1 = 1 := by
  have h : E.cast 1 ≠ 0 := fun hz => zero_ne_one (E.faithful _ hz).symm
  have t := E.mul 1 1
  rw [mul_one] at t
  have e := congrArg (fun z => (E.cast 1)⁻¹ * z) t
  simp only [← mul_assoc, inv_mul_cancel h, one_mul] at e
  exact e.symm

theorem cast_neg (E : Extension R K n) (x : R) : E.cast (-x) = -E.cast x := by
  rw [← AddCommGroup.add_right_inj (E.cast x), ← E.add, AddCommGroup.add_neg_cancel,
    E.zero, AddCommGroup.add_neg_cancel]

theorem cast_integral (E : Extension R K n) (d : Int) :
    E.cast (IntCast.intCast d) = IntCast.intCast d := by
  have pos (a : Nat) : E.cast (IntCast.intCast (Int.ofNat a)) = IntCast.intCast (Int.ofNat a) := by
    induction a with
    | zero => exact (congrArg E.cast intCast_zero).trans (E.zero.trans intCast_zero.symm)
    | succ a ih =>
      have ha : Int.ofNat (a+1) = Int.ofNat a + 1 := rfl
      simp only [ha, intCast_add, E.add, ih, intCast_one, cast_one]
  cases d with
  | ofNat a => exact pos a
  | negSucc a =>
    have ha : Int.negSucc a = -Int.ofNat (a+1) := rfl
    simp only [ha, intCast_neg, cast_neg, pos]

/-- The first factor A has terms as rows. U stores output columns and W
stores right forms. Here all coefficients lie in the base field. -/
def Decomposes (op : Law) (A : Mat R r n) (U : Mat R n r) (W : Mat R r n) : Prop :=
  ∀ i a b : Fin n, IntCast.intCast (op (unit i) (unit b) a) =
    fsum (fun s => U a s * A s i * W s b)

theorem extend_algorithm (E : Extension R K n) {op : Law}
    {A : Mat R r n} {U : Mat R n r} {W : Mat R r n} (h : Decomposes op A U W) :
    RealAlgorithm E (tensor op) A (fun i => liftV E (U i)) (liftM E W) := by
  intro x
  funext a b
  have he (i : Fin n) : IntCast.intCast (basis op false i a b) =
      fsum (fun s => E.cast (U a s) * E.cast (A s i) * E.cast (W s b)) := by
    have e := congrArg E.cast (h i a b)
    rw [cast_integral, lift_sum] at e
    exact e.trans (congrArg fsum (funext fun s => by simp only [liftV, E.mul]))
  simp only [tensor, scalar, he, ← fsum_mul_left, mm, scaled, mv, liftM, liftV,
    ← fsum_mul_right]
  rw [fsum_comm (fun i s => x i * (E.cast (U a s) * E.cast (A s i) * E.cast (W s b)))]
  apply congrArg fsum
  funext s
  apply congrArg fsum
  funext i
  simp only [mul_assoc, mul_comm]

theorem compact_rank_ge_18 [IsCharP K 0] (E : Extension R K 8)
    {A : Mat R r 8} {U : Mat R 8 r} {W : Mat R r 8}
    (h : Decomposes compact A U W) : 18 ≤ r :=
  compact_lower E compact_laws (extend_algorithm E h)

theorem fano_rank_ge_15 [IsCharP K 0] (E : Extension R K 7)
    {A : Mat R r 7} {U : Mat R 7 r} {W : Mat R r 7}
    (h : Decomposes fano A U W) : 15 ≤ r :=
  fano_lower E fano_laws (extend_algorithm E h)

end Door25.Pencil
