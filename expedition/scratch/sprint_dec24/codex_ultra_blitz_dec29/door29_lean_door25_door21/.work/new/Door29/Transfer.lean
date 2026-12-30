import Door29.Covariant
import Door29.Scalar
import Door29.Chain

/-! # From the alternating denominator to polynomial coefficients

Substitute a linear combination of translations for each coordinate.
For the root r this gives the sum of (r,a) X(2a) over all signed roots a.
Pairing terms across the reflection in r factors twice this sum as
(X(r) - X(-r)) times a multiplier whose qth power is the scalar 4h.
This argument works in the group ring even though that ring has zero divisors.
-/
namespace Door21.Torus.Transfer
open Lean.Grind Semiring CommSemiring Ring
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (neg_zero neg_neg neg_add)
open Weyl (r_plus r_neg dt_plus dt_basis dt_smul_basis)
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] {n q : Nat}

structure Char (n q : Nat) (R : Type) [CommRing R] where
  X : V n → R
  unit : X (zeroV n) = 1
  add : ∀ v w, X (plus v w) = X v * X w
  pow : ∀ v, X v ^ q = 1

variable (B : Algebra n q R)
theorem powers (v : V n) (j : Nat) : B.X v ^ j = B.X (smul j v) := by
  induction j with
  | zero =>
    rw [pow_zero,show smul (↑(0:Nat)) v = zeroV n by funext i; simp [smul,zeroV],B.unit]
  | succ j ih =>
    rw [pow_succ,ih,← B.add]
    congr 1
    funext i
    simp [plus,smul,Int.add_mul]

def original : Char n q R := ⟨B.X,B.unit,B.add, fun v => (powers B v q).trans (B.period v)⟩

def twist (X : Char n q R) (A : Fin n → V n) (i : Fin n) : Char n q R where
  X a := X.X (refl A i a)
  unit := by rw [Weyl.r_zero,X.unit]
  add a b := by rw [r_plus,X.add]
  pow a := X.pow _

theorem pow_zero' (hp : Prime q) : (0:R)^q = 0 := by
  have := hp.1
  rw [← Nat.sub_add_cancel (show 1 ≤ q by omega),pow_succ,mul_zero]

theorem pow_neg (B : Algebra n q R) (hp : Prime q) (x : R) : (-x)^q = -(x^q) := by
  have h := B.frob (-x) x
  rw [neg_add_cancel,pow_zero' hp] at h
  calc
    _ = (-x)^q + (x^q + -(x^q)) := by rw [add_comm (x^q),neg_add_cancel,add_zero]
    _ = _ := by rw [← add_assoc,← h,zero_add]

theorem pow_int (B : Algebra n q R) (hp : Prime q) (c : Int) :
    (Int.cast c : R)^q = Int.cast c := by
  have hn (j : Nat) : (Nat.cast j : R)^q = Nat.cast j := by
    induction j with
    | zero => rw [natCast_zero,pow_zero' hp]
    | succ j ih => rw [natCast_succ,B.frob,ih,one_pow]
  cases c with
  | ofNat j => rw [show Int.ofNat j = (j:Int) from rfl,intCast_natCast,hn]
  | negSucc j =>
    rw [show Int.negSucc j = -((j+1:Nat):Int) from rfl,intCast_neg,pow_neg B hp,
      intCast_natCast,hn]

theorem telescope_nat (B : Algebra n q R) (hp : Prime q) (X : Char n q R) (r : V n)
    (k : Nat) (a b : V n) (he : ∀ i, a i = b i + 2*(k:Int)*r i) :
    ∃ u : R, X.X a - X.X b = u * (X.X r - X.X (neg r)) ∧ u^q = Nat.cast k := by
  induction k generalizing a with
  | zero =>
    have h : a = b := by funext i; simpa using he i
    refine ⟨0,?_,?_⟩
    · rw [h,sub_eq_add_neg,add_comm,neg_add_cancel,zero_mul]
    · rw [pow_zero' hp,natCast_zero]
  | succ k ih =>
    let y := plus a (neg r)
    let z := plus y (neg r)
    have h : plus y r = a := by funext i; simp only [y,plus,neg]; omega
    obtain ⟨u,hu,hu'⟩ := ih z (by
      intro i
      simp only [z,y,plus,neg,he,Int.natCast_succ,Int.mul_add,Int.add_mul,Int.mul_one]
      omega)
    refine ⟨X.X y + u,?_,?_⟩
    · rw [right_distrib,← hu,sub_eq_add_neg (X.X r),left_distrib,mul_neg,← X.add,h,
        ← X.add,sub_eq_add_neg,sub_eq_add_neg,add_assoc,← add_assoc (-X.X z),
        neg_add_cancel,zero_add]
    · rw [B.frob,X.pow,hu',natCast_succ,add_comm]

theorem telescope (B : Algebra n q R) (hp : Prime q) (X : Char n q R) (r : V n)
    (c : Int) (a b : V n) (he : ∀ i, a i = b i + 2*c*r i) :
    ∃ u : R, X.X a - X.X b = u * (X.X r - X.X (neg r)) ∧ u^q = Int.cast c := by
  cases c with
  | ofNat k =>
    rw [show Int.ofNat k = (k:Int) from rfl,intCast_natCast]
    exact telescope_nat B hp X r k a b he
  | negSucc k =>
    rw [show Int.negSucc k = -((k+1:Nat):Int) from rfl] at *
    obtain ⟨u,hu,hu'⟩ := telescope_nat B hp X r (k+1) b a (by
      intro i
      rw [he,Int.mul_neg,Int.neg_mul]
      omega)
    refine ⟨-u,?_,?_⟩
    · rw [neg_mul,← hu,sub_eq_add_neg,sub_eq_add_neg,neg_add,neg_neg,add_comm]
    · rw [pow_neg B hp,hu',intCast_neg,intCast_natCast]

variable {A : Fin n → V n} {S : List (V n)}

theorem combine_terms (B : Algebra n q R) (hp : Prime q) (X : Char n q R)
    (hd : ∀ i, A i i = 2) (i : Fin n) (S : List (V n)) :
    ∃ u : R,
      coord A S X.X i + coord A (S.map (refl A i)) X.X i =
        u * (X.X (basis i) - X.X (neg (basis i))) ∧
      u^q = Int.cast ((S.map fun v => dot (A i) v * dot (A i) v).sum) := by
  induction S with
  | nil =>
    refine ⟨0,?_,?_⟩
    · simp [coord,zero_mul,add_zero]
    · rw [pow_zero' hp,List.map_nil,List.sum_nil,intCast_zero]
  | cons a S ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    let c := dot (A i) a
    let y := refl A i a
    obtain ⟨v,hv,hv'⟩ := telescope B hp X (basis i) c (plus a a) (plus y y) (by
      intro j
      simp only [y,refl,plus,smul,Int.neg_mul,c,Int.mul_assoc]
      omega)
    have hneg : dot (A i) y = -c := by
      rw [show y = refl A i a from rfl,refl,dt_plus,dt_smul_basis,hd]
      unfold c
      omega
    refine ⟨Int.cast c * v + u,?_,?_⟩
    · rw [right_distrib,← hu,mul_assoc,← hv,sub_eq_add_neg,left_distrib,mul_neg]
      rw [List.map_cons]
      change Int.cast c * X.X (plus a a) + coord A S X.X i +
        (Int.cast (dot (A i) y) * X.X (plus y y) + coord A (S.map (refl A i)) X.X i) = _
      rw [hneg,intCast_neg,neg_mul,add_assoc,add_left_comm (coord A S X.X i),← add_assoc]
    · rw [B.frob,mul_pow,pow_int B hp,hv',hu',List.map_cons,List.sum_cons,
        intCast_add,intCast_mul]

theorem factor (B : Algebra n q R) (hp : Prime q) {c : Nat}
    (hd : ∀ i, A i i = 2) (hs : ∀ i j, A i j = A j i)
    (he : ∀ i, (S.map (refl A i)).Perm S)
    (hc : ∀ i, ((S.map fun v => dot (A i) v * dot (A i) v).sum) = (c:Int))
    {r : V n} {j : Fin n} (hr : Orbit (refl A) (basis j) r) (X : Char n q R) :
    ∃ u : R, F A S X.X r + F A S X.X r = u * (X.X r - X.X (neg r)) ∧
      u ^ q = Nat.cast c := by
  induction hr generalizing X with
  | start =>
    obtain ⟨u,hu,hv⟩ := combine_terms B hp X hd j S
    have e : coord A (S.map (refl A j)) X.X j = coord A S X.X j :=
      sum_perm (he j) _
    rw [e] at hu
    rw [hc,intCast_natCast] at hv
    rw [F_basis]
    exact ⟨u,hu,hv⟩
  | step i _ ih =>
    rw [F_refl hd hs i (he i),← r_neg]
    exact ih (twist X A i)

theorem coord_pow (B : Algebra n q R) (hp : Prime q) (X : Char n q R)
    (A : Fin n → V n) (i : Fin n) (S : List (V n)) :
    (coord A S X.X i)^q = Int.cast ((S.map fun v => dot (A i) v).sum) := by
  induction S with
  | nil => simp [coord,pow_zero' hp,intCast_zero]
  | cons a S ih =>
    change (Int.cast (dot (A i) a) * X.X (plus a a) + coord A S X.X i)^q = _
    rw [B.frob,mul_pow,pow_int B hp,X.pow,mul_one,ih,List.map_cons,List.sum_cons,intCast_add]

theorem nilpotent (B : Algebra n q R) (hp : Prime q) (X : Char n q R)
    (A : Fin n → V n) (P : List (V n)) (i : Fin n) :
    (coord A (P ++ P.map neg) X.X i)^q = 0 := by
  have negsum (L : List (V n)) : ((L.map neg).map (dot (A i))).sum =
      -(L.map (dot (A i))).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,
        List.sum_cons,Weyl.dt_neg,ih,Int.neg_add]
  rw [coord_pow B hp,List.map_append,List.sum_append,negsum,Int.add_right_neg,intCast_zero]

theorem replace_factors [IsCharP R q] (hp : Prime q) {c : Nat} (hc : ¬ q ∣ c)
    {α : Type} (f g : α → R) (L : List α)
    (h : ∀ r ∈ L, ∃ u : R, f r + f r = u * g r ∧ u^q = Nat.cast c)
    (z : R) (hz : (L.map f).prod * z = 0) : (L.map g).prod * z = 0 := by
  induction L generalizing z with
  | nil => exact hz
  | cons r L ih =>
    obtain ⟨u,hu,hpow⟩ := h r (by simp)
    rw [List.map_cons,List.prod_cons,mul_assoc] at hz ⊢
    have h' : (f r + f r) * ((L.map f).prod * z) = 0 := by
      rw [right_distrib,hz,add_zero]
    rw [hu,mul_assoc] at h'
    have h'' := scalar_ann hp hc hpow h'
    rw [mul_left_comm] at h'' ⊢
    exact ih (fun a ha => h a (List.mem_cons.mpr (.inr ha))) _ h''

theorem prod_append (a b : List R) : (a ++ b).prod = a.prod * b.prod := by
  induction a with
  | nil => rw [List.nil_append,List.prod_nil,one_mul]
  | cons x a ih => rw [List.cons_append,List.prod_cons,List.prod_cons,ih,mul_assoc]

theorem survives [IsCharP R q] (B : Algebra n q R) (hp : Prime q) {c : Nat}
    (hnd : ¬ q ∣ c) (hd : ∀ i, A i i = 2) (hs : ∀ i j, A i j = A j i)
    (he : ∀ i, (S.map (refl A i)).Perm S)
    (hc : ∀ i, ((S.map fun v => dot (A i) v * dot (A i) v).sum) = (c:Int))
    (rs : List (List Nat))
    (hr : ∀ r ∈ rs.map (parse n), ∃ j, Orbit (refl A) (basis j) r)
    (hne : (((rs.map (parse n)).map fun r => B.X r - B.X (neg r)).prod)^2 ≠ 0) :
    ((rs ++ rs).map (linear (coord A S B.X))).prod ≠ 0 := by
  intro hz
  let f := F A S B.X
  let g := fun r => B.X r - B.X (neg r)
  let P := rs.map (parse n)
  have ht (r) (hr' : r ∈ P) : ∃ u : R, f r + f r = u * g r ∧ u^q = Nat.cast c := by
    obtain ⟨j,hj⟩ := hr r hr'
    exact factor B hp hd hs he hc hj (original B)
  have hh : (P.map f).prod = (rs.map (linear (coord A S B.X))).prod := by
    rw [show P = rs.map (parse n) from rfl,List.map_map]
    rfl
  rw [List.map_append,prod_append,← hh] at hz
  have h₁ := replace_factors hp hnd f g P ht _ hz
  rw [mul_comm] at h₁
  have h₂ := replace_factors hp hnd f g P ht _ h₁
  rw [pow_two] at hne
  exact hne h₂

end Door21.Torus.Transfer
