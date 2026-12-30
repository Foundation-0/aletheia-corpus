# Door 21 · Pure Init blueprint for Lean 4.33.1

**[DESIGN ONLY]** No Lean process, compiler, Lake invocation or type check was used here. These are proposed definitions and target signatures. Replace each signature below by a proved declaration with the same type. The geometry is outside the kernel target. The numerical proof for large exceptional groups needs a certificate checker in addition to the small arithmetic core.

## 1. Modules and target

Use a single namespace Door21. The base file should use only Init. Later modules import earlier local modules. Avoid Mathlib, opaque imported numerical results, native_decide and foreign evaluation. Use Nat for magnitudes and degrees, Int for signed coefficients. Define primality locally by the prime-divisor property. This avoids a dependency on an external prime API.

~~~lean
import Init
namespace Door21

inductive Family where
  | A | B | C | D | G | F | E
  deriving DecidableEq, Repr

structure TypeId where
  fam : Family
  n : Nat
  deriving DecidableEq, Repr

def Valid (g : TypeId) : Prop :=
  match g.fam with
  | .A => 1 ≤ g.n
  | .B | .C => 2 ≤ g.n
  | .D => 4 ≤ g.n
  | .G => g.n = 2
  | .F => g.n = 4
  | .E => g.n = 6 ∨ g.n = 7 ∨ g.n = 8

def h (g : TypeId) : Nat :=
  match g.fam with
  | .A => g.n + 1
  | .B | .C => 2 * g.n
  | .D => 2 * g.n - 2
  | .G => 6
  | .F => 12
  | .E => if g.n = 6 then 12 else if g.n = 7 then 18 else 30

def hv (g : TypeId) : Nat :=
  match g.fam with
  | .B => 2 * g.n - 1
  | .C => g.n + 1
  | .G => 4
  | .F => 9
  | _ => h g

def dual (g : TypeId) : TypeId :=
  match g.fam with
  | .B => ⟨.C, g.n⟩
  | .C => ⟨.B, g.n⟩
  | _ => g

def degree (g : TypeId) := g.n * h g

def Prime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def prodN (l : List Nat) := l.foldr Nat.mul 1
def gcds (l : List Nat) := l.foldr Nat.gcd 0
def prodI (l : List Int) := l.foldr Int.mul 1
def sumI (l : List Int) := l.foldr Int.add 0
def wt (a : List Nat) := a.foldr Nat.add 0
def afac (a : List Nat) := prodN (a.map fac)

def exps (g : TypeId) : List Nat :=
  match g.fam with
  | .A => (List.range g.n).map (fun j => j + 1)
  | .B | .C => (List.range g.n).map (fun j => 2*j + 1)
  | .D => (g.n - 1) :: (List.range (g.n - 1)).map (fun j => 2*j + 1)
  | .G => [1,5]
  | .F => [1,5,7,11]
  | .E => if g.n = 6 then [1,4,5,7,8,11]
          else if g.n = 7 then [1,5,7,9,11,13,17]
          else [1,7,11,13,17,19,23,29]

def heightProd (g : TypeId) := afac (exps g)
def fixed (g : TypeId) :=
  fac (degree g) * 2^(degree g) * (heightProd g)^2

def comps : Nat → Nat → List (List Nat)
  | 0, s => if s = 0 then [[]] else []
  | r+1, s => (List.range (s+1)).flatMap fun i =>
      (comps r (s-i)).map (List.cons i)

def vpAux (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => if x % q = 0 then vpAux q k (x / q) + 1 else 0
def vp (q x : Nat) := vpAux q x x
def ExactAt (q k x : Nat) : Prop := q^k ∣ x ∧ ¬ q^(k+1) ∣ x
~~~

The valuation function is a specification on positive inputs. For large values use ExactAt with a short divisibility certificate. Never normalize vp with a factorial-sized fuel in a kernel computation. Use the gcd divisibility property for zero entries.

Prove in Arithmetic, in this order.

~~~lean
theorem dvd_gcds_iff (b : Nat) (l : List Nat) :
    b ∣ gcds l ↔ ∀ x ∈ l, b ∣ x
theorem mem_comps (r s : Nat) (a : List Nat) :
    a ∈ comps r s ↔ a.length = r ∧ wt a = s
theorem prime_fac_iff {q : Nat} (hp : Prime q) (s : Nat) :
    q ∣ fac s ↔ q ≤ s
theorem forced (a : List Nat) (k : Nat) (hn : 0 < a.length)
    (hw : wt a = a.length * k) : fac k ∣ afac a
theorem exact_vp {q x : Nat} (hq : Prime q) (hx : 0 < x) :
    ExactAt q (vp q x) x
~~~

For prime_fac_iff first derive that a prime cannot divide 1 and a prime dividing a positive number is at most that number. For forced prove by list induction that if all entries are strictly smaller than k then the weight of a nonempty list is strictly smaller than its length times k. The endpoint k = 0 follows directly. For dvd_gcds_iff use Nat.gcd_dvd_left, Nat.gcd_dvd_right and Nat.dvd_gcd, with empty gcd zero.

## 2. Root lists and the actual mixed integer

Use simple coroot coordinates as the integral basis. The rows of Cartan are coroots paired against simple roots. Implement this exact finite specification in RootData.

~~~lean
abbrev Vec := List Int
abbrev Mat := List Vec
def dot (a b : Vec) := sumI (List.zipWith Int.mul a b)
def mv (a : Mat) (x : Vec) := a.map (fun row => dot row x)
def unit (r i : Nat) : Vec :=
  (List.range r).map (fun j => if i = j then 1 else 0)
def atI (v : Vec) (i : Nat) := (v[i]?).getD 0
def refl (a : Mat) (x : Vec) (i : Nat) : Vec :=
  (List.range x.length).map fun j =>
    atI x j - (if j = i then dot ((a[i]?).getD []) x else 0)
def close (a : Mat) : Nat → List Vec → List Vec
  | 0, xs => xs
  | k+1, xs =>
    let ys := xs ++ xs.flatMap (fun x =>
      (List.range a.length).map (refl a x))
    close a k (ys.foldl (fun acc y =>
      if y ∈ acc then acc else y :: acc) ([] : List Vec))
~~~

Implement cartan : TypeId → Mat by nested List.range on the rank with diagonal 2 and symmetric single edges of value −1. In zero-based indices use the chain for A, B, C, G, F. For D replace the last edge by (n−3,n−1). For E use (0,2),(1,3) and (j,j+1) for j from 2 through n−2. Override the entries (n−1,n−2) for B, (n−2,n−1) for C, (2,1) for F by −2 and (0,1) for G by −3.

Define pos : TypeId → List Vec. For the five exceptional cases use close on the simple basis with degree g steps and keep nonnegative roots. A breadth-first closure with a checked final fixed point is faster. For the unbounded families use direct lists, with empty intervals allowed. Write I(i,j) for the simple-coordinate indicator of the half-open interval [i,j), and u for unit.

* A uses I(i,j) for i < j ≤ n.
* B, C, D all include I(i,j) for i < j < n. B adds I(i,n) and I(i,n)+I(j,n) for the singles and pairs.
* C adds 2I(i,n−1)+u(n−1) and I(i,n−1)+I(j,n−1)+u(n−1).
* D adds I(i,n−1)+I(j,n−1)+u(n−1)−u(n−2) for j < n−1. For j = n−1 use I(i,n−2)+u(n−1).

All indices start at zero. Prove that the lists pair with the Euclidean simple coroots as in the report and that twice their length equals degree. Prove coordinate lengths before using any padded index. Increasing indices and the plus or minus choice give uniqueness. For each exceptional list check both signs, no duplicates, inclusion of the simples, closure and a parent reflection path for every nonsimple root. This avoids a general classification formalization.

~~~lean
def factors (g : TypeId) : List Vec :=
  let p := (pos g).map (mv (cartan g))
  p ++ p
def decAt (a : List Nat) (i : Nat) :=
  (List.range a.length).map fun j =>
    ((a[j]?).getD 0) - (if i = j then 1 else 0)
def coeff : List Vec → List Nat → Int
  | [], a => if wt a = 0 then 1 else 0
  | b :: bs, a =>
    sumI ((List.range a.length).map fun i =>
      if ((a[i]?).getD 0) = 0 then 0
      else atI b i * coeff bs (decAt a i))
def entry (g : TypeId) (a : List Nat) :=
  (coeff (factors g) a).natAbs * afac a
def mixed (g : TypeId) :=
  gcds ((comps g.n (degree g)).map (entry g))
def onL (g : TypeId) (x : Vec) : Prop := x.length = g.n
def Dominant (g : TypeId) (x : Vec) : Prop :=
  onL g x ∧ ∀ i < g.n, 0 ≤ dot x ((cartan g).map (fun r => atI r i))
def Good (g : TypeId) (w : List Vec) : Prop :=
  w.length = degree g ∧ ∀ x ∈ w, Dominant g x
def polar (g : TypeId) (w : List Vec) : Int :=
  coeff ((factors g).map (fun b => w.map (dot b)))
    (List.replicate w.length 1)
def repeatedValue (g : TypeId) (x : Vec) :=
  (polar g (List.replicate (degree g) x)).natAbs

theorem content_iff (g : TypeId) (hg : Valid g) (d : Nat) :
    d ∣ mixed g ↔ ∀ w, Good g w → d ∣ (polar g w).natAbs
theorem height_forced (g : TypeId) (hg : Valid g) :
    fac (h g) ∣ mixed g
theorem valuation_test (g : TypeId) (hg : Valid g) (q k : Nat) :
    q^k ∣ mixed g ↔
    ∀ a ∈ comps g.n (degree g), q^k ∣ entry g a
~~~

For content_iff expand coeff as a sum over assignments of factors to slots with a prescribed histogram. For all-one histogram these are permutations. Prove separate additivity by splitting on the unique factor using a chosen slot. Group equal basis slots and count their internal orders inductively to obtain afac. Pass from all integral slots to dominant slots one position at a time using the difference of the two shifts by a large multiple of the sum of positive coroots, namely \(k(2\rho^\vee)\). Use the fact that all its simple pairings are \(2k\). For the reverse conversion between signed divisibility and Nat divisibility, prove one Int.natAbs lemma by cases on the sign. No polarization division is needed.

## 3. Classical witness module

Define Classical by the disjunction of the four classical tags and define scale and K by the table in §3.1. Use axis in simple **coroot** coordinates. Solve the corresponding adjacent-difference equations by prefix sums. For A, start with the ambient sum-zero vector whose selected entry is n and all other entries are −1. For B and D start with twice a coordinate vector, for C with the coordinate vector itself. The last coefficient in B is the half-sum. In D the last two coefficients are half the total minus the last ambient entry, and half the total. In C and A take the appropriate prefix sums.

~~~lean
def balanced (g : TypeId) : List Vec :=
  (List.range g.n).flatMap (fun i => List.replicate (h g) (axis g i))
def balancedNat (g : TypeId) :=
  (K g)^2 * (scale g)^(degree g) * fac g.n * (fac (h g))^g.n

theorem balanced_entry (g : TypeId) (hg : Valid g) (hc : Classical g) :
    (polar g (balanced g)).natAbs = balancedNat g
theorem classical_upper (g : TypeId) (hg : Valid g) (hc : Classical g)
    {q : Nat} (hp : Prime q) (hq : h g < q) : ¬ q ∣ mixed g
~~~

Represent a determinant as a signed sum over insertion-generated permutations of List.range n. Prove the Vandermonde identity by adjoining the last variable. The determinant vanishes when it equals an earlier variable, so factor each difference by the elementary telescoping identity for powers. Alternatively show the coefficient cancellation by swapping a repeated exponent. Use the leading coefficient for the induction step. Apply the same lemma after doubling the exponents. The reflected matching j ↦ n−1−j is forced, with constant sign and exactly fac n choices. The all-integral version of content_iff handles axes before shifting.

For the exact lattice formula define C as the two-permutation histogram sum times afac and K². Use a list of vectors b with bᵢ ≤ sᵢ and Nat.choose implemented by Pascal recursion. Prove the equality of gcds by expanding the two unimodular descriptions of the lattice in both directions. For primes away from scale use the scaled axes to prove both implications on powers. This is a separate lemma from the support claim.

## 4. Exceptionals and final statements

For G and F, replay ordinary coefficient multiplication with finite sparse association lists. For E, the shortest route to support uses only the witnesses in verify_stdout.txt. Certify their integer residues directly with an alternating-basis evaluator. Encode the doubled Euclidean roots, the frames, their integer coroot preimages and the simple-root permutation. Use a list of signed exponent representatives and the following statement for each terminal checker.

~~~lean
def UnitCert (g : TypeId) (q : Nat) (w : List Vec) : Prop :=
  w.length = degree g ∧ (∀ x ∈ w, onL g x) ∧
  ¬ q ∣ (polar g w).natAbs
theorem exceptional_upper (g : TypeId) (hg : Valid g) (hc : ¬ Classical g)
    {q : Nat} (hp : Prime q) (hq : h g < q) : ¬ q ∣ mixed g
theorem fixed_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ fixed g ↔ q ≤ degree g
theorem mixed_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ mixed g ↔ q ≤ h g
theorem dual_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ mixed (dual g) ↔ q ∣ mixed g
theorem dual_odd (n q k : Nat) (hn : 2 ≤ n) (hp : Prime q) (ho : q ≠ 2) :
    q^k ∣ mixed ⟨.B,n⟩ ↔ q^k ∣ mixed ⟨.C,n⟩
~~~

For the fixed source identity first prove a label with all simple pairings two exists and show its repeated polar magnitude equals fixed. This gives mixed ∣ fixed and handles q above degree immediately. For the remaining exceptional interval a finite prime list can be certified by checking one explicit divisor of each composite. The support proof needs no binary rank computations.

For the integer refinement prove the generic valuation_test first. To replay the numerical exponent proofs, prove each pruning predicate only discards multiples of the working modulus. For the binary elimination, prove the minimal bit-count slice is stable under the indicated reflection modulo lower slices. Check each pivot with a finite Nat bit-vector xor computation. Verify every nonpivot by an independent signed orbit contraction. The proof checker must recompute coefficient identities or verify a complete multiplication certificate. Hashes, Python success lines and final residues alone do not prove these identities. A possible alternative to the Weyl-denominator formalization is to verify divisibility of the proposed homogeneous alternating polynomial by every root factor by explicit linear substitution and verify one normalization evaluation. Distinct factors are pairwise nonassociate over the rationals, which requires a proved cancellation lemma or successive integral division certificates.

**[Boundary]** Kernel cost for exceptional certificates is unmeasured. The code blocks give a dependency plan with signature fragments. A successful one-pass build remains untested. Do not state a numerical exactness lemma from unequal lower and upper exponents. The representation-theoretic repeated-label orbit argument and the source geometry are independent of the support proof.

~~~lean
end Door21
~~~
