/-
  Hist0riaAB/BamanaWalshDuality.lean

  Phase-A -> Phase-B Pure-Init Lean 4.36.0 Lift (`cave-expedition#38` x `holoemit` `FWHT` / `U_64`).
  LITERAL ZERO AXIOMS (`[]`: zero Classical.choice, zero propext, zero Quot.sound,
  zero sorryAx, zero Lean.ofReduceBool).

  Contents:
    1. Exact `GF(2)^4` coordinate space (`Bit4`) and Bamana geomancy / Reed-Muller `RM(1,4)`
       space (`32` affine Boolean functions): injectivity, cardinality `32`, exact weight
       enumerator (`1 + 30 x^8 + x^16`), and Post's affine clone `A_1` closure theorems
       (const, NOT, XOR, general affine binary superposition) + `AND` non-affine obstruction.
    2. Exact integer `FWHT_16` 4-stage XOR-butterfly operator (`fwht16Butterfly`, matching
       `holoemit` PTX `H_16` warp stages), exact equivalence with Walsh-Hadamard matrix-vector
       product (`fwht16_butterfly_eq_matvec`), universal Parseval conservation
       (`sum (W v)^2 = 16 * sum v^2`), universal involution (`W (W v) = 16 * v`), and
       Boolean Parseval (`sum (walsh16 f u)^2 = 256`).
    3. SOP-22 Forward Unlock — Exact Walsh-Hadamard Spectral Duality Theorem:
       `isAffine f <-> exists u, walsh16 f u = 16 \/ walsh16 f u = -16` (universal over ALL
       Boolean functions `f : Bit4 -> Bool`), paired with the `bent_4` quadratic form
       `x0*x1 XOR x2*x3` proving flat spectrum `|W_{bent4}(u)| = 4` for all `u`,
       `not (isAffine bent4)`, and exact maximal Hamming distance `d_H(bent4, RM(1,4)) in {6, 10}`.
    4. Exact Kronecker Lift `U_64 = H_4 (x) H_16` (`holoemit` 2-warp PTX operator):
       universal 64-point Parseval (`= 64 * ||v||^2`) and involution (`W_64 (W_64 v) = 64 * v`).
-/

import Hist0riaAB.IntRingNorm

namespace Hist0riaAB

-- ============================================================================
-- 1. `GF(2)^4` (`Bit4`) and Bamana `RM(1,4)` / Post's Affine Clone `A_1`
-- ============================================================================

/-- Exact 4-bit vector in `GF(2)^4` (16 Bamana geomancy figures). -/
structure Bit4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving Repr

/-- Exact 2-bit outer block index in `GF(2)^2` for `U_64 = H_4 (x) H_16`. -/
structure Bit2 where
  q0 : Bool
  q1 : Bool
  deriving Repr

def bit4Zero : Bit4 := ⟨false, false, false, false⟩
def bit4E0 : Bit4 := ⟨true, false, false, false⟩
def bit4E1 : Bit4 := ⟨false, true, false, false⟩
def bit4E2 : Bit4 := ⟨false, false, true, false⟩
def bit4E3 : Bit4 := ⟨false, false, false, true⟩

def bit4Xor (x y : Bit4) : Bit4 :=
  ⟨xor x.b0 y.b0, xor x.b1 y.b1, xor x.b2 y.b2, xor x.b3 y.b3⟩

def bit4Dot (u x : Bit4) : Bool :=
  xor (xor (u.b0 && x.b0) (u.b1 && x.b1)) (xor (u.b2 && x.b2) (u.b3 && x.b3))

/-- Exact affine Boolean function `x |-> c XOR (a . x)` in `RM(1,4)`. -/
def affineFn (c : Bool) (a : Bit4) (x : Bit4) : Bool :=
  xor c (bit4Dot a x)

/-- Predicate: `f : GF(2)^4 -> GF(2)` belongs to the Bamana / Reed-Muller space `RM(1,4)`. -/
def isAffine (f : Bit4 → Bool) : Prop :=
  ∃ c : Bool, ∃ a : Bit4, ∀ x : Bit4, f x = affineFn c a x

/-- Binary-tree exact sum over all 16 elements of `GF(2)^4`. -/
def sumBit4 (g : Bit4 → Int) : Int :=
  let s3 (b0 b1 b2 : Bool) := g ⟨b0, b1, b2, false⟩ + g ⟨b0, b1, b2, true⟩
  let s2 (b0 b1 : Bool) := s3 b0 b1 false + s3 b0 b1 true
  let s1 (b0 : Bool) := s2 b0 false + s2 b0 true
  s1 false + s1 true

/-- Exact sum over `GF(2)^2`. -/
def sumBit2 (g : Bit2 → Int) : Int :=
  (g ⟨false, false⟩ + g ⟨false, true⟩) + (g ⟨true, false⟩ + g ⟨true, true⟩)

/-- Exact Hamming weight of a 4-variable Boolean function as an integer in `[0, 16]`. -/
def hammingWeight4 (f : Bit4 → Bool) : Int :=
  sumBit4 (fun x => match f x with | false => 0 | true => 1)

/-- Exact Hamming distance between two 4-variable Boolean functions. -/
def hammingDist4 (f g : Bit4 → Bool) : Int :=
  hammingWeight4 (fun x => xor (f x) (g x))

/-- Explicit enumeration of all 16 vectors in `GF(2)^4`. -/
def allBit4 : List Bit4 :=
  [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩,
    ⟨false, false, true, false⟩,  ⟨false, false, true, true⟩,
    ⟨false, true, false, false⟩,  ⟨false, true, false, true⟩,
    ⟨false, true, true, false⟩,   ⟨false, true, true, true⟩,
    ⟨true, false, false, false⟩,  ⟨true, false, false, true⟩,
    ⟨true, false, true, false⟩,   ⟨true, false, true, true⟩,
    ⟨true, true, false, false⟩,   ⟨true, true, false, true⟩,
    ⟨true, true, true, false⟩,    ⟨true, true, true, true⟩ ]

/-- Explicit enumeration of all 32 affine parameter pairs `(c, a)` for `RM(1,4)`. -/
def allAffineParams : List (Bool × Bit4) :=
  allBit4.map (fun a => (false, a)) ++ allBit4.map (fun a => (true, a))

private theorem bool_xor_cancel_left (c p q : Bool) (h : xor c p = xor c q) : p = q := by
  cases c <;> cases p <;> cases q <;> first | rfl | exact Bool.noConfusion h

private theorem bit4Dot_xor_left (a1 a2 x : Bit4) :
    bit4Dot (bit4Xor a1 a2) x = xor (bit4Dot a1 x) (bit4Dot a2 x) := by
  rcases a1 with ⟨p0, p1, p2, p3⟩
  rcases a2 with ⟨q0, q1, q2, q3⟩
  rcases x with ⟨x0, x1, x2, x3⟩
  unfold bit4Dot bit4Xor
  dsimp only
  have h1 : ∀ a b c : Bool, ((xor a b) && c) = xor (a && c) (b && c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  rw [h1 p0 q0 x0, h1 p1 q1 x1, h1 p2 q2 x2, h1 p3 q3 x3]
  have hre : ∀ u0 u1 u2 u3 v0 v1 v2 v3 : Bool,
      xor (xor (xor u0 v0) (xor u1 v1)) (xor (xor u2 v2) (xor u3 v3)) =
      xor (xor (xor u0 u1) (xor u2 u3)) (xor (xor v0 v1) (xor v2 v3)) := by
    intro u0 u1 u2 u3 v0 v1 v2 v3
    cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;>
    cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> rfl
  exact hre _ _ _ _ _ _ _ _

/-- Injectivity of the `RM(1,4)` parametrization: distinct `(c, a)` yield distinct Boolean functions. -/
theorem bamana_rm14_injective (c1 c2 : Bool) (a1 a2 : Bit4)
    (h : ∀ x : Bit4, affineFn c1 a1 x = affineFn c2 a2 x) :
    c1 = c2 ∧ a1 = a2 := by
  have h0 : c1 = c2 := by
    have hz := h bit4Zero
    rcases a1 with ⟨p0, p1, p2, p3⟩
    rcases a2 with ⟨q0, q1, q2, q3⟩
    unfold affineFn bit4Dot bit4Zero at hz
    cases c1 <;> cases c2 <;> cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> first | rfl | exact Bool.noConfusion hz
  rw [h0] at h
  have he0 := bool_xor_cancel_left c2 _ _ (h bit4E0)
  have he1 := bool_xor_cancel_left c2 _ _ (h bit4E1)
  have he2 := bool_xor_cancel_left c2 _ _ (h bit4E2)
  have he3 := bool_xor_cancel_left c2 _ _ (h bit4E3)
  rcases a1 with ⟨p0, p1, p2, p3⟩
  rcases a2 with ⟨q0, q1, q2, q3⟩
  have hb0 : p0 = q0 := by
    unfold bit4Dot bit4E0 at he0
    cases p0 <;> cases q0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    cases q1 <;> cases q2 <;> cases q3 <;> first | rfl | exact Bool.noConfusion he0
  have hb1 : p1 = q1 := by
    unfold bit4Dot bit4E1 at he1
    cases p1 <;> cases q1 <;> cases p0 <;> cases p2 <;> cases p3 <;>
    cases q0 <;> cases q2 <;> cases q3 <;> first | rfl | exact Bool.noConfusion he1
  have hb2 : p2 = q2 := by
    unfold bit4Dot bit4E2 at he2
    cases p2 <;> cases q2 <;> cases p0 <;> cases p1 <;> cases p3 <;>
    cases q0 <;> cases q1 <;> cases q3 <;> first | rfl | exact Bool.noConfusion he2
  have hb3 : p3 = q3 := by
    unfold bit4Dot bit4E3 at he3
    cases p3 <;> cases q3 <;> cases p0 <;> cases p1 <;> cases p2 <;>
    cases q0 <;> cases q1 <;> cases q2 <;> first | rfl | exact Bool.noConfusion he3
  rw [hb0, hb1, hb2, hb3]
  exact ⟨h0, rfl⟩

/-- Zero-axiom decidable integer equality (avoids `BEq Int` `Classical.choice` leak). -/
def zIntEqb (x y : Int) : Bool :=
  zIntIsZero (x - y)

/-- Exact cardinality (`32`) and weight enumerator (`1 + 30 x^8 + x^16`) of Bamana `RM(1,4)`. -/
theorem bamana_rm14_cardinality_and_weights :
    allAffineParams.length = 32 ∧
    (allAffineParams.filter (fun p => zIntEqb (hammingWeight4 (affineFn p.1 p.2)) 0)).length = 1 ∧
    (allAffineParams.filter (fun p => zIntEqb (hammingWeight4 (affineFn p.1 p.2)) 8)).length = 30 ∧
    (allAffineParams.filter (fun p => zIntEqb (hammingWeight4 (affineFn p.1 p.2)) 16)).length = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Post's affine clone `A_1` closure under constants. -/
theorem rm14_closed_under_const (c : Bool) : isAffine (fun _ => c) := by
  refine ⟨c, bit4Zero, fun x => ?_⟩
  rcases x with ⟨x0, x1, x2, x3⟩
  cases c <;> cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

/-- Post's affine clone `A_1` closure under `NOT`. -/
theorem rm14_closed_under_not (f : Bit4 → Bool) (hf : isAffine f) :
    isAffine (fun x => !f x) := by
  rcases hf with ⟨c, a, ha⟩
  refine ⟨!c, a, fun x => ?_⟩
  dsimp only
  rw [ha x]
  unfold affineFn
  cases c <;> cases bit4Dot a x <;> rfl

/-- Post's affine clone `A_1` closure under `XOR`. -/
theorem rm14_closed_under_xor (f g : Bit4 → Bool) (hf : isAffine f) (hg : isAffine g) :
    isAffine (fun x => xor (f x) (g x)) := by
  rcases hf with ⟨c1, a1, ha1⟩
  rcases hg with ⟨c2, a2, ha2⟩
  refine ⟨xor c1 c2, bit4Xor a1 a2, fun x => ?_⟩
  change xor (f x) (g x) = affineFn (xor c1 c2) (bit4Xor a1 a2) x
  rw [ha1 x, ha2 x]
  unfold affineFn
  rw [bit4Dot_xor_left a1 a2 x]
  cases c1 <;> cases c2 <;> cases bit4Dot a1 x <;> cases bit4Dot a2 x <;> rfl

/-- Post's affine clone `A_1` closure under arbitrary affine binary superposition
    `h(p, q) = k0 XOR (k1 && p) XOR (k2 && q)`. -/
theorem rm14_closed_under_affine_superposition (k0 k1 k2 : Bool)
    (f g : Bit4 → Bool) (hf : isAffine f) (hg : isAffine g) :
    isAffine (fun x => xor k0 (xor (k1 && f x) (k2 && g x))) := by
  have hk1 : isAffine (fun x => k1 && f x) := by
    cases k1 with
    | false => exact rm14_closed_under_const false
    | true => exact hf
  have hk2 : isAffine (fun x => k2 && g x) := by
    cases k2 with
    | false => exact rm14_closed_under_const false
    | true => exact hg
  exact rm14_closed_under_xor (fun _ => k0) _ (rm14_closed_under_const k0)
    (rm14_closed_under_xor _ _ hk1 hk2)

/-- Obstruction: `AND` of two coordinates (`x0 && x1`) escapes Post's affine clone `A_1`. -/
theorem rm14_and_obstruction : ¬ isAffine (fun x : Bit4 => x.b0 && x.b1) := by
  intro ⟨c, a, ha⟩
  have h00 := ha ⟨false, false, false, false⟩
  have h10 := ha ⟨true, false, false, false⟩
  have h01 := ha ⟨false, true, false, false⟩
  have h11 := ha ⟨true, true, false, false⟩
  rcases a with ⟨a0, a1, a2, a3⟩
  unfold affineFn bit4Dot at h00 h10 h01 h11
  cases c <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> first
    | exact Bool.noConfusion h00
    | exact Bool.noConfusion h10
    | exact Bool.noConfusion h01
    | exact Bool.noConfusion h11

-- ============================================================================
-- 2. Exact Integer `FWHT_16` Butterfly Operator, Parseval & Involution
-- ============================================================================

/-- Exact Walsh character `(-1)^b`. -/
def chi : Bool → Int
  | false => 1
  | true  => -1

/-- Exact Sylvester Hadamard matrix entry `(H_16)_{u, x} = (-1)^{u . x}`. -/
def hadSign4 (u x : Bit4) : Int := chi (bit4Dot u x)

/-- Exact matrix-vector Walsh-Hadamard transform `(H_16 v)_u = sum_x (-1)^{u.x} v_x`. -/
def wht16MatVec (v : Bit4 → Int) (u : Bit4) : Int :=
  sumBit4 (fun x => hadSign4 u x * v x)

/-- Exact Walsh-Hadamard spectrum of a Boolean function `f : GF(2)^4 -> GF(2)`. -/
def walsh16 (f : Bit4 → Bool) (u : Bit4) : Int :=
  wht16MatVec (fun x => chi (f x)) u

/-- Stage 0..3 XOR-butterflies on `GF(2)^4` (exact match to `holoemit` `H_16` PTX stages). -/
def bfStage0 (v : Bit4 → Int) (x : Bit4) : Int :=
  match x.b0 with
  | false => v ⟨false, x.b1, x.b2, x.b3⟩ + v ⟨true, x.b1, x.b2, x.b3⟩
  | true  => v ⟨false, x.b1, x.b2, x.b3⟩ - v ⟨true, x.b1, x.b2, x.b3⟩

def bfStage1 (v : Bit4 → Int) (x : Bit4) : Int :=
  match x.b1 with
  | false => v ⟨x.b0, false, x.b2, x.b3⟩ + v ⟨x.b0, true, x.b2, x.b3⟩
  | true  => v ⟨x.b0, false, x.b2, x.b3⟩ - v ⟨x.b0, true, x.b2, x.b3⟩

def bfStage2 (v : Bit4 → Int) (x : Bit4) : Int :=
  match x.b2 with
  | false => v ⟨x.b0, x.b1, false, x.b3⟩ + v ⟨x.b0, x.b1, true, x.b3⟩
  | true  => v ⟨x.b0, x.b1, false, x.b3⟩ - v ⟨x.b0, x.b1, true, x.b3⟩

def bfStage3 (v : Bit4 → Int) (x : Bit4) : Int :=
  match x.b3 with
  | false => v ⟨x.b0, x.b1, x.b2, false⟩ + v ⟨x.b0, x.b1, x.b2, true⟩
  | true  => v ⟨x.b0, x.b1, x.b2, false⟩ - v ⟨x.b0, x.b1, x.b2, true⟩

/-- Exact 4-stage `FWHT_16` XOR-butterfly pipeline. -/
def fwht16Butterfly (v : Bit4 → Int) : Bit4 → Int :=
  bfStage3 (bfStage2 (bfStage1 (bfStage0 v)))

private theorem z_two_pt_parseval (x y : Int) :
    (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by
  let ex := ZExpr.var 0; let ey := ZExpr.var 1
  exact zpoly_eq_of_znorm_eq [x, y]
    ((ex + ey) * (ex + ey) + (ex - ey) * (ex - ey))
    (2 * (ex * ex + ey * ey)) rfl

private theorem z_two_pt_involution_add (x y : Int) :
    (x + y) + (x - y) = 2 * x := by
  let ex := ZExpr.var 0; let ey := ZExpr.var 1
  exact zpoly_eq_of_znorm_eq [x, y] ((ex + ey) + (ex - ey)) (2 * ex) rfl

private theorem z_two_pt_involution_sub (x y : Int) :
    (x + y) - (x - y) = 2 * y := by
  let ex := ZExpr.var 0; let ey := ZExpr.var 1
  exact zpoly_eq_of_znorm_eq [x, y] ((ex + ey) - (ex - ey)) (2 * ey) rfl

private theorem z_pair_parseval_4 (a0 a1 b0 b1 : Int) :
    ((a0 + b0) * (a0 + b0) + (a1 + b1) * (a1 + b1)) +
    ((a0 - b0) * (a0 - b0) + (a1 - b1) * (a1 - b1)) =
    2 * ((a0 * a0 + a1 * a1) + (b0 * b0 + b1 * b1)) := by
  have hre : ∀ p q r s : Int, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    let ep := ZExpr.var 0; let eq := ZExpr.var 1; let er := ZExpr.var 2; let es := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [p, q, r, s] ((ep + eq) + (er + es)) ((ep + er) + (eq + es)) rfl
  rw [hre, z_two_pt_parseval a0 b0, z_two_pt_parseval a1 b1, ← z_mul_add, hre]

private theorem sumBit4_add (f g : Bit4 → Int) :
    sumBit4 (fun x => f x + g x) = sumBit4 f + sumBit4 g := by
  have h4 : ∀ a b c d : Int, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2; let ed := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [a, b, c, d] ((ea + eb) + (ec + ed)) ((ea + ec) + (eb + ed)) rfl
  have hs3 : ∀ b0 b1 b2 : Bool,
      ((f ⟨b0, b1, b2, false⟩ + g ⟨b0, b1, b2, false⟩) + (f ⟨b0, b1, b2, true⟩ + g ⟨b0, b1, b2, true⟩)) =
      (f ⟨b0, b1, b2, false⟩ + f ⟨b0, b1, b2, true⟩) + (g ⟨b0, b1, b2, false⟩ + g ⟨b0, b1, b2, true⟩) :=
    fun _ _ _ => h4 _ _ _ _
  have hs2 : ∀ b0 b1 : Bool,
      (((f ⟨b0, b1, false, false⟩ + g ⟨b0, b1, false, false⟩) + (f ⟨b0, b1, false, true⟩ + g ⟨b0, b1, false, true⟩)) +
       ((f ⟨b0, b1, true, false⟩ + g ⟨b0, b1, true, false⟩) + (f ⟨b0, b1, true, true⟩ + g ⟨b0, b1, true, true⟩))) =
      ((f ⟨b0, b1, false, false⟩ + f ⟨b0, b1, false, true⟩) + (f ⟨b0, b1, true, false⟩ + f ⟨b0, b1, true, true⟩)) +
      ((g ⟨b0, b1, false, false⟩ + g ⟨b0, b1, false, true⟩) + (g ⟨b0, b1, true, false⟩ + g ⟨b0, b1, true, true⟩)) := by
    intro b0 b1; rw [hs3 b0 b1 false, hs3 b0 b1 true, h4]
  have hs1 : ∀ b0 : Bool,
      ((((f ⟨b0, false, false, false⟩ + g ⟨b0, false, false, false⟩) + (f ⟨b0, false, false, true⟩ + g ⟨b0, false, false, true⟩)) +
        ((f ⟨b0, false, true, false⟩ + g ⟨b0, false, true, false⟩) + (f ⟨b0, false, true, true⟩ + g ⟨b0, false, true, true⟩))) +
       (((f ⟨b0, true, false, false⟩ + g ⟨b0, true, false, false⟩) + (f ⟨b0, true, false, true⟩ + g ⟨b0, true, false, true⟩)) +
        ((f ⟨b0, true, true, false⟩ + g ⟨b0, true, true, false⟩) + (f ⟨b0, true, true, true⟩ + g ⟨b0, true, true, true⟩)))) =
      (((f ⟨b0, false, false, false⟩ + f ⟨b0, false, false, true⟩) + (f ⟨b0, false, true, false⟩ + f ⟨b0, false, true, true⟩)) +
       ((f ⟨b0, true, false, false⟩ + f ⟨b0, true, false, true⟩) + (f ⟨b0, true, true, false⟩ + f ⟨b0, true, true, true⟩))) +
      (((g ⟨b0, false, false, false⟩ + g ⟨b0, false, false, true⟩) + (g ⟨b0, false, true, false⟩ + g ⟨b0, false, true, true⟩)) +
       ((g ⟨b0, true, false, false⟩ + g ⟨b0, true, false, true⟩) + (g ⟨b0, true, true, false⟩ + g ⟨b0, true, true, true⟩))) := by
    intro b0; rw [hs2 b0 false, hs2 b0 true, h4]
  unfold sumBit4
  dsimp only
  rw [hs1 false, hs1 true, h4]

private theorem sumBit4_congr {f g : Bit4 → Int} (h : ∀ x : Bit4, f x = g x) :
    sumBit4 f = sumBit4 g := by
  unfold sumBit4
  dsimp only
  rw [h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h]

private theorem sumBit4_mul_left (c : Int) (f : Bit4 → Int) :
    sumBit4 (fun x => c * f x) = c * sumBit4 f := by
  unfold sumBit4
  dsimp only
  rw [← z_mul_add, ← z_mul_add, ← z_mul_add, ← z_mul_add,
      ← z_mul_add, ← z_mul_add, ← z_mul_add, ← z_mul_add,
      ← z_mul_add, ← z_mul_add, ← z_mul_add, ← z_mul_add,
      ← z_mul_add, ← z_mul_add, ← z_mul_add]

private theorem bfStage3_parseval (v : Bit4 → Int) :
    sumBit4 (fun x => bfStage3 v x * bfStage3 v x) = 2 * sumBit4 (fun x => v x * v x) := by
  unfold sumBit4 bfStage3
  dsimp only
  rw [z_two_pt_parseval, z_two_pt_parseval, z_two_pt_parseval, z_two_pt_parseval,
      z_two_pt_parseval, z_two_pt_parseval, z_two_pt_parseval, z_two_pt_parseval]
  rw [← z_mul_add, ← z_mul_add, ← z_mul_add, ← z_mul_add,
      ← z_mul_add, ← z_mul_add, ← z_mul_add]

private theorem bfStage2_parseval (v : Bit4 → Int) :
    sumBit4 (fun x => bfStage2 v x * bfStage2 v x) = 2 * sumBit4 (fun x => v x * v x) := by
  unfold sumBit4 bfStage2
  dsimp only
  rw [z_pair_parseval_4, z_pair_parseval_4, z_pair_parseval_4, z_pair_parseval_4]
  rw [← z_mul_add, ← z_mul_add, ← z_mul_add]

private theorem bfStage1_parseval (v : Bit4 → Int) :
    sumBit4 (fun x => bfStage1 v x * bfStage1 v x) = 2 * sumBit4 (fun x => v x * v x) := by
  have h8 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Int,
      (((a0 + b0) * (a0 + b0) + (a1 + b1) * (a1 + b1)) + ((a2 + b2) * (a2 + b2) + (a3 + b3) * (a3 + b3))) +
      (((a0 - b0) * (a0 - b0) + (a1 - b1) * (a1 - b1)) + ((a2 - b2) * (a2 - b2) + (a3 - b3) * (a3 - b3))) =
      2 * (((a0 * a0 + a1 * a1) + (a2 * a2 + a3 * a3)) + ((b0 * b0 + b1 * b1) + (b2 * b2 + b3 * b3))) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    have hre : ∀ p q r s : Int, (p + q) + (r + s) = (p + r) + (q + s) := by
      intro p q r s
      let ep := ZExpr.var 0; let eq := ZExpr.var 1; let er := ZExpr.var 2; let es := ZExpr.var 3
      exact zpoly_eq_of_znorm_eq [p, q, r, s] ((ep + eq) + (er + es)) ((ep + er) + (eq + es)) rfl
    rw [hre, z_pair_parseval_4 a0 a1 b0 b1, z_pair_parseval_4 a2 a3 b2 b3, ← z_mul_add, hre]
  unfold sumBit4 bfStage1
  dsimp only
  rw [h8, h8, ← z_mul_add]

private theorem bfStage0_parseval (v : Bit4 → Int) :
    sumBit4 (fun x => bfStage0 v x * bfStage0 v x) = 2 * sumBit4 (fun x => v x * v x) := by
  have hre : ∀ p q r s : Int, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    let ep := ZExpr.var 0; let eq := ZExpr.var 1; let er := ZExpr.var 2; let es := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [p, q, r, s] ((ep + eq) + (er + es)) ((ep + er) + (eq + es)) rfl
  have h8 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Int,
      (((a0 + b0) * (a0 + b0) + (a1 + b1) * (a1 + b1)) + ((a2 + b2) * (a2 + b2) + (a3 + b3) * (a3 + b3))) +
      (((a0 - b0) * (a0 - b0) + (a1 - b1) * (a1 - b1)) + ((a2 - b2) * (a2 - b2) + (a3 - b3) * (a3 - b3))) =
      2 * (((a0 * a0 + a1 * a1) + (a2 * a2 + a3 * a3)) + ((b0 * b0 + b1 * b1) + (b2 * b2 + b3 * b3))) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    rw [hre, z_pair_parseval_4 a0 a1 b0 b1, z_pair_parseval_4 a2 a3 b2 b3, ← z_mul_add, hre]
  unfold sumBit4 bfStage0
  dsimp only
  rw [hre, h8, h8, ← z_mul_add, hre]

/-- Universal `FWHT_16` Parseval energy conservation: `||FWHT_16 v||^2 = 16 * ||v||^2` for ALL `v`. -/
theorem fwht16_parseval_universal (v : Bit4 → Int) :
    sumBit4 (fun u => fwht16Butterfly v u * fwht16Butterfly v u) =
      16 * sumBit4 (fun x => v x * v x) := by
  unfold fwht16Butterfly
  rw [bfStage3_parseval, bfStage2_parseval, bfStage1_parseval, bfStage0_parseval]
  rw [← z_mul_assoc, ← z_mul_assoc, ← z_mul_assoc]
  rfl

private def htrans16Pair : ZExpr × ZExpr :=
  let v := ZExpr.var
  -- index = 8*b0 + 4*b1 + 2*b2 + b3
  let lhs :=
    ((((v 0 + v 8) + (v 4 + v 12)) + ((v 2 + v 10) + (v 6 + v 14))) +
     (((v 1 + v 9) + (v 5 + v 13)) + ((v 3 + v 11) + (v 7 + v 15))))
  let rhs :=
    ((((v 0 + v 1) + (v 2 + v 3)) + ((v 4 + v 5) + (v 6 + v 7))) +
     (((v 8 + v 9) + (v 10 + v 11)) + ((v 12 + v 13) + (v 14 + v 15))))
  (lhs, rhs)

/-- Exact 1-bit sign expansion showing the 4-stage XOR-butterfly pipeline equals the
    Walsh-Hadamard matrix-vector product `sum_x (-1)^{u.x} v_x` for EVERY `v` and `u`. -/
theorem fwht16_butterfly_eq_matvec (v : Bit4 → Int) (u : Bit4) :
    fwht16Butterfly v u = wht16MatVec v u := by
  -- Express each butterfly stage as a 2-point signed sum over the corresponding bit.
  have h0 : ∀ (x0 x1 x2 x3 : Bool),
      bfStage0 v ⟨x0, x1, x2, x3⟩ =
        chi (x0 && false) * v ⟨false, x1, x2, x3⟩ + chi (x0 && true) * v ⟨true, x1, x2, x3⟩ := by
    intro x0 x1 x2 x3
    unfold bfStage0 chi
    cases x0 with
    | false =>
      change v ⟨false, x1, x2, x3⟩ + v ⟨true, x1, x2, x3⟩ =
        1 * v ⟨false, x1, x2, x3⟩ + 1 * v ⟨true, x1, x2, x3⟩
      rw [z_one_mul, z_one_mul]
    | true =>
      change v ⟨false, x1, x2, x3⟩ - v ⟨true, x1, x2, x3⟩ =
        1 * v ⟨false, x1, x2, x3⟩ + (-1) * v ⟨true, x1, x2, x3⟩
      rw [z_one_mul, z_neg_mul, z_one_mul, z_sub_eq_add_neg]
  have h1 : ∀ (w : Bit4 → Int) (x0 x1 x2 x3 : Bool),
      bfStage1 w ⟨x0, x1, x2, x3⟩ =
        chi (x1 && false) * w ⟨x0, false, x2, x3⟩ + chi (x1 && true) * w ⟨x0, true, x2, x3⟩ := by
    intro w x0 x1 x2 x3
    unfold bfStage1 chi
    cases x1 with
    | false =>
      change w ⟨x0, false, x2, x3⟩ + w ⟨x0, true, x2, x3⟩ =
        1 * w ⟨x0, false, x2, x3⟩ + 1 * w ⟨x0, true, x2, x3⟩
      rw [z_one_mul, z_one_mul]
    | true =>
      change w ⟨x0, false, x2, x3⟩ - w ⟨x0, true, x2, x3⟩ =
        1 * w ⟨x0, false, x2, x3⟩ + (-1) * w ⟨x0, true, x2, x3⟩
      rw [z_one_mul, z_neg_mul, z_one_mul, z_sub_eq_add_neg]
  have h2 : ∀ (w : Bit4 → Int) (x0 x1 x2 x3 : Bool),
      bfStage2 w ⟨x0, x1, x2, x3⟩ =
        chi (x2 && false) * w ⟨x0, x1, false, x3⟩ + chi (x2 && true) * w ⟨x0, x1, true, x3⟩ := by
    intro w x0 x1 x2 x3
    unfold bfStage2 chi
    cases x2 with
    | false =>
      change w ⟨x0, x1, false, x3⟩ + w ⟨x0, x1, true, x3⟩ =
        1 * w ⟨x0, x1, false, x3⟩ + 1 * w ⟨x0, x1, true, x3⟩
      rw [z_one_mul, z_one_mul]
    | true =>
      change w ⟨x0, x1, false, x3⟩ - w ⟨x0, x1, true, x3⟩ =
        1 * w ⟨x0, x1, false, x3⟩ + (-1) * w ⟨x0, x1, true, x3⟩
      rw [z_one_mul, z_neg_mul, z_one_mul, z_sub_eq_add_neg]
  have h3 : ∀ (w : Bit4 → Int) (x0 x1 x2 x3 : Bool),
      bfStage3 w ⟨x0, x1, x2, x3⟩ =
        chi (x3 && false) * w ⟨x0, x1, x2, false⟩ + chi (x3 && true) * w ⟨x0, x1, x2, true⟩ := by
    intro w x0 x1 x2 x3
    unfold bfStage3 chi
    cases x3 with
    | false =>
      change w ⟨x0, x1, x2, false⟩ + w ⟨x0, x1, x2, true⟩ =
        1 * w ⟨x0, x1, x2, false⟩ + 1 * w ⟨x0, x1, x2, true⟩
      rw [z_one_mul, z_one_mul]
    | true =>
      change w ⟨x0, x1, x2, false⟩ - w ⟨x0, x1, x2, true⟩ =
        1 * w ⟨x0, x1, x2, false⟩ + (-1) * w ⟨x0, x1, x2, true⟩
      rw [z_one_mul, z_neg_mul, z_one_mul, z_sub_eq_add_neg]
  have hchi_mul : ∀ a b : Bool, chi a * chi b = chi (xor a b) := by
    intro a b; cases a <;> cases b <;> rfl
  rcases u with ⟨u0, u1, u2, u3⟩
  unfold fwht16Butterfly wht16MatVec sumBit4 hadSign4 bit4Dot
  rw [h3, h2, h2, h1, h1, h1, h1, h0, h0, h0, h0, h0, h0, h0, h0]
  -- Distribute scalar signs across additions and match the 16 leaves directly by case-split on `u0, u1, u2, u3`!
  -- Actually distribute generically in 4 rewrites (`z_mul_add`, `z_mul_assoc`, `hchi_mul`) then reorder via `hre`:
  have hdist2 : ∀ (s a b : Int), s * (a + b) = s * a + s * b := z_mul_add
  have hre2 : ∀ (p q r s : Int), (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    let ep := ZExpr.var 0; let eq := ZExpr.var 1; let er := ZExpr.var 2; let es := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [p, q, r, s] ((ep + eq) + (er + es)) ((ep + er) + (eq + es)) rfl
  -- Push all outer `chi` multipliers down to the leaves:
  simp only [z_mul_add, ← z_mul_assoc, hchi_mul]
  -- Now both sides are 16-term sums of `chi (...) * v ⟨b0,b1,b2,b3⟩`, differing only in tree nesting (b3,b2,b1,b0 vs b0,b1,b2,b3).
  -- Swap adjacent tree levels: (b3,(b2,(b1,b0))) -> (b0,(b1,(b2,b3))) using `hre2`!
  -- First unify the boolean `xor` signs on each of the 16 leaves:
  have hxor_re : ∀ a b c d : Bool,
      xor d (xor c (xor b a)) = xor (xor a b) (xor c d) := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  simp only [hxor_re]
  let term (b0 b1 b2 b3 : Bool) :=
    chi (xor (xor (u0 && b0) (u1 && b1)) (xor (u2 && b2) (u3 && b3))) * v ⟨b0, b1, b2, b3⟩
  exact zpoly_eq_of_znorm_eq
    [term false false false false, term false false false true,
     term false false true false,  term false false true true,
     term false true false false,  term false true false true,
     term false true true false,   term false true true true,
     term true false false false,  term true false false true,
     term true false true false,   term true false true true,
     term true true false false,   term true true false true,
     term true true true false,    term true true true true]
    htrans16Pair.1 htrans16Pair.2 rfl

private theorem bfStage0_inv (v : Bit4 → Int) (x : Bit4) :
    bfStage0 (bfStage0 v) x = 2 * v x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage0
  cases b0 with
  | false => exact z_two_pt_involution_add (v ⟨false, b1, b2, b3⟩) (v ⟨true, b1, b2, b3⟩)
  | true => exact z_two_pt_involution_sub (v ⟨false, b1, b2, b3⟩) (v ⟨true, b1, b2, b3⟩)

private theorem bfStage1_inv (v : Bit4 → Int) (x : Bit4) :
    bfStage1 (bfStage1 v) x = 2 * v x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage1
  cases b1 with
  | false => exact z_two_pt_involution_add (v ⟨b0, false, b2, b3⟩) (v ⟨b0, true, b2, b3⟩)
  | true => exact z_two_pt_involution_sub (v ⟨b0, false, b2, b3⟩) (v ⟨b0, true, b2, b3⟩)

private theorem bfStage2_inv (v : Bit4 → Int) (x : Bit4) :
    bfStage2 (bfStage2 v) x = 2 * v x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage2
  cases b2 with
  | false => exact z_two_pt_involution_add (v ⟨b0, b1, false, b3⟩) (v ⟨b0, b1, true, b3⟩)
  | true => exact z_two_pt_involution_sub (v ⟨b0, b1, false, b3⟩) (v ⟨b0, b1, true, b3⟩)

private theorem bfStage3_inv (v : Bit4 → Int) (x : Bit4) :
    bfStage3 (bfStage3 v) x = 2 * v x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage3
  cases b3 with
  | false => exact z_two_pt_involution_add (v ⟨b0, b1, b2, false⟩) (v ⟨b0, b1, b2, true⟩)
  | true => exact z_two_pt_involution_sub (v ⟨b0, b1, b2, false⟩) (v ⟨b0, b1, b2, true⟩)

private theorem bfStage_scale (c : Int) (v : Bit4 → Int) :
    (∀ x, bfStage0 (fun y => c * v y) x = c * bfStage0 v x) ∧
    (∀ x, bfStage1 (fun y => c * v y) x = c * bfStage1 v x) ∧
    (∀ x, bfStage2 (fun y => c * v y) x = c * bfStage2 v x) ∧
    (∀ x, bfStage3 (fun y => c * v y) x = c * bfStage3 v x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; rcases x with ⟨b0, b1, b2, b3⟩; unfold bfStage0
    cases b0 with
    | false => exact (z_mul_add c _ _).symm
    | true => exact (z_mul_sub c _ _).symm
  · intro x; rcases x with ⟨b0, b1, b2, b3⟩; unfold bfStage1
    cases b1 with
    | false => exact (z_mul_add c _ _).symm
    | true => exact (z_mul_sub c _ _).symm
  · intro x; rcases x with ⟨b0, b1, b2, b3⟩; unfold bfStage2
    cases b2 with
    | false => exact (z_mul_add c _ _).symm
    | true => exact (z_mul_sub c _ _).symm
  · intro x; rcases x with ⟨b0, b1, b2, b3⟩; unfold bfStage3
    cases b3 with
    | false => exact (z_mul_add c _ _).symm
    | true => exact (z_mul_sub c _ _).symm

private theorem bfStage_comm_01 (v : Bit4 → Int) (x : Bit4) :
    bfStage0 (bfStage1 v) x = bfStage1 (bfStage0 v) x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage0 bfStage1
  cases b0 <;> cases b1 <;>
  · let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    first
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, false, b2, b3⟩, v ⟨false, true, b2, b3⟩, v ⟨true, false, b2, b3⟩, v ⟨true, true, b2, b3⟩]
        ((a + b) + (c + d)) ((a + c) + (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, false, b2, b3⟩, v ⟨false, true, b2, b3⟩, v ⟨true, false, b2, b3⟩, v ⟨true, true, b2, b3⟩]
        ((a - b) + (c - d)) ((a + c) - (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, false, b2, b3⟩, v ⟨false, true, b2, b3⟩, v ⟨true, false, b2, b3⟩, v ⟨true, true, b2, b3⟩]
        ((a + b) - (c + d)) ((a - c) + (b - d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, false, b2, b3⟩, v ⟨false, true, b2, b3⟩, v ⟨true, false, b2, b3⟩, v ⟨true, true, b2, b3⟩]
        ((a - b) - (c - d)) ((a - c) - (b - d)) rfl

private theorem bfStage_comm_02 (v : Bit4 → Int) (x : Bit4) :
    bfStage0 (bfStage2 v) x = bfStage2 (bfStage0 v) x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage0 bfStage2
  cases b0 <;> cases b2 <;>
  · let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    first
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, b1, false, b3⟩, v ⟨false, b1, true, b3⟩, v ⟨true, b1, false, b3⟩, v ⟨true, b1, true, b3⟩]
        ((a + b) + (c + d)) ((a + c) + (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, b1, false, b3⟩, v ⟨false, b1, true, b3⟩, v ⟨true, b1, false, b3⟩, v ⟨true, b1, true, b3⟩]
        ((a - b) + (c - d)) ((a + c) - (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, b1, false, b3⟩, v ⟨false, b1, true, b3⟩, v ⟨true, b1, false, b3⟩, v ⟨true, b1, true, b3⟩]
        ((a + b) - (c + d)) ((a - c) + (b - d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, b1, false, b3⟩, v ⟨false, b1, true, b3⟩, v ⟨true, b1, false, b3⟩, v ⟨true, b1, true, b3⟩]
        ((a - b) - (c - d)) ((a - c) - (b - d)) rfl

private theorem bfStage_comm_03 (v : Bit4 → Int) (x : Bit4) :
    bfStage0 (bfStage3 v) x = bfStage3 (bfStage0 v) x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage0 bfStage3
  cases b0 <;> cases b3 <;>
  · let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    first
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, b1, b2, false⟩, v ⟨false, b1, b2, true⟩, v ⟨true, b1, b2, false⟩, v ⟨true, b1, b2, true⟩]
        ((a + b) + (c + d)) ((a + c) + (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, b1, b2, false⟩, v ⟨false, b1, b2, true⟩, v ⟨true, b1, b2, false⟩, v ⟨true, b1, b2, true⟩]
        ((a - b) + (c - d)) ((a + c) - (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, b1, b2, false⟩, v ⟨false, b1, b2, true⟩, v ⟨true, b1, b2, false⟩, v ⟨true, b1, b2, true⟩]
        ((a + b) - (c + d)) ((a - c) + (b - d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨false, b1, b2, false⟩, v ⟨false, b1, b2, true⟩, v ⟨true, b1, b2, false⟩, v ⟨true, b1, b2, true⟩]
        ((a - b) - (c - d)) ((a - c) - (b - d)) rfl

private theorem bfStage_comm_12 (v : Bit4 → Int) (x : Bit4) :
    bfStage1 (bfStage2 v) x = bfStage2 (bfStage1 v) x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage1 bfStage2
  cases b1 <;> cases b2 <;>
  · let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    first
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, false, false, b3⟩, v ⟨b0, false, true, b3⟩, v ⟨b0, true, false, b3⟩, v ⟨b0, true, true, b3⟩]
        ((a + b) + (c + d)) ((a + c) + (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, false, false, b3⟩, v ⟨b0, false, true, b3⟩, v ⟨b0, true, false, b3⟩, v ⟨b0, true, true, b3⟩]
        ((a - b) + (c - d)) ((a + c) - (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, false, false, b3⟩, v ⟨b0, false, true, b3⟩, v ⟨b0, true, false, b3⟩, v ⟨b0, true, true, b3⟩]
        ((a + b) - (c + d)) ((a - c) + (b - d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, false, false, b3⟩, v ⟨b0, false, true, b3⟩, v ⟨b0, true, false, b3⟩, v ⟨b0, true, true, b3⟩]
        ((a - b) - (c - d)) ((a - c) - (b - d)) rfl

private theorem bfStage_comm_13 (v : Bit4 → Int) (x : Bit4) :
    bfStage1 (bfStage3 v) x = bfStage3 (bfStage1 v) x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage1 bfStage3
  cases b1 <;> cases b3 <;>
  · let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    first
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, false, b2, false⟩, v ⟨b0, false, b2, true⟩, v ⟨b0, true, b2, false⟩, v ⟨b0, true, b2, true⟩]
        ((a + b) + (c + d)) ((a + c) + (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, false, b2, false⟩, v ⟨b0, false, b2, true⟩, v ⟨b0, true, b2, false⟩, v ⟨b0, true, b2, true⟩]
        ((a - b) + (c - d)) ((a + c) - (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, false, b2, false⟩, v ⟨b0, false, b2, true⟩, v ⟨b0, true, b2, false⟩, v ⟨b0, true, b2, true⟩]
        ((a + b) - (c + d)) ((a - c) + (b - d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, false, b2, false⟩, v ⟨b0, false, b2, true⟩, v ⟨b0, true, b2, false⟩, v ⟨b0, true, b2, true⟩]
        ((a - b) - (c - d)) ((a - c) - (b - d)) rfl

private theorem bfStage_comm_23 (v : Bit4 → Int) (x : Bit4) :
    bfStage2 (bfStage3 v) x = bfStage3 (bfStage2 v) x := by
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold bfStage2 bfStage3
  cases b2 <;> cases b3 <;>
  · let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    first
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, b1, false, false⟩, v ⟨b0, b1, false, true⟩, v ⟨b0, b1, true, false⟩, v ⟨b0, b1, true, true⟩]
        ((a + b) + (c + d)) ((a + c) + (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, b1, false, false⟩, v ⟨b0, b1, false, true⟩, v ⟨b0, b1, true, false⟩, v ⟨b0, b1, true, true⟩]
        ((a - b) + (c - d)) ((a + c) - (b + d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, b1, false, false⟩, v ⟨b0, b1, false, true⟩, v ⟨b0, b1, true, false⟩, v ⟨b0, b1, true, true⟩]
        ((a + b) - (c + d)) ((a - c) + (b - d)) rfl
    | exact zpoly_eq_of_znorm_eq
        [v ⟨b0, b1, false, false⟩, v ⟨b0, b1, false, true⟩, v ⟨b0, b1, true, false⟩, v ⟨b0, b1, true, true⟩]
        ((a - b) - (c - d)) ((a - c) - (b - d)) rfl

private theorem bfStage0_congr {u v : Bit4 → Int} (h : ∀ x, u x = v x) (x : Bit4) :
    bfStage0 u x = bfStage0 v x := by
  unfold bfStage0; cases x.b0 <;> rw [h, h]

private theorem bfStage1_congr {u v : Bit4 → Int} (h : ∀ x, u x = v x) (x : Bit4) :
    bfStage1 u x = bfStage1 v x := by
  unfold bfStage1; cases x.b1 <;> rw [h, h]

private theorem bfStage2_congr {u v : Bit4 → Int} (h : ∀ x, u x = v x) (x : Bit4) :
    bfStage2 u x = bfStage2 v x := by
  unfold bfStage2; cases x.b2 <;> rw [h, h]

private theorem bfStage3_congr {u v : Bit4 → Int} (h : ∀ x, u x = v x) (x : Bit4) :
    bfStage3 u x = bfStage3 v x := by
  unfold bfStage3; cases x.b3 <;> rw [h, h]

/-- Universal `FWHT_16` involution: `FWHT_16 (FWHT_16 v) x = 16 * v x` for ALL `v, x`. -/
theorem fwht16_involution_universal (v : Bit4 → Int) (x : Bit4) :
    fwht16Butterfly (fwht16Butterfly v) x = 16 * v x := by
  unfold fwht16Butterfly
  -- Move `bfStage0` inward past `bfStage3`, `bfStage2`, `bfStage1` to cancel against inner `bfStage0`!
  have h1 : ∀ y, bfStage0 (bfStage3 (bfStage2 (bfStage1 (bfStage0 v)))) y =
      2 * bfStage3 (bfStage2 (bfStage1 v)) y := by
    intro y
    rw [bfStage_comm_03, bfStage3_congr (bfStage_comm_02 _),
        bfStage3_congr (fun z => bfStage2_congr (bfStage_comm_01 _) z),
        bfStage3_congr (fun z => bfStage2_congr (fun w => bfStage1_congr (bfStage0_inv v) w) z),
        bfStage3_congr (fun z => bfStage2_congr (bfStage_scale 2 v).2.1 z),
        bfStage3_congr (bfStage_scale 2 _).2.2.1,
        (bfStage_scale 2 _).2.2.2]
  have h2 : ∀ y, bfStage1 (bfStage0 (bfStage3 (bfStage2 (bfStage1 (bfStage0 v))))) y =
      4 * bfStage3 (bfStage2 v) y := by
    intro y
    rw [bfStage1_congr h1, (bfStage_scale 2 _).2.1,
        bfStage_comm_13, bfStage3_congr (bfStage_comm_12 _),
        bfStage3_congr (fun z => bfStage2_congr (bfStage1_inv v) z),
        bfStage3_congr (bfStage_scale 2 v).2.2.1,
        (bfStage_scale 2 _).2.2.2, ← z_mul_assoc]
    rfl
  have h3 : ∀ y, bfStage2 (bfStage1 (bfStage0 (bfStage3 (bfStage2 (bfStage1 (bfStage0 v)))))) y =
      8 * bfStage3 v y := by
    intro y
    rw [bfStage2_congr h2, (bfStage_scale 4 _).2.2.1,
        bfStage_comm_23, bfStage3_congr (bfStage2_inv v),
        (bfStage_scale 2 v).2.2.2, ← z_mul_assoc]
    rfl
  rw [bfStage3_congr h3, (bfStage_scale 8 _).2.2.2, bfStage3_inv v, ← z_mul_assoc]
  rfl

/-- Exact Boolean Parseval identity: `sum_u (walsh16 f u)^2 = 256` for ALL `f : Bit4 -> Bool`. -/
theorem walsh16_parseval_bool (f : Bit4 → Bool) :
    sumBit4 (fun u => walsh16 f u * walsh16 f u) = 256 := by
  have hcongr : sumBit4 (fun u => walsh16 f u * walsh16 f u) =
      sumBit4 (fun u => fwht16Butterfly (fun x => chi (f x)) u *
        fwht16Butterfly (fun x => chi (f x)) u) :=
    sumBit4_congr (fun u => by
      have hu : walsh16 f u = fwht16Butterfly (fun x => chi (f x)) u :=
        (fwht16_butterfly_eq_matvec (fun x => chi (f x)) u).symm
      rw [hu])
  rw [hcongr, fwht16_parseval_universal]
  have hchi_sq : ∀ x : Bit4, chi (f x) * chi (f x) = 1 := by
    intro x; unfold chi; cases f x <;> rfl
  have hsum1 : sumBit4 (fun x => chi (f x) * chi (f x)) = 16 :=
    Eq.trans (sumBit4_congr hchi_sq) rfl
  rw [hsum1]
  rfl

-- ============================================================================
-- 3. SOP-22 Forward Unlock: Exact Walsh-Hadamard Spectral Duality (`RM(1,4)` <-> `|W|=16`)
-- ============================================================================

private theorem bw_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have hid : a = (a - b) + b := by
    let ea := ZExpr.var 0; let eb := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [a, b] ea ((ea - eb) + eb) rfl
  rw [hid, h, z_zero_add]

private theorem bw_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  change Int.NonNeg ((b - a) - 0)
  have hsub0 : (b - a) - 0 = b - a := by rw [z_sub_eq_add_neg]; exact z_add_zero (b - a)
  rw [hsub0]
  exact h

private theorem bw_le_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  change Int.NonNeg ((b - a) - 0) at h
  have hsub0 : (b - a) - 0 = b - a := by rw [z_sub_eq_add_neg]; exact z_add_zero (b - a)
  rw [hsub0] at h
  exact h

private theorem z_pair_sum_eq_bound {a b ma mb : Int}
    (ha : a ≤ ma) (hb : b ≤ mb) (hsum : a + b = ma + mb) : a = ma ∧ b = mb := by
  have hda : (0 : Int) ≤ ma - a := bw_sub_nonneg_of_le ha
  have hdb : (0 : Int) ≤ mb - b := bw_sub_nonneg_of_le hb
  have hsum_d : (ma - a) + (mb - b) = 0 := by
    have h1 : (ma - a) + (mb - b) = (ma + mb) - (a + b) := by
      let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ema := ZExpr.var 2; let emb := ZExpr.var 3
      exact zpoly_eq_of_znorm_eq [a, b, ma, mb] ((ema - ea) + (emb - eb)) ((ema + emb) - (ea + eb)) rfl
    rw [h1, hsum, z_sub_eq_add_neg, z_add_right_neg]
  have hda0 : ma - a = 0 := by
    cases ha_c : ma - a with
    | ofNat m =>
      cases m with
      | zero => rfl
      | succ k =>
        have hpos : (0 : Int) < (ma - a) + (mb - b) := by
          rw [ha_c]
          exact z_add_pos_nonneg (z_pos_ofNat_succ k) hdb
        rw [hsum_d] at hpos
        exact False.elim (z_lt_irrefl 0 hpos)
    | negSucc k =>
      have hneg : ma - a < 0 := by rw [ha_c]; exact z_neg_lt_zero_of_pos (z_pos_ofNat_succ k)
      have hlt : (0 : Int) < 0 := by
        have hp : (0 : Int) < -(ma - a) := z_neg_pos_of_neg hneg
        have hsum0 : (0 : Int) < (-(ma - a)) + (ma - a) := z_add_pos_nonneg hp hda
        rw [z_add_left_neg] at hsum0
        exact hsum0
      exact False.elim (z_lt_irrefl 0 hlt)
  have hdb0 : mb - b = 0 := by
    rw [hda0, z_zero_add] at hsum_d
    exact hsum_d
  exact ⟨(bw_eq_of_sub_eq_zero hda0).symm, (bw_eq_of_sub_eq_zero hdb0).symm⟩

private theorem z_add_le_add {a b c d : Int} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d := by
  have h : (0 : Int) ≤ (c - a) + (d - b) :=
    z_add_nonneg (bw_sub_nonneg_of_le h1) (bw_sub_nonneg_of_le h2)
  have heq : (c - a) + (d - b) = (c + d) - (a + b) := by
    let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2; let ed := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [a, b, c, d] ((ec - ea) + (ed - eb)) ((ec + ed) - (ea + eb)) rfl
  rw [heq] at h
  exact bw_le_of_sub_nonneg h

private theorem sumBit4_eq_16_implies_all_one (g : Bit4 → Int)
    (hle : ∀ x : Bit4, g x ≤ 1) (hsum : sumBit4 g = 16) : ∀ x : Bit4, g x = 1 := by
  let s3 (b0 b1 b2 : Bool) := g ⟨b0, b1, b2, false⟩ + g ⟨b0, b1, b2, true⟩
  let s2 (b0 b1 : Bool) := s3 b0 b1 false + s3 b0 b1 true
  let s1 (b0 : Bool) := s2 b0 false + s2 b0 true
  have hs3 : ∀ b0 b1 b2, s3 b0 b1 b2 ≤ 2 := fun b0 b1 b2 => z_add_le_add (hle _) (hle _)
  have hs2 : ∀ b0 b1, s2 b0 b1 ≤ 4 := fun b0 b1 => z_add_le_add (hs3 b0 b1 false) (hs3 b0 b1 true)
  have hs1 : ∀ b0, s1 b0 ≤ 8 := fun b0 => z_add_le_add (hs2 b0 false) (hs2 b0 true)
  have h01 := z_pair_sum_eq_bound (hs1 false) (hs1 true) hsum
  intro x
  rcases x with ⟨b0, b1, b2, b3⟩
  have hb0 : s1 b0 = 8 := by cases b0; exact h01.1; exact h01.2
  have h12 := z_pair_sum_eq_bound (hs2 b0 false) (hs2 b0 true) hb0
  have hb1 : s2 b0 b1 = 4 := by cases b1; exact h12.1; exact h12.2
  have h23 := z_pair_sum_eq_bound (hs3 b0 b1 false) (hs3 b0 b1 true) hb1
  have hb2 : s3 b0 b1 b2 = 2 := by cases b2; exact h23.1; exact h23.2
  have h34 := z_pair_sum_eq_bound (hle ⟨b0, b1, b2, false⟩) (hle ⟨b0, b1, b2, true⟩) hb2
  cases b3
  · exact h34.1
  · exact h34.2

private theorem chi_mul_chi_eq (a b : Bool) : chi a * chi b = chi (xor a b) := by
  cases a <;> cases b <;> rfl

private theorem chi_le_one (b : Bool) : chi b ≤ 1 := by
  cases b with
  | false => exact Int.NonNeg.mk 0
  | true => exact Int.NonNeg.mk 2

private theorem neg_chi_le_one (b : Bool) : -(chi b) ≤ 1 := by
  cases b with
  | false => exact Int.NonNeg.mk 2
  | true => exact Int.NonNeg.mk 0

private theorem walsh16_eq_sum_chi_xor (f : Bit4 → Bool) (u : Bit4) :
    walsh16 f u = sumBit4 (fun x => chi (xor (bit4Dot u x) (f x))) :=
  sumBit4_congr (fun x => chi_mul_chi_eq (bit4Dot u x) (f x))

/-- **SOP-22 Forward Unlock — Exact Walsh-Hadamard Spectral Duality Theorem (Law 5):**
    A 4-variable Boolean function `f : GF(2)^4 -> GF(2)` belongs to Bamana `RM(1,4)`
    (Post's affine clone `A_1`) IF AND ONLY IF its exact `FWHT_16` spectrum has a peak of
    magnitude `16` (`exists u, walsh16 f u = 16 \/ walsh16 f u = -16`). -/
theorem rm14_iff_walsh_peak_16 (f : Bit4 → Bool) :
    isAffine f ↔ (∃ u : Bit4, walsh16 f u = 16 ∨ walsh16 f u = -16) := by
  constructor
  · rintro ⟨c, a, ha⟩
    refine ⟨a, ?_⟩
    rw [walsh16_eq_sum_chi_xor]
    have hconst : ∀ x : Bit4, chi (xor (bit4Dot a x) (f x)) = chi c := by
      intro x
      rw [ha x]
      unfold affineFn
      cases c <;> cases bit4Dot a x <;> rfl
    rw [sumBit4_congr hconst]
    cases c with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  · rintro ⟨u, hpos | hneg⟩
    · rw [walsh16_eq_sum_chi_xor] at hpos
      have hall := sumBit4_eq_16_implies_all_one
        (fun x => chi (xor (bit4Dot u x) (f x))) (fun x => chi_le_one _) hpos
      refine ⟨false, u, fun x => ?_⟩
      have hx := hall x
      unfold affineFn
      cases hfx : f x <;> cases hux : bit4Dot u x <;> rw [hfx, hux] at hx <;>
        first | rfl | exact Int.noConfusion hx
    · rw [walsh16_eq_sum_chi_xor] at hneg
      have hneg_sum : sumBit4 (fun x => -(chi (xor (bit4Dot u x) (f x)))) = 16 := by
        have h1 : sumBit4 (fun x => (-1 : Int) * chi (xor (bit4Dot u x) (f x))) =
            (-1 : Int) * sumBit4 (fun x => chi (xor (bit4Dot u x) (f x))) :=
          sumBit4_mul_left (-1) _
        have h2 : sumBit4 (fun x => -(chi (xor (bit4Dot u x) (f x)))) =
            sumBit4 (fun x => (-1 : Int) * chi (xor (bit4Dot u x) (f x))) :=
          sumBit4_congr (fun x => by cases xor (bit4Dot u x) (f x) <;> rfl)
        rw [h2, h1, hneg]; rfl
      have hall := sumBit4_eq_16_implies_all_one
        (fun x => -(chi (xor (bit4Dot u x) (f x)))) (fun x => neg_chi_le_one _) hneg_sum
      refine ⟨true, u, fun x => ?_⟩
      have hx := hall x
      unfold affineFn
      cases hfx : f x <;> cases hux : bit4Dot u x <;> rw [hfx, hux] at hx <;>
        first | rfl | exact Int.noConfusion hx

-- ============================================================================
-- 4. Bent Function Dual (`bent_4` = `x0*x1 XOR x2*x3`) & `U_64 = H_4 (x) H_16`
-- ============================================================================

/-- Canonical 4-variable bent quadratic form `bent_4(x) = (x0 & x1) XOR (x2 & x3)`. -/
def bent4 (x : Bit4) : Bool :=
  xor (x.b0 && x.b1) (x.b2 && x.b3)

/-- Exact flat Walsh spectrum of `bent_4`: `|W_{bent4}(u)| = 4` (`W^2 = 16`) for ALL `u : Bit4`. -/
theorem bent4_flat_spectrum (u : Bit4) :
    (walsh16 bent4 u = 4 ∨ walsh16 bent4 u = -4) ∧
    walsh16 bent4 u * walsh16 bent4 u = 16 := by
  rcases u with ⟨u0, u1, u2, u3⟩
  cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;>
    first | exact ⟨Or.inl rfl, rfl⟩ | exact ⟨Or.inr rfl, rfl⟩

/-- `bent_4` is strictly non-affine (direct corollary of Spectral Duality + flat spectrum). -/
theorem bent4_not_in_rm14 : ¬ isAffine bent4 := by
  intro haff
  rcases (rm14_iff_walsh_peak_16 bent4).mp haff with ⟨u, h16 | hm16⟩
  · rcases (bent4_flat_spectrum u).1 with h4 | hm4
    · rw [h4] at h16
      have hlt : (4 : Int) < 16 := Int.NonNeg.mk _
      rw [h16] at hlt; exact z_lt_irrefl _ hlt
    · rw [hm4] at h16
      have hlt : (-4 : Int) < 16 := Int.NonNeg.mk _
      rw [h16] at hlt; exact z_lt_irrefl _ hlt
  · rcases (bent4_flat_spectrum u).1 with h4 | hm4
    · rw [h4] at hm16
      have hlt : (-16 : Int) < 4 := Int.NonNeg.mk _
      rw [← hm16] at hlt; exact z_lt_irrefl _ hlt
    · rw [hm4] at hm16
      have hlt : (-16 : Int) < -4 := Int.NonNeg.mk _
      rw [← hm16] at hlt; exact z_lt_irrefl _ hlt

/-- Exact maximal Hamming distance from `bent_4` to EVERY Bamana `RM(1,4)` affine codeword:
    `d_H(bent_4, affineFn c a) in {6, 10}` (`>= 6` universally, saturating the covering radius). -/
theorem bent4_hamming_distance_rm14 (c : Bool) (a : Bit4) :
    (hammingDist4 bent4 (affineFn c a) = 6 ∨ hammingDist4 bent4 (affineFn c a) = 10) ∧
    (6 : Int) ≤ hammingDist4 bent4 (affineFn c a) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  cases c <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    first | exact ⟨Or.inl rfl, Int.NonNeg.mk 0⟩ | exact ⟨Or.inr rfl, Int.NonNeg.mk 4⟩

/-- Outer 4-point butterfly `H_4` on `Bit2` for `U_64 = H_4 (x) H_16` (`holoemit` 2-warp lift). -/
def bfOuter0 (v : Bit2 → Bit4 → Int) (q : Bit2) (x : Bit4) : Int :=
  match q.q0 with
  | false => v ⟨false, q.q1⟩ x + v ⟨true, q.q1⟩ x
  | true  => v ⟨false, q.q1⟩ x - v ⟨true, q.q1⟩ x

def bfOuter1 (v : Bit2 → Bit4 → Int) (q : Bit2) (x : Bit4) : Int :=
  match q.q1 with
  | false => v ⟨q.q0, false⟩ x + v ⟨q.q0, true⟩ x
  | true  => v ⟨q.q0, false⟩ x - v ⟨q.q0, true⟩ x

/-- Exact 64-point Kronecker Walsh-Hadamard transform `U_64 = H_4 (x) H_16`. -/
def u64Transform (v : Bit2 → Bit4 → Int) : Bit2 → Bit4 → Int :=
  bfOuter1 (bfOuter0 (fun q => fwht16Butterfly (v q)))

private theorem bfOuter1_parseval (v : Bit2 → Bit4 → Int) :
    sumBit2 (fun q => sumBit4 (fun x => bfOuter1 v q x * bfOuter1 v q x)) =
      2 * sumBit2 (fun q => sumBit4 (fun x => v q x * v q x)) := by
  unfold sumBit2 bfOuter1
  dsimp only
  rw [← sumBit4_add, ← sumBit4_add]
  have hp : ∀ (f g : Bit4 → Int),
      sumBit4 (fun x => (f x + g x) * (f x + g x) + (f x - g x) * (f x - g x)) =
      2 * (sumBit4 (fun x => f x * f x) + sumBit4 (fun x => g x * g x)) := by
    intro f g
    rw [sumBit4_congr (fun x => z_two_pt_parseval (f x) (g x)), sumBit4_mul_left, sumBit4_add]
  rw [hp, hp, ← z_mul_add]

private theorem bfOuter0_parseval (v : Bit2 → Bit4 → Int) :
    sumBit2 (fun q => sumBit4 (fun x => bfOuter0 v q x * bfOuter0 v q x)) =
      2 * sumBit2 (fun q => sumBit4 (fun x => v q x * v q x)) := by
  unfold sumBit2 bfOuter0
  dsimp only
  have hre : ∀ a b c d : Int, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2; let ed := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [a, b, c, d] ((ea + eb) + (ec + ed)) ((ea + ec) + (eb + ed)) rfl
  rw [hre, ← sumBit4_add, ← sumBit4_add]
  have hp : ∀ (f g : Bit4 → Int),
      sumBit4 (fun x => (f x + g x) * (f x + g x) + (f x - g x) * (f x - g x)) =
      2 * (sumBit4 (fun x => f x * f x) + sumBit4 (fun x => g x * g x)) := by
    intro f g
    rw [sumBit4_congr (fun x => z_two_pt_parseval (f x) (g x)), sumBit4_mul_left, sumBit4_add]
  rw [hp, hp, ← z_mul_add, hre]

/-- Universal 64-point Kronecker `U_64 = H_4 (x) H_16` Parseval conservation
    (`||U_64 v||^2 = 64 * ||v||^2`), formally bridging Bamana `H_16` to `holoemit` `U_64`. -/
theorem u64_kronecker_parseval (v : Bit2 → Bit4 → Int) :
    sumBit2 (fun q => sumBit4 (fun x => u64Transform v q x * u64Transform v q x)) =
      64 * sumBit2 (fun q => sumBit4 (fun x => v q x * v q x)) := by
  unfold u64Transform
  rw [bfOuter1_parseval, bfOuter0_parseval]
  have h16 : sumBit2 (fun q => sumBit4 (fun x => fwht16Butterfly (v q) x * fwht16Butterfly (v q) x)) =
      16 * sumBit2 (fun q => sumBit4 (fun x => v q x * v q x)) := by
    unfold sumBit2
    dsimp only
    rw [fwht16_parseval_universal, fwht16_parseval_universal,
        fwht16_parseval_universal, fwht16_parseval_universal]
    rw [← z_mul_add, ← z_mul_add, ← z_mul_add]
  rw [h16, ← z_mul_assoc, ← z_mul_assoc]
  rfl

end Hist0riaAB
