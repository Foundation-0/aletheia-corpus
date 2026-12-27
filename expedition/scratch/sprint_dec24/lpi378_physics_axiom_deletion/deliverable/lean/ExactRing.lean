import Lean.Elab.Tactic.Basic

/-!
# A choice-free ring normaliser and ordered-field toolkit

The decision procedures shipped with core Lean (`grind`, `omega`) and most ordered-ring
lemmas depend on the choice principle. This file rebuilds the small part needed here so that
every theorem in `AxiomDeletionPhysics` rests on `propext` and `Quot.sound` at most.

* `xring` proves an identity in any commutative ring by verified normalisation.
* `xlc [c, h; ...]` proves `a = b` from `a - b = c * (l - r) + ...` with `h : l = r`.
* `xle p, [...]` and `xlt p, [...]` prove `a ≤ b` and `a < b` from `b - a = p + ...`.
-/

open Lean.Grind

namespace ExactRing
universe u

section Basic
attribute [local instance] Semiring.natCast
variable {K : Type u} [CommRing K]

theorem add_zero (a : K) : a + 0 = a := Semiring.add_zero a
theorem add_comm (a b : K) : a + b = b + a := Semiring.add_comm a b
theorem add_assoc (a b c : K) : a + b + c = a + (b + c) := Semiring.add_assoc a b c
theorem mul_comm (a b : K) : a * b = b * a := CommSemiring.mul_comm a b
theorem mul_assoc (a b c : K) : a * b * c = a * (b * c) := Semiring.mul_assoc a b c
theorem mul_one (a : K) : a * 1 = a := Semiring.mul_one a
theorem one_mul (a : K) : 1 * a = a := Semiring.one_mul a
theorem mul_add (a b c : K) : a * (b + c) = a * b + a * c := Semiring.left_distrib a b c
theorem add_mul (a b c : K) : (a + b) * c = a * c + b * c := Semiring.right_distrib a b c
theorem zero_mul (a : K) : 0 * a = 0 := Semiring.zero_mul a
theorem mul_zero (a : K) : a * 0 = 0 := Semiring.mul_zero a
theorem neg_add (a : K) : -a + a = 0 := Ring.neg_add_cancel a
theorem sub_def (a b : K) : a - b = a + -b := Ring.sub_eq_add_neg a b
theorem zero_add (a : K) : 0 + a = a := by rw [add_comm, add_zero]
theorem add_neg (a : K) : a + -a = 0 := by rw [add_comm, neg_add]

theorem add_left_comm (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem eq_neg_of_add {a b : K} (h : a + b = 0) : b = -a := by
  rw [← zero_add b, ← neg_add a, add_assoc, h, add_zero]
theorem neg_mul (a b : K) : -a * b = -(a * b) :=
  eq_neg_of_add (by rw [← add_mul, add_neg, zero_mul])
theorem mul_neg (a b : K) : a * -b = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_neg (a : K) : -(-a) = a := (eq_neg_of_add (neg_add a)).symm
theorem neg_add_distrib (a b : K) : -(a + b) = -a + -b :=
  (eq_neg_of_add (by
    rw [add_assoc, add_left_comm b, ← add_assoc, add_neg, zero_add, add_neg])).symm
theorem neg_zero : -(0 : K) = 0 := (eq_neg_of_add (add_zero 0)).symm

/-! ### Integer coefficients -/

/-- The image of an integer, written with natural-number casts only. -/
def ic : Int → K
  | Int.ofNat n => (n : K)
  | Int.negSucc n => -((n + 1 : Nat) : K)

theorem nc_zero : ((0 : Nat) : K) = 0 := (Semiring.ofNat_eq_natCast 0).symm
theorem nc_one : ((1 : Nat) : K) = 1 := (Semiring.ofNat_eq_natCast 1).symm

theorem ic_subNatNat : ∀ m n : Nat, ic (K := K) (Int.subNatNat m n) = (m : K) + -(n : K)
  | m, 0 => by
      have : Int.subNatNat m 0 = Int.ofNat m := by
        unfold Int.subNatNat; rw [Nat.zero_sub, Nat.sub_zero]
      rw [this, nc_zero, neg_zero, add_zero]; rfl
  | 0, n + 1 => by
      have : Int.subNatNat 0 (n + 1) = Int.negSucc n := by
        unfold Int.subNatNat; rw [Nat.sub_zero]
      rw [this, nc_zero, zero_add]; rfl
  | m + 1, n + 1 => by
      have : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
        unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      rw [this, ic_subNatNat m n, Semiring.natCast_add, Semiring.natCast_add,
        neg_add_distrib, nc_one, add_comm (-(n : K)), ← add_assoc, add_assoc (m : K) 1 (-1),
        add_neg, add_zero]

theorem ic_add : ∀ a b : Int, ic (K := K) (a + b) = ic a + ic b
  | Int.ofNat m, Int.ofNat n => Semiring.natCast_add m n
  | Int.ofNat m, Int.negSucc n => ic_subNatNat m (n + 1)
  | Int.negSucc m, Int.ofNat n => (ic_subNatNat n (m + 1)).trans (add_comm _ _)
  | Int.negSucc m, Int.negSucc n => by
      show -((m + n + 1 + 1 : Nat) : K) = -((m + 1 : Nat) : K) + -((n + 1 : Nat) : K)
      rw [← neg_add_distrib, ← Semiring.natCast_add]
      rw [show m + n + 1 + 1 = m + 1 + (n + 1) by
        rw [Nat.add_assoc m n 1, Nat.add_assoc m 1, Nat.add_comm 1 (n + 1), Nat.add_assoc]]

theorem ic_negOfNat : ∀ n : Nat, ic (K := K) (Int.negOfNat n) = -(n : K)
  | 0 => by rw [nc_zero, neg_zero]; exact nc_zero
  | _ + 1 => rfl

theorem ic_mul : ∀ a b : Int, ic (K := K) (a * b) = ic a * ic b
  | Int.ofNat m, Int.ofNat n => Semiring.natCast_mul m n
  | Int.ofNat m, Int.negSucc n => by
      show ic (Int.negOfNat (m * (n + 1))) = (m : K) * -((n + 1 : Nat) : K)
      rw [ic_negOfNat, mul_neg, Semiring.natCast_mul]
  | Int.negSucc m, Int.ofNat n => by
      show ic (Int.negOfNat ((m + 1) * n)) = -((m + 1 : Nat) : K) * (n : K)
      rw [ic_negOfNat, neg_mul, Semiring.natCast_mul]
  | Int.negSucc m, Int.negSucc n => by
      show (((m + 1) * (n + 1) : Nat) : K) = -((m + 1 : Nat) : K) * -((n + 1 : Nat) : K)
      rw [neg_mul, mul_neg, neg_neg, Semiring.natCast_mul]

/-! ### Syntax, normal forms and soundness -/

/-- Reified ring terms. -/
inductive Tm where
  | num (n : Nat) | var (i : Nat)
  | add (a b : Tm) | sub (a b : Tm) | mul (a b : Tm) | neg (a : Tm) | pow (a : Tm) (n : Nat)

/-- A monomial is a sorted list of variable indices with repetition. -/
abbrev Mon := List Nat
/-- A polynomial is a list of integer coefficients with monomials. -/
abbrev Pol := List (Int × Mon)

/-- Atom lookup. -/
def look (ctx : List K) (i : Nat) : K := match ctx, i with
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => look l i

def Tm.val (ctx : List K) : Tm → K
  | num n => OfNat.ofNat n
  | var i => look ctx i
  | add a b => a.val ctx + b.val ctx
  | sub a b => a.val ctx - b.val ctx
  | mul a b => a.val ctx * b.val ctx
  | neg a => -a.val ctx
  | pow a n => a.val ctx ^ n

def monVal (ctx : List K) : Mon → K
  | [] => 1
  | i :: m => look ctx i * monVal ctx m

def polVal (ctx : List K) : Pol → K
  | [] => 0
  | (c, m) :: p => ic c * monVal ctx m + polVal ctx p

def insMon (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: m => bif Nat.ble i j then i :: j :: m else j :: insMon i m

def mulMon : Mon → Mon → Mon
  | [], n => n
  | i :: m, n => insMon i (mulMon m n)

def eqMon : Mon → Mon → Bool
  | [], [] => true
  | i :: m, j :: n => bif Nat.beq i j then eqMon m n else false
  | [], _ :: _ => false
  | _ :: _, [] => false

def ltMon : Mon → Mon → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => bif Nat.beq i j then ltMon m n else Nat.ble i j

def consTerm (c : Int) (m : Mon) (p : Pol) : Pol :=
  match c with
  | Int.ofNat 0 => p
  | Int.ofNat (k + 1) => (Int.ofNat (k + 1), m) :: p
  | Int.negSucc k => (Int.negSucc k, m) :: p

def addTerm (c : Int) (m : Mon) : Pol → Pol
  | [] => consTerm c m []
  | (d, n) :: p =>
    bif eqMon m n then consTerm (c + d) n p
    else bif ltMon m n then consTerm c m ((d, n) :: p)
    else (d, n) :: addTerm c m p

def addPol : Pol → Pol → Pol
  | [], q => q
  | (c, m) :: p, q => addTerm c m (addPol p q)

def scale (c : Int) (m : Mon) : Pol → Pol
  | [] => []
  | (d, n) :: p => addTerm (c * d) (mulMon m n) (scale c m p)

def mulPol : Pol → Pol → Pol
  | [], _ => []
  | (c, m) :: p, q => addPol (scale c m q) (mulPol p q)

def powPol (p : Pol) : Nat → Pol
  | 0 => [(1, [])]
  | n + 1 => mulPol (powPol p n) p

def Tm.norm : Tm → Pol
  | num n => consTerm (Int.ofNat n) [] []
  | var i => [(1, [i])]
  | add a b => addPol a.norm b.norm
  | sub a b => addPol a.norm (scale (-1) [] b.norm)
  | mul a b => mulPol a.norm b.norm
  | neg a => scale (-1) [] a.norm
  | pow a n => powPol a.norm n

theorem insMon_val (ctx : List K) (i : Nat) :
    ∀ m, monVal ctx (insMon i m) = look ctx i * monVal ctx m
  | [] => rfl
  | j :: m => by
      unfold insMon
      cases Nat.ble i j
      · show look ctx j * monVal ctx (insMon i m) = _
        rw [insMon_val ctx i m, mul_left_comm]; rfl
      · rfl

theorem mulMon_val (ctx : List K) (n : Mon) :
    ∀ m, monVal ctx (mulMon m n) = monVal ctx m * monVal ctx n
  | [] => (one_mul _).symm
  | i :: m => by
      show monVal ctx (insMon i (mulMon m n)) = look ctx i * monVal ctx m * _
      rw [insMon_val, mulMon_val ctx n m, mul_assoc]

theorem eqMon_sound : ∀ m n : Mon, eqMon m n = true → m = n
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | i :: m, j :: n, h => by
      unfold eqMon at h
      cases hij : Nat.beq i j with
      | false => rw [hij] at h; exact nomatch h
      | true => rw [hij] at h; rw [Nat.eq_of_beq_eq_true hij, eqMon_sound m n h]

theorem ic_one : ic (K := K) 1 = 1 := nc_one
theorem ic_neg_one : ic (K := K) (-1) = -1 := by
  show -((0 + 1 : Nat) : K) = -1; rw [Nat.zero_add, nc_one]

theorem consTerm_val (ctx : List K) (c : Int) (m : Mon) (p : Pol) :
    polVal ctx (consTerm c m p) = ic c * monVal ctx m + polVal ctx p := by
  match c with
  | Int.ofNat 0 =>
      show polVal ctx p = ((0 : Nat) : K) * _ + _
      rw [nc_zero, zero_mul, zero_add]
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

theorem addTerm_val (ctx : List K) (c : Int) (m : Mon) :
    ∀ p, polVal ctx (addTerm c m p) = ic c * monVal ctx m + polVal ctx p
  | [] => consTerm_val ctx c m []
  | (d, n) :: p => by
      unfold addTerm
      cases h : eqMon m n with
      | true =>
          rw [Bool.cond_true, consTerm_val, eqMon_sound m n h, ic_add, add_mul, add_assoc]; rfl
      | false =>
          rw [Bool.cond_false]
          cases ltMon m n with
          | true => rw [Bool.cond_true, consTerm_val]
          | false =>
              rw [Bool.cond_false]
              show ic d * monVal ctx n + polVal ctx (addTerm c m p) = _
              rw [addTerm_val ctx c m p, add_left_comm]; rfl

theorem addPol_val (ctx : List K) (q : Pol) :
    ∀ p, polVal ctx (addPol p q) = polVal ctx p + polVal ctx q
  | [] => (zero_add _).symm
  | (c, m) :: p => by
      show polVal ctx (addTerm c m (addPol p q)) = _ * _ + polVal ctx p + _
      rw [addTerm_val, addPol_val ctx q p, add_assoc]

theorem scale_val (ctx : List K) (c : Int) (m : Mon) :
    ∀ p, polVal ctx (scale c m p) = ic c * monVal ctx m * polVal ctx p
  | [] => (mul_zero _).symm
  | (d, n) :: p => by
      show polVal ctx (addTerm (c * d) (mulMon m n) (scale c m p)) =
        ic c * monVal ctx m * (ic d * monVal ctx n + polVal ctx p)
      rw [addTerm_val, scale_val ctx c m p, ic_mul, mulMon_val, mul_add, mul_assoc,
        mul_assoc (ic c) (monVal ctx m) (ic d * _), mul_left_comm (ic d)]

theorem mulPol_val (ctx : List K) (q : Pol) :
    ∀ p, polVal ctx (mulPol p q) = polVal ctx p * polVal ctx q
  | [] => (zero_mul _).symm
  | (c, m) :: p => by
      show polVal ctx (addPol (scale c m q) (mulPol p q)) = (_ * _ + polVal ctx p) * _
      rw [addPol_val, scale_val, mulPol_val ctx q p, add_mul]

theorem powPol_val (ctx : List K) (p : Pol) :
    ∀ n, polVal ctx (powPol p n) = polVal ctx p ^ n
  | 0 => by
      show ic 1 * 1 + 0 = _
      rw [ic_one, mul_one, add_zero, Semiring.pow_zero]
  | n + 1 => by
      show polVal ctx (mulPol (powPol p n) p) = _
      rw [mulPol_val, powPol_val ctx p n, Semiring.pow_succ]

theorem Tm.norm_val (ctx : List K) : ∀ t : Tm, polVal ctx t.norm = t.val ctx
  | num n => by
      show polVal ctx (consTerm (Int.ofNat n) [] []) = OfNat.ofNat n
      rw [consTerm_val, Semiring.ofNat_eq_natCast]
      show (n : K) * 1 + 0 = _
      rw [mul_one, add_zero]
  | var i => by
      show ic 1 * (look ctx i * 1) + 0 = _
      rw [ic_one, one_mul, mul_one, add_zero]; rfl
  | add a b => by
      show polVal ctx (addPol a.norm b.norm) = _
      rw [addPol_val, a.norm_val ctx, b.norm_val ctx]; rfl
  | sub a b => by
      show polVal ctx (addPol a.norm (scale (-1) [] b.norm)) = a.val ctx - b.val ctx
      rw [addPol_val, scale_val, a.norm_val ctx, b.norm_val ctx, ic_neg_one, sub_def]
      show _ + -1 * 1 * _ = _
      rw [mul_one, neg_mul, one_mul]
  | mul a b => by
      show polVal ctx (mulPol a.norm b.norm) = _
      rw [mulPol_val, a.norm_val ctx, b.norm_val ctx]; rfl
  | neg a => by
      show polVal ctx (scale (-1) [] a.norm) = -a.val ctx
      rw [scale_val, a.norm_val ctx, ic_neg_one]
      show -1 * 1 * _ = _
      rw [mul_one, neg_mul, one_mul]
  | pow a n => by
      show polVal ctx (powPol a.norm n) = _
      rw [powPol_val, a.norm_val ctx]; rfl

theorem sub_self (a : K) : a - a = 0 := by rw [sub_def, add_neg]
theorem eq_of_sub_zero {a b : K} (h : a - b = 0) : a = b := by
  rw [← add_zero a, ← neg_add b, ← add_assoc, ← sub_def, h, zero_add]

/-- The kernel-evaluated test: does the difference normalise to the empty polynomial? -/
def Tm.check (a b : Tm) : Bool := match (Tm.sub a b).norm with
  | [] => true
  | _ :: _ => false

theorem Tm.sound (ctx : List K) (a b : Tm) (h : Tm.check a b = true) :
    a.val ctx = b.val ctx := by
  apply eq_of_sub_zero
  show (Tm.sub a b).val ctx = 0
  rw [← Tm.norm_val]
  unfold Tm.check at h
  cases hn : (Tm.sub a b).norm with
  | nil => rfl
  | cons x p => rw [hn] at h; exact nomatch h

end Basic

/-! ### The tactics -/

open Lean Meta Elab Tactic in
/-- Reify a ring term over a growing table of atoms. -/
partial def reify (e : Expr) : StateT (Array Expr) MetaM Expr := do
  let atom : StateT (Array Expr) MetaM Expr := do
    let s ← get
    for h : i in [0:s.size] do
      if ← withReducible <| isDefEq s[i] e then
        return mkApp (mkConst ``Tm.var) (mkRawNatLit i)
    set (s.push e)
    return mkApp (mkConst ``Tm.var) (mkRawNatLit s.size)
  let bin (c : Name) (a b : Expr) : StateT (Array Expr) MetaM Expr := do
    return mkApp2 (mkConst c) (← reify a) (← reify b)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin ``Tm.add a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => bin ``Tm.sub a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin ``Tm.mul a b
  | (``Neg.neg, #[_, _, a]) => return mkApp (mkConst ``Tm.neg) (← reify a)
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
      match (← instantiateMVars n).nat? with
      | some k => return mkApp2 (mkConst ``Tm.pow) (← reify a) (mkRawNatLit k)
      | none => atom
  | (``OfNat.ofNat, #[_, n, _]) =>
      match n.rawNatLit? with
      | some k => return mkApp (mkConst ``Tm.num) (mkRawNatLit k)
      | none => atom
  | _ => atom

open Lean Meta Elab Tactic in
/-- Prove an identity in a commutative ring. The certificate is evaluated by the kernel. -/
elab "xring" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← Core.betaReduce (← instantiateMVars (← g.getType))
  let some (α, a, b) := t.consumeMData.eq? | throwError "xring: the goal is not an equation"
  let .sort (.succ u) ← whnf (← inferType α) | throwError "xring: unexpected universe"
  let inst ← synthInstance (mkApp (mkConst ``Lean.Grind.CommRing [u]) α)
  let ((ta, tb), atoms) ← (do return (← reify a, ← reify b)).run #[]
  let ctx ← mkListLit α atoms.toList
  let chk := mkApp2 (mkConst ``Tm.check) ta tb
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) chk)
  unless r.isConstOf ``Bool.true do throwError "xring: the two sides differ{indentExpr t}"
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  g.assign (mkAppN (mkConst ``Tm.sound [u]) #[α, inst, ctx, ta, tb, refl])
  replaceMainGoal []

section Combine
variable {K : Type u} [CommRing K]

theorem comb_cons {l r s : K} (c : K) (h : l = r) (hs : s = 0) : c * (l - r) + s = 0 := by
  rw [h, hs, sub_self, mul_zero, add_zero]
theorem eq_comb {a b s : K} (hs : s = 0) (h : a - b = s) : a = b :=
  eq_of_sub_zero (h.trans hs)

end Combine

section Order
set_option linter.unusedSectionVars false
open Std
variable {K : Type u} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

theorem le_iff {a b : K} : a ≤ b ↔ 0 ≤ b - a := by
  have h := OrderedAdd.add_le_left_iff (a := a) (b := b) (-a)
  rw [add_neg, ← sub_def] at h; exact h
theorem lt_def {a b : K} : a < b ↔ a ≤ b ∧ ¬b ≤ a := LawfulOrderLT.lt_iff a b
theorem le_refl (a : K) : a ≤ a := IsPreorder.le_refl a
theorem le_of_eq {a b : K} (h : a = b) : a ≤ b := h ▸ le_refl a
theorem le_trans {a b c : K} (h : a ≤ b) (k : b ≤ c) : a ≤ c := IsPreorder.le_trans a b c h k
theorem le_antisymm {a b : K} (h : a ≤ b) (k : b ≤ a) : a = b :=
  IsPartialOrder.le_antisymm a b h k
theorem le_total (a b : K) : a ≤ b ∨ b ≤ a := IsLinearPreorder.le_total a b
theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := (lt_def.1 h).1
theorem lt_irrefl (a : K) : ¬a < a := fun h => (lt_def.1 h).2 (le_refl a)
theorem not_le_of_lt {a b : K} (h : a < b) : ¬b ≤ a := (lt_def.1 h).2
theorem ne_of_gt {a b : K} (h : a < b) : b ≠ a := fun e => lt_irrefl a (e ▸ h)
theorem lt_of_le_of_ne {a b : K} (h : a ≤ b) (n : a ≠ b) : a < b :=
  lt_def.2 ⟨h, fun k => n (le_antisymm h k)⟩
theorem lt_of_lt_of_le {a b c : K} (h : a < b) (k : b ≤ c) : a < c :=
  lt_def.2 ⟨le_trans (le_of_lt h) k, fun q => (lt_def.1 h).2 (le_trans k q)⟩
theorem lt_of_le_of_lt {a b c : K} (h : a ≤ b) (k : b < c) : a < c :=
  lt_def.2 ⟨le_trans h (le_of_lt k), fun q => (lt_def.1 k).2 (le_trans q h)⟩
theorem lt_of_not_le {a b : K} (h : ¬b ≤ a) : a < b :=
  lt_def.2 ⟨(le_total a b).resolve_right h, h⟩
theorem lt_iff {a b : K} : a < b ↔ 0 < b - a := by
  have e : (0 : K) - (b - a) = a - b := by xring
  constructor
  · intro h
    refine lt_def.2 ⟨le_iff.1 (le_of_lt h), fun k => (lt_def.1 h).2 (le_iff.2 ?_)⟩
    rw [← e]; exact le_iff.1 k
  · intro h
    refine lt_def.2 ⟨le_iff.2 (le_of_lt h), fun k => (lt_def.1 h).2 (le_iff.2 ?_)⟩
    rw [e]; exact le_iff.1 k

theorem add_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  refine le_trans ha (le_iff.2 ?_)
  rw [show a + b - a = b by xring]; exact hb
theorem add_pos_of_pos {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  refine lt_of_lt_of_le ha (le_iff.2 ?_)
  rw [show a + b - a = b by xring]; exact hb
theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb
theorem one_pos : (0 : K) < 1 := OrderedRing.zero_lt_one
theorem two_pos : (0 : K) < 2 := by
  rw [show (2 : K) = 1 + 1 by xring]; exact add_pos_of_pos one_pos (le_of_lt one_pos)
theorem neg_nonneg {a : K} (h : a ≤ 0) : 0 ≤ -a := by
  rw [show -a = 0 - a by xring]; exact le_iff.1 h
theorem neg_pos {a : K} (h : a < 0) : 0 < -a := by
  rw [show -a = 0 - a by xring]; exact lt_iff.1 h
theorem nonpos_of_neg {a : K} (h : 0 ≤ -a) : a ≤ 0 :=
  le_iff.2 (by rw [show 0 - a = -a by xring]; exact h)

theorem le_comb {a b p s : K} (hp : 0 ≤ p) (hs : s = 0) (h : b - a = p + s) : a ≤ b :=
  le_iff.2 (by rw [h, hs, add_zero]; exact hp)
theorem lt_comb {a b p s : K} (hp : 0 < p) (hs : s = 0) (h : b - a = p + s) : a < b :=
  lt_iff.2 (by rw [h, hs, add_zero]; exact hp)

variable [DecidableLE K]

theorem lt_or_le (a b : K) : a < b ∨ b ≤ a :=
  if h : b ≤ a then .inr h else .inl (lt_of_not_le h)
theorem eq_or_ne (a b : K) : a = b ∨ a ≠ b :=
  if h : a ≤ b then
    if k : b ≤ a then .inl (le_antisymm h k) else .inr fun e => k (e ▸ le_refl b)
  else .inr fun e => h (e ▸ le_refl a)
theorem lt_or_gt_of_ne {a b : K} (h : a ≠ b) : a < b ∨ b < a :=
  (le_total a b).imp (lt_of_le_of_ne · h) (lt_of_le_of_ne · h.symm)

theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases eq_or_ne 0 a with h | h
  · rw [← h, zero_mul]; exact le_refl 0
  rcases eq_or_ne 0 b with k | k
  · rw [← k, mul_zero]; exact le_refl 0
  exact le_of_lt (mul_pos (lt_of_le_of_ne ha h) (lt_of_le_of_ne hb k))
theorem mul_self_pos {a : K} (h : a ≠ 0) : 0 < a * a := by
  rcases lt_or_gt_of_ne h with k | k
  · rw [show a * a = -a * -a by xring]; exact mul_pos (neg_pos k) (neg_pos k)
  · exact mul_pos k k
theorem mul_self_nonneg (a : K) : 0 ≤ a * a := by
  rcases eq_or_ne a 0 with h | h
  · rw [h, zero_mul]; exact le_refl 0
  · exact le_of_lt (mul_self_pos h)
theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have := mul_pos (mul_self_pos ha) (mul_self_pos hb)
  rw [show a * a * (b * b) = a * b * (a * b) by xring, h, zero_mul] at this
  exact lt_irrefl 0 this
theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases eq_or_ne a 0 with k | k
  · exact .inl k
  rcases eq_or_ne b 0 with l | l
  · exact .inr l
  exact absurd h (mul_ne_zero k l)
theorem eq_zero_of_mul_self {a : K} (h : a * a ≤ 0) : a = 0 := by
  rcases eq_or_ne a 0 with k | k
  · exact k
  · exact absurd h (not_le_of_lt (mul_self_pos k))
theorem pos_of_mul_pos {a b : K} (ha : 0 < a) (h : 0 < a * b) : 0 < b := by
  rcases lt_or_le 0 b with k | k
  · exact k
  · exact absurd (le_comb (mul_nonneg (le_of_lt ha) (neg_nonneg k)) rfl
      (show 0 - a * b = a * -b + 0 by xring)) (not_le_of_lt h)
theorem nonneg_of_mul_nonneg {a b : K} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  rcases lt_or_le b 0 with k | k
  · exact absurd (lt_comb (mul_pos ha (neg_pos k)) rfl
      (show 0 - a * b = a * -b + 0 by xring)) (fun q => not_le_of_lt q h)
  · exact k
theorem zero_of_add_zero {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) : a = 0 :=
  le_antisymm (le_comb hb (comb_cons (-1) h rfl)
    (show 0 - a = b + (-1 * (a + b - 0) + 0) by xring)) ha

end Order

/-- `[c₁, h₁; c₂, h₂]` denotes the combination `c₁ * (l₁ - r₁) + (c₂ * (l₂ - r₂) + 0)`. -/
syntax xcomb := "[" sepBy(term:max " • " term, "; ") "]"

open Lean in
def combTerm : TSyntax ``xcomb → MacroM (TSyntax `term)
  | `(xcomb| [ $[$cs:term • $hs:term];* ]) => do
      let mut acc ← `(rfl)
      for (c, h) in (cs.zip hs).reverse do
        acc ← `(comb_cons $c $h $acc)
      return acc
  | _ => Macro.throwUnsupported

macro "xlc " c:xcomb : tactic => do
  `(tactic| (refine eq_comb $(← combTerm c) ?_; xring))
macro "xle " p:term " using " c:xcomb : tactic => do
  `(tactic| (refine le_comb $p $(← combTerm c) ?_; xring))
macro "xlt " p:term " using " c:xcomb : tactic => do
  `(tactic| (refine lt_comb $p $(← combTerm c) ?_; xring))
macro "xle " p:term : tactic => `(tactic| (refine le_comb $p rfl ?_; xring))
macro "xlt " p:term : tactic => `(tactic| (refine lt_comb $p rfl ?_; xring))

end ExactRing
