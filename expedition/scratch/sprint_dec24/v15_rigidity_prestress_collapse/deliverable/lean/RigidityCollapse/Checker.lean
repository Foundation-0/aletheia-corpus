import RigidityCollapse.Embed
import RigidityCollapse.Cusp
import RigidityCollapse.Toppling
/-
Certificates as plain data, checkers that list every fault, and soundness: an empty fault list implies the
mathematical claim. Claims about frameworks, columns and the cusp hold over every ordered field, so they apply to
real coordinates.
-/
open Lean.Grind Std
set_option linter.unusedSectionVars false

namespace RigidityCollapse

/-- Faults a checker can report. -/
inductive Tag where
  | zeroLength | flexNotMotion | stressUnbalanced | motionsDependent | stressesDependent
  | motionsIncomplete | stressesIncomplete | countMismatch
  | noFlex | prestressUnbalanced | memberSign | notTriangular | factorMismatch | pivotNotPositive
  | weightNotPositive | squareMismatch | affineKernelOpen | conicOpen
  | parameterNotPositive | shapeZero | shapeEnergy
  | regionMismatch | rootWrong | rootOrder | energyMismatch | signMismatch
  | massNotPositive | stepNotPositive | removedMemberLoaded | removedSupportLoaded | restored | supportPulls
  | startMoving | horizontalImpulse | baseNotLevel | baseMomentOpen | stateMismatch
  | notInvolution | frameNotMirrored | stateNotMirrored | cutsNotMirrored
  | supportInside | balanceMismatch | momentMismatch | releaseMismatch
  | limitExceeded | momentOpen | priceInfeasible | totalMismatch | notLeast
  | notStopped | notShortest | tiltMismatch | tiltExceeded | notLatest
  deriving DecidableEq, Repr

/-- Report `t` unless `b` holds. -/
def need (b : Bool) (t : Tag) : List Tag := if b then [] else [t]

theorem need_nil {b : Bool} {t : Tag} : need b t = [] ↔ b = true := by cases b <;> simp [need]

/-- Test a property on every element of a finite type. -/
def every {α : Type} [Enum α] (p : α → Bool) : Bool := (Enum.elems : List α).all p

theorem every_iff {α : Type} [Enum α] {p : α → Bool} : every p = true ↔ ∀ a, p a = true := by
  unfold every; rw [List.all_eq_true]
  exact ⟨fun h a => h a (Enum.complete a), fun h a _ => h a⟩

/-- Compare two functions on a finite type. -/
def same {α : Type} [Enum α] (f g : α → Rat) : Bool := every fun a => decide (f a = g a)

theorem same_iff {α : Type} [Enum α] {f g : α → Rat} : same f g = true ↔ ∀ a, f a = g a := by
  unfold same; rw [every_iff]; exact ⟨fun h a => of_decide_eq_true (h a), fun h a => decide_eq_true (h a)⟩

abbrev Vec (n : Nat) := Vector Rat n
/-- One vector in `d` dimensions for each of `n` joints. -/
abbrev Cfg (n d : Nat) := Vector (Vec d) n
def Cfg.fn {n d : Nat} (c : Cfg n d) : Fin n × Fin d → Rat := fun x => (c.get x.1).get x.2
abbrev Ends (n e : Nat) := Vector (Fin n × Fin n) e
def Ends.graph {n e : Nat} (v : Ends n e) : Graph (Fin n) (Fin e) := ⟨fun k => (v.get k).1, fun k => (v.get k).2⟩

/-- `1` when the indices agree. -/
def delta {α : Type} [DecidableEq α] (a b : α) : Rat := if b = a then 1 else 0

/-! ### First-order rigidity -/

structure RigidityCert (d n e m s : Nat) where
  ends : Ends n e
  pos : Cfg n d
  flex : Vector (Cfg n d) m
  stress : Vector (Vec e) s
  dualTriv : Vector (Vector (Cfg n d) d) d
  dualFlex : Vector (Cfg n d) m
  dualStress : Vector (Vec e) s
  inverse : Vector (Vector (Vec e) d) n
  flexes : Nat
  stresses : Nat
  index : Int

namespace RigidityCert
variable {d n e m s : Nat} (c : RigidityCert d n e m s)

def f : Fin m → Fin n × Fin d → Rat := fun i => (c.flex.get i).fn
def z : Fin s → Fin e → Rat := fun j => (c.stress.get j).get
def f' : Pair d ⊕ Fin m → Fin n × Fin d → Rat :=
  Sum.elim (fun k => ((c.dualTriv.get k.1.1).get k.1.2).fn) fun i => (c.dualFlex.get i).fn
def z' : Fin s → Fin e → Rat := fun j => (c.dualStress.get j).get
def X : Fin n × Fin d → Fin e → Rat := fun x => ((c.inverse.get x.1).get x.2).get

def faults : List Tag :=
  need (every fun k => decide (len2 c.ends.graph c.pos.fn k ≠ 0)) .zeroLength ++
  need (every fun i => same (app (rig c.ends.graph c.pos.fn) (c.f i)) fun _ => 0) .flexNotMotion ++
  need (every fun j => same (app (tr (rig c.ends.graph c.pos.fn)) (c.z j)) fun _ => 0) .stressUnbalanced ++
  need (every fun i => same (fun j => dot (c.f' i) (Sum.elim (triv c.pos.fn) c.f j)) (delta i)) .motionsDependent ++
  need (every fun i => same (fun j => dot (c.z' i) (c.z j)) (delta i)) .stressesDependent ++
  need (every fun x => same (fun y => (sum fun k => c.X x k * rig c.ends.graph c.pos.fn k y)
    + sum fun i => Sum.elim (triv c.pos.fn) c.f i x * c.f' i y) (delta x)) .motionsIncomplete ++
  need (every fun k => same (fun l => (sum fun x => c.X x k * rig c.ends.graph c.pos.fn l x)
    + sum fun j => c.z j k * c.z' j l) (delta k)) .stressesIncomplete ++
  need (decide (c.flexes = m ∧ c.stresses = s ∧
    c.index = (d * n : Nat) - (e : Int) - (d * (d + 1) / 2 : Nat))) .countMismatch

/-- The exact numbers of flexes and self-stresses over every ordered field, and the Maxwell-Calladine count. -/
def Claim : Prop :=
  (∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (φ : Rat → K), Emb φ →
    Flexes c.ends.graph (fun x => φ (c.pos.fn x)) c.flexes ∧
    Stresses c.ends.graph (fun x => φ (c.pos.fn x)) c.stresses) ∧
  (c.flexes : Int) - c.stresses = c.index

theorem proof (h : c.faults = []) :
    RigidityProof c.ends.graph c.pos.fn c.f c.z c.f' c.z' c.X ∧ c.flexes = m ∧ c.stresses = s ∧
      c.index = (d * n : Nat) - (e : Int) - (d * (d + 1) / 2 : Nat) := by
  simp only [faults, List.append_eq_nil_iff, need_nil, every_iff, same_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨⟨h2, h3, h4, h5, h6, h7⟩, h8⟩

theorem sound (h : c.faults = []) : c.Claim := by
  obtain ⟨P, m0, s0, i0⟩ := c.proof h
  have q : ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (φ : Rat → K),
      Emb φ → Flexes c.ends.graph (fun x => φ (c.pos.fn x)) c.flexes ∧
        Stresses c.ends.graph (fun x => φ (c.pos.fn x)) c.stresses := by
    intro K _ _ _ _ _ _ φ E
    have := (P.map E).count
    rw [card_fin, card_fin] at this
    rw [m0, s0]; exact this
  refine ⟨q, ?_⟩
  have r := q Rat _ emb_id
  have l := maxwell_calladine P.faithful r.1 r.2
  rw [card_fin, card_fin] at l
  omega

end RigidityCert

/-! ### Prestress on the flexes -/

structure PrestressCert (d n e m s : Nat) where
  frame : RigidityCert d n e m s
  kind : Vector Member e
  prestress : Vec e
  stable : Bool
  low : Vector (Vec m) m
  pivots : Vec m

def signOkB {e : Nat} (kind : Vector Member e) (w : Vec e) : Bool := every fun k => match kind.get k with
  | .bar => true
  | .cable => decide (0 ≤ w.get k)
  | .strut => decide (w.get k ≤ 0)

theorem signOkB_sound {e : Nat} {kind : Vector Member e} {w : Vec e} (h : signOkB kind w = true) :
    SignOk kind.get w.get := by
  intro k
  have := every_iff.1 h k
  revert this
  cases kind.get k <;> simp

namespace PrestressCert
variable {d n e m s : Nat} (c : PrestressCert d n e m s)

/-- Mutual energies of the flexes, with reversed sign when instability is claimed. -/
def gram : Fin m → Fin m → Rat := fun i j =>
  (if c.stable then 1 else -1) * bilin c.frame.ends.graph c.prestress.get (c.frame.f i) (c.frame.f j)
def lowFn : Fin m → Fin m → Rat := fun i j => (c.low.get i).get j

def faults : List Tag :=
  c.frame.faults ++
  need (decide (0 < m)) .noFlex ++
  need (same (app (tr (rig c.frame.ends.graph c.frame.pos.fn)) c.prestress.get) fun _ => 0) .prestressUnbalanced ++
  need (signOkB c.kind c.prestress) .memberSign ++
  need (every fun i => every fun k => decide (c.lowFn i i = 1 ∧ (i < k → c.lowFn i k = 0))) .notTriangular ++
  need (every fun i => same (c.gram i) fun j => sum fun k => c.lowFn i k * c.pivots.get k * c.lowFn j k)
    .factorMismatch ++
  need (every fun k => decide (0 < c.pivots.get k)) .pivotNotPositive

/-- The framework has a flex. If `stable`, the prestress stabilizes it, no first-order motion that is not trivial
extends to second order, and pinned placements near `p` with the same lengths equal `p`. Otherwise the prestress
destabilizes it. Over every ordered field. -/
def Claim : Prop :=
  0 < c.frame.flexes ∧ SignOk c.kind.get c.prestress.get ∧
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (φ : Rat → K), Emb φ →
    let p : Fin n × Fin d → K := fun x => φ (c.frame.pos.fn x)
    let w : Fin e → K := fun k => φ (c.prestress.get k)
    Flexes c.frame.ends.graph p c.frame.flexes ∧
    if c.stable then
      Stabilizes c.frame.ends.graph p w ∧
      (∀ v a, SecondOrder c.frame.ends.graph p v a → Triv p v) ∧
      ∀ Pin : Fin n × Fin d → Prop, (∀ v, Triv p v → (∀ x, Pin x → v x = 0) → ∀ x, v x = 0) →
        ∃ r, 0 < r ∧ ∀ q : Fin n × Fin d → K, (∀ x, Pin x → q x = p x) →
          (∀ k, len2 c.frame.ends.graph q k = len2 c.frame.ends.graph p k) →
          size2 (fun x => q x - p x) < r → ∀ x, q x = p x
    else Destabilizes c.frame.ends.graph p w

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, every_iff, same_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨P, m0, s0, i0⟩ := c.frame.proof h1
  have L : LDL c.gram c.lowFn c.pivots.get := ⟨fun i => (h5 i i).1, fun i k => (h5 i k).2, h6⟩
  refine ⟨by omega, signOkB_sound h4, ?_⟩
  intro K _ _ _ _ _ _ φ E
  have Q := P.map E
  have hw : Stress c.frame.ends.graph (fun x => φ (c.frame.pos.fn x)) fun k => φ (c.prestress.get k) := E.stress h3
  have fl := ((c.frame.sound h1).1 K φ E).1
  have LK := E.ldl L
  have hD : ∀ k, 0 < φ (c.pivots.get k) := fun k => E.pos _ (h7 k)
  refine ⟨fl, ?_⟩
  cases hs : c.stable
  · -- the certificate is for the reversed stress
    have g : (fun i j => φ (c.gram i j)) = fun i j => bilin c.frame.ends.graph (fun k => -φ (c.prestress.get k))
        (fun x => φ (c.frame.f i x)) fun x => φ (c.frame.f j x) := funext fun i => funext fun j => by
      unfold gram
      rw [hs, E.mul, E.bilin]
      simp only [Bool.false_eq_true, ite_false]
      rw [E.neg, E.one]
      unfold bilin; rw [← mul_sum]; exact sum_congr fun k => by grind
    rw [g] at LK
    have S := stabilizes_of_gram Q.faithful Q.motions.basis (stress_neg hw) (LK.posDef hD)
    have := destabilizes_neg_iff.2 S
    simp only [Bool.false_eq_true, ite_false]
    rwa [show (fun k => - -φ (c.prestress.get k)) = fun k => φ (c.prestress.get k) from funext fun k => by grind] at this
  · have g : (fun i j => φ (c.gram i j)) = fun i j => bilin c.frame.ends.graph (fun k => φ (c.prestress.get k))
        (fun x => φ (c.frame.f i x)) fun x => φ (c.frame.f j x) := funext fun i => funext fun j => by
      unfold gram
      rw [hs, E.mul, E.bilin]
      simp only [ite_true]
      rw [E.one]; grind
    rw [g] at LK
    have S := stabilizes_of_gram Q.faithful Q.motions.basis hw (LK.posDef hD)
    simp only [ite_true]
    exact ⟨S, fun v a => second_order_rigid S, fun Pin pins => local_rigid Q.faithful Q.motions.basis hw LK hD pins⟩

end PrestressCert

/-! ### Global rigidity of tensegrities -/

structure GlobalCert (d n e r : Nat) where
  ends : Ends n e
  pos : Cfg n d
  kind : Vector Member e
  prestress : Vec e
  weights : Vec r
  squares : Vector (Vec n) r
  lift : Vector (Vec r) n
  affine0 : Vec n
  affine : Vector (Vec n) d
  conic : Vector (Vector (Vec e) d) d

namespace GlobalCert
variable {d n e r : Nat} (c : GlobalCert d n e r)

def faults : List Tag :=
  need (same (app (tr (rig c.ends.graph c.pos.fn)) c.prestress.get) fun _ => 0) .prestressUnbalanced ++
  need (signOkB c.kind c.prestress) .memberSign ++
  need (every fun k => decide (0 < c.weights.get k)) .weightNotPositive ++
  need (every fun i => same (stressMatrix c.ends.graph c.prestress.get i) fun j =>
    sum fun k => c.weights.get k * ((c.squares.get k).get i * (c.squares.get k).get j)) .squareMismatch ++
  need (every fun i => same (fun j => (sum fun k => (c.lift.get i).get k * (c.squares.get k).get j)
    + sum fun b : Option (Fin d) => b.elim 1 (fun b => c.pos.fn (i, b)) * b.elim (c.affine0.get j) fun b => (c.affine.get b).get j)
    (delta i)) .affineKernelOpen ++
  need (every fun ab : Fin d × Fin d => same (fun xy : Fin d × Fin d => 2 * sum fun k =>
      if c.prestress.get k = 0 then 0 else ((c.conic.get ab.1).get ab.2).get k *
        (diff c.ends.graph c.pos.fn k xy.1 * diff c.ends.graph c.pos.fn k xy.2))
    fun xy => delta ab.1 xy.1 * delta ab.2 xy.2 + delta ab.2 xy.1 * delta ab.1 xy.2) .conicOpen

/-- Every admissible placement in every dimension, over every ordered field, is congruent to the given one. -/
def Claim : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (φ : Rat → K), Emb φ →
    let p : Fin n × Fin d → K := fun x => φ (c.pos.fn x)
    ∀ (D : Nat) (q : Fin n × Fin D → K), Admissible c.ends.graph c.kind.get p q → ∀ i j,
      (sum fun a => (q (i, a) - q (j, a)) * (q (i, a) - q (j, a)))
        = sum fun a => (p (i, a) - p (j, a)) * (p (i, a) - p (j, a))

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, every_iff, same_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  intro K _ _ _ _ _ _ φ E p D q a i j
  have s : SignOk c.kind.get fun k => φ (c.prestress.get k) := fun k => by
    have := signOkB_sound h2 k
    revert this
    cases c.kind.get k <;> simp only <;> intro t
    · trivial
    · have := E.le t; rwa [E.zero] at this
    · have := E.le t; rwa [E.zero] at this
  refine global_congruent (g := fun k => φ (c.weights.get k)) (z := fun k i => φ ((c.squares.get k).get i))
    (h0 := fun j => φ (c.affine0.get j)) (h := fun b j => φ ((c.affine.get b).get j))
    (E.stress h1) s (fun i j => ?_) (fun k => E.pos _ (h3 k)) (fun y hy i => ?_) (fun M sym hM a b => ?_) a i j
  · have := congrArg φ (h4 i j)
    rw [E.sum] at this
    rw [sum_congr fun k => by rw [← E.mul, ← E.mul], ← this]
    unfold stressMatrix
    rw [E.sum]
    exact sum_congr fun k => by rw [E.mul, E.mul, E.sub, E.sub, E.delta, E.delta, E.delta, E.delta]
  · have id : ∀ j, (sum fun k => φ ((c.lift.get i).get k) * φ ((c.squares.get k).get j))
        + (sum fun b : Option (Fin d) => φ (b.elim 1 fun b => c.pos.fn (i, b))
          * φ (b.elim (c.affine0.get j) fun b => (c.affine.get b).get j)) = if j = i then 1 else 0 := fun j => by
      have := congrArg φ (h5 i j)
      rw [E.add, E.sum, E.sum] at this
      unfold delta at this
      rw [E.delta] at this
      rw [← this]
      exact congr (congrArg _ (sum_congr fun k => (E.mul _ _).symm)) (sum_congr fun b => (E.mul _ _).symm)
    have := resolve (A := fun k j => φ ((c.squares.get k).get j)) id y
    rw [this, sum_eq_zero fun k => by rw [show dot (fun j => φ ((c.squares.get k).get j)) y = 0 from hy k]; grind,
      sum_option]
    simp only [Option.elim]
    rw [E.one, sum_congr (g := fun b => dot (fun j => φ ((c.affine.get b).get j)) y * p (i, b)) fun b => by grind]
    grind
  · -- expand `M a b` over the stressed members
    have id : ∀ x y, 2 * (sum fun k => (if c.prestress.get k = 0 then 0 else φ (((c.conic.get a).get b).get k) *
        (diff c.ends.graph p k x * diff c.ends.graph p k y)))
        = (if x = a then 1 else 0) * (if y = b then 1 else 0) + (if x = b then 1 else 0) * if y = a then 1 else 0 := by
      intro x y
      have := congrArg φ (h6 (a, b) (x, y))
      have two : φ 2 = 2 := by have := E.add 1 1; rw [E.one] at this; rw [show (2 : Rat) = 1 + 1 by grind, this]; grind
      rw [E.mul, two, E.sum, E.add, E.mul, E.mul] at this
      unfold delta at this
      rw [E.delta, E.delta, E.delta, E.delta] at this
      rw [← this]
      refine congrArg _ (sum_congr fun k => ?_)
      rw [apply_if φ, E.zero, E.mul, E.mul]
      have dd := E.diff c.ends.graph c.pos.fn k
      rw [show diff c.ends.graph p k x = φ (diff c.ends.graph c.pos.fn k x) from (congrFun dd x).symm,
        show diff c.ends.graph p k y = φ (diff c.ends.graph c.pos.fn k y) from (congrFun dd y).symm]
    have big : (sum fun x => sum fun y => M x y * (2 * (sum fun k => (if c.prestress.get k = 0 then 0 else
        φ (((c.conic.get a).get b).get k) * (diff c.ends.graph p k x * diff c.ends.graph p k y))))) = 0 := by
      rw [sum_congr (g := fun x => sum fun k => (if c.prestress.get k = 0 then 0 else
        2 * φ (((c.conic.get a).get b).get k)) * (diff c.ends.graph p k x * sum fun y => M x y * diff c.ends.graph p k y))
        fun x => by
          rw [sum_congr (g := fun y => sum fun k => (if c.prestress.get k = 0 then 0 else
            2 * φ (((c.conic.get a).get b).get k)) * (diff c.ends.graph p k x * (M x y * diff c.ends.graph p k y)))
            fun y => by
              rw [show ∀ t : K, M x y * (2 * t) = (2 * M x y) * t from fun t => by grind, ← mul_sum]
              exact sum_congr fun k => by split <;> grind, sum_comm]
          exact sum_congr fun k => by rw [mul_sum, mul_sum], sum_comm]
      refine sum_eq_zero fun k => ?_
      rw [mul_sum]
      by_cases z : c.prestress.get k = 0
      · simp only [z, ite_true]; grind
      · rw [hM k (E.ne z)]; grind
    rw [sum_congr (g := fun x => (if x = a then M x b else 0) + if x = b then M x a else 0) fun x => by
      rw [sum_congr (g := fun y => (if y = b then (if x = a then M x y else 0) else 0)
        + if y = a then (if x = b then M x y else 0) else 0) fun y => by
          rw [id]; split <;> split <;> split <;> split <;> grind, sum_add,
        sum_ite_eq b fun y => if x = a then M x y else 0, sum_ite_eq a fun y => if x = b then M x y else 0],
      sum_add, sum_ite_eq a fun x => M x b, sum_ite_eq b fun x => M x a] at big
    have := sym a b
    grind

end GlobalCert

/-! ### Columns -/

namespace Emb
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] {φ : Rat → K}
variable (E : Emb φ)
include E

theorem inv (a : Rat) : φ a⁻¹ = (φ a)⁻¹ := by
  by_cases h : a = 0
  · subst h; rw [show (0 : Rat)⁻¹ = 0 by grind, E.zero]; grind
  · have := E.ne h
    have e := E.mul a a⁻¹
    rw [show a * a⁻¹ = 1 by grind, E.one] at e
    grind

theorem div (a b : Rat) : φ (a / b) = φ a / φ b := by
  rw [show a / b = a * b⁻¹ by grind, E.mul, E.inv]; grind

theorem two : φ 2 = 2 := by have := E.add 1 1; rw [E.one, show (1 : Rat) + 1 = 2 by grind] at this; grind
theorem three : φ 3 = 3 := by
  have := E.add 2 1; rw [E.one, E.two, show (2 : Rat) + 1 = 3 by grind] at this; grind
theorem four : φ 4 = 4 := by
  have := E.add 3 1; rw [E.one, E.three, show (3 : Rat) + 1 = 4 by grind] at this; grind

theorem column (k L P : Rat) (n : Nat) (z x : Nat → Rat) : φ (column k L P n z x)
    = RigidityCollapse.column (φ k) (φ L) (φ P) n (fun j => φ (z j)) fun j => φ (x j) := by
  unfold RigidityCollapse.column bending slope
  rw [E.sub, E.mul, E.mul, E.div, E.div, E.mul, E.mul, E.mul, E.two, E.sum, E.sum]
  refine congr (congrArg _ (congrArg _ (sum_congr fun j => ?_))) (congrArg _ (sum_congr fun j => ?_))
  · rw [E.mul, E.add, E.sub, E.mul, E.two, E.sub, E.sub, E.sub]
  · rw [E.mul, E.sub]

theorem columnMatrix (k L P : Rat) (n : Nat) (i j : Fin n) : φ (columnMatrix k L P n i j)
    = RigidityCollapse.columnMatrix (φ k) (φ L) (φ P) n i j := by
  have h : ∀ a b : Nat, φ (hinge a b) = hinge a b := fun a b => E.delta _
  unfold RigidityCollapse.columnMatrix
  rw [E.sub, E.mul, E.mul, E.div, E.div, E.mul, E.mul, E.mul, E.two, E.sum, E.sum]
  refine congr (congrArg _ (congrArg _ (sum_congr fun b => ?_))) (congrArg _ (sum_congr fun b => ?_))
  · rw [E.mul, E.add, E.sub, E.mul, E.two, E.add, E.sub, E.mul, E.two, h, h, h, h, h, h]
  · rw [E.mul, E.sub, E.sub, h, h, h, h]

theorem cuspV (a b x : Rat) : φ (cuspV a b x) = RigidityCollapse.cuspV (φ a) (φ b) (φ x) := by
  unfold RigidityCollapse.cuspV
  rw [E.sub, E.sub, E.div, E.mul, E.mul, E.mul, E.mul, E.div, E.mul, E.two, E.four]
theorem cuspF (a b x : Rat) : φ (cuspF a b x) = RigidityCollapse.cuspF (φ a) (φ b) (φ x) := by
  unfold RigidityCollapse.cuspF; rw [E.sub, E.sub, E.mul, E.mul, E.mul]
theorem disc (a b : Rat) : φ (disc a b) = RigidityCollapse.disc (φ a) (φ b) := by
  unfold RigidityCollapse.disc
  rw [E.sub, E.mul, E.mul, E.mul, E.mul, E.mul, E.four, show (27 : Rat) = 3 * 3 * 3 by grind, E.mul, E.mul, E.three]
  grind
end Emb

/-- Evidence that a column with `n` inner joints is stable, at its critical load, or buckled. -/
inductive ColumnEvidence (n : Nat) where
  | stable (low : Vector (Vec n) n) (pivots : Vec n)
  | critical (low : Vector (Vec n) n) (pivots shape : Vec n)
  | buckled (shape : Vec n)

structure ColumnCert (n : Nat) where
  spring : Rat
  link : Rat
  load : Rat
  evidence : ColumnEvidence n

/-- Lateral positions of all joints from those of the inner joints. -/
def shapeFn {n : Nat} (v : Vec n) : Nat → Rat := fun j =>
  if h : 1 ≤ j ∧ j ≤ n then v.get ⟨j - 1, by omega⟩ else 0

theorem shapeFn_held {n : Nat} (v : Vec n) : Held n (shapeFn v) := by
  constructor <;> unfold shapeFn <;> rw [dite_eq_right (by omega)]

theorem shapeFn_inner {n : Nat} (v : Vec n) (i : Fin n) : shapeFn v (i + 1) = v.get i := by
  have := i.2
  unfold shapeFn; rw [dite_eq_left (by omega)]; exact congrArg v.get (Fin.ext (by simp))

def triangular {n : Nat} (low : Vector (Vec n) n) : Bool :=
  every fun i : Fin n => every fun k : Fin n => decide ((low.get i).get i = 1 ∧ (i < k → (low.get i).get k = 0))
def factored {n : Nat} (H : Fin n → Fin n → Rat) (low : Vector (Vec n) n) (pivots : Vec n) : Bool :=
  every fun i => same (H i) fun j => sum fun k => (low.get i).get k * pivots.get k * (low.get j).get k

theorem ldl_of_checks {n : Nat} {H : Fin n → Fin n → Rat} {low : Vector (Vec n) n} {pivots : Vec n}
    (h : triangular low = true) (h' : factored H low pivots = true) :
    LDL H (fun i j => (low.get i).get j) pivots.get := by
  simp only [triangular, factored, every_iff, same_iff, decide_eq_true_eq] at h h'
  exact ⟨fun i => (h i i).1, fun i k => (h i k).2, h'⟩

namespace ColumnCert
variable {n : Nat} (c : ColumnCert n)

def matrix : Fin n → Fin n → Rat := columnMatrix c.spring c.link c.load n
def energyOf (shape : Vec n) : Rat := column c.spring c.link c.load n straight (shapeFn shape)
def nonzero (shape : Vec n) : Bool := !(same shape.get fun _ => 0)

def faults : List Tag :=
  need (decide (0 < c.spring ∧ 0 < c.link ∧ 0 < c.load)) .parameterNotPositive ++
  match c.evidence with
  | .stable low pivots =>
    need (triangular low) .notTriangular ++ need (factored c.matrix low pivots) .factorMismatch ++
    need (every fun k => decide (0 < pivots.get k)) .pivotNotPositive
  | .critical low pivots shape =>
    need (triangular low) .notTriangular ++ need (factored c.matrix low pivots) .factorMismatch ++
    need (every fun k => decide (0 ≤ pivots.get k)) .pivotNotPositive ++
    need (nonzero shape) .shapeZero ++ need (decide (c.energyOf shape = 0)) .shapeEnergy
  | .buckled shape => need (nonzero shape) .shapeZero ++ need (decide (c.energyOf shape < 0)) .shapeEnergy

/-- Stable: every bent shape costs energy. Critical: the load is the exact threshold. Buckled: the named shape
releases energy at every amplitude. Over every ordered field. -/
def Claim : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (φ : Rat → K), Emb φ →
    let E : K → (Nat → K) → K := fun Q x => column (φ c.spring) (φ c.link) Q n straight x
    match c.evidence with
    | .stable _ _ => ∀ x, Held n x → (∃ j, j ≤ n ∧ x j ≠ 0) → 0 < E (φ c.load) x
    | .critical _ _ shape => ∀ Q, (Q < φ c.load → ∀ x, Held n x → (∃ j, j ≤ n ∧ x j ≠ 0) → 0 < E Q x) ∧
        (φ c.load < Q → ∀ t, t ≠ 0 → E Q (fun j => t * φ (shapeFn shape j)) < 0)
    | .buckled shape => ∀ t, t ≠ 0 → E (φ c.load) (fun j => t * φ (shapeFn shape j)) < 0

theorem nonzero_sound {shape : Vec n} (h : nonzero shape = true) : ∃ j, j ≤ n ∧ shapeFn shape j ≠ 0 := by
  refine Classical.byContradiction fun q => ?_
  have : same shape.get (fun _ => 0) = true := same_iff.2 fun i => by
    refine Classical.byContradiction fun e => q ⟨i + 1, i.2, ?_⟩
    rwa [shapeFn_inner]
  unfold nonzero at h; rw [this] at h; exact absurd h (by simp)

theorem sound (h : c.faults = []) : c.Claim := by
  intro K _ _ _ _ _ _ φ E
  obtain ⟨k, L, P, ev⟩ := c
  have str : (fun j => φ (straight j)) = (straight : Nat → K) := funext fun _ => E.zero
  have inner : ∀ {x : Nat → K}, Held n x → (∃ j, j ≤ n ∧ x j ≠ 0) → ∃ i : Fin n, x (i + 1) ≠ 0 := by
    rintro x hx ⟨j, hj, e⟩
    by_cases z : j = 0
    · subst z; exact absurd hx.1 e
    · exact ⟨⟨j - 1, by omega⟩, by rwa [show j - 1 + 1 = j by omega]⟩
  cases ev with
  | stable low pivots =>
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, every_iff] at h
    obtain ⟨_, ⟨h1, h2⟩, h3⟩ := h
    have F := E.ldl (ldl_of_checks h1 h2)
    intro _ x hx nx
    show 0 < column _ _ _ n straight x
    rw [column_matrix _ _ _ hx]
    have := F.posDef (fun k => E.pos _ (h3 k)) _ (inner hx nx)
    rwa [show (fun i j => φ (matrix ⟨k, L, P, .stable low pivots⟩ i j)) = columnMatrix (φ k) (φ L) (φ P) n from
      funext fun i => funext fun j => E.columnMatrix k L P n i j] at this
  | critical low pivots shape =>
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, every_iff] at h
    obtain ⟨p, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have F := E.ldl (ldl_of_checks h1 h2)
    have e := E.column k L P n straight (shapeFn shape)
    rw [show column k L P n straight (shapeFn shape) = 0 from h5, E.zero, str] at e
    obtain ⟨j, hj, nj⟩ := nonzero_sound h4
    refine threshold_exact (E.pos _ p.2.1) (fun x hx => ?_) ?_ ⟨j, hj, E.ne nj⟩ e.symm
    · rw [column_matrix _ _ _ hx]
      have := F.nonneg (fun k => by have := E.le (h3 k); rwa [E.zero] at this) fun i => x (i + 1)
      rwa [show (fun i j => φ (matrix ⟨k, L, P, .critical low pivots shape⟩ i j)) = columnMatrix (φ k) (φ L) (φ P) n
        from funext fun i => funext fun j => E.columnMatrix k L P n i j] at this
    · have := shapeFn_held shape
      exact ⟨(congrArg φ this.1).trans E.zero, (congrArg φ this.2).trans E.zero⟩
  | buckled shape =>
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at h
    obtain ⟨_, _, h5⟩ := h
    intro _ t ht
    show column _ _ _ n straight _ < 0
    have e := E.lt (show column k L P n straight (shapeFn shape) < 0 from h5)
    rw [E.zero, E.column, str] at e
    rw [column_smul]
    have := mul_pos (sq_pos ht) (show 0 < -column (φ k) (φ L) (φ P) n straight fun j => φ (shapeFn shape j) by grind)
    grind

end ColumnCert

/-! ### The cusp -/

/-- Evidence for the number of equilibria at `(a, b)`. -/
inductive CuspEvidence where
  /-- One equilibrium, inside `(lo, hi)`. -/
  | single (lo hi : Rat)
  /-- The fold `a = 3 r²`, `b = 2 r³`: jump length and released energy. -/
  | fold (r jump release : Rat)
  /-- Two wells at `x`, `z` and a barrier at `y`, with the barrier heights seen from both wells. -/
  | wells (x y z left right : Rat)
  /-- Three equilibria separated by four rational points. -/
  | signs (t0 t1 t2 t3 : Rat)

structure CuspCert where
  a : Rat
  b : Rat
  evidence : CuspEvidence

namespace CuspCert
variable (c : CuspCert)

def faults : List Tag := match c.evidence with
  | .single lo hi =>
    need (decide (disc c.a c.b < 0 ∨ c.a ≤ 0)) .regionMismatch ++ need (decide (lo < hi)) .rootOrder ++
    need (decide (cuspF c.a c.b lo < 0 ∧ 0 < cuspF c.a c.b hi)) .signMismatch
  | .fold r jump release =>
    need (decide (0 < r ∧ c.a = 3 * (r * r) ∧ c.b = 2 * (r * r * r))) .regionMismatch ++
    need (decide (jump = 3 * r)) .rootWrong ++
    need (decide (release = cuspV c.a c.b (-r) - cuspV c.a c.b (2 * r))) .energyMismatch
  | .wells x y z left right =>
    need (decide (0 < disc c.a c.b)) .regionMismatch ++
    need (decide (cuspF c.a c.b x = 0 ∧ cuspF c.a c.b y = 0 ∧ cuspF c.a c.b z = 0)) .rootWrong ++
    need (decide (x < y ∧ y < z)) .rootOrder ++
    need (decide (left = cuspV c.a c.b y - cuspV c.a c.b x ∧ right = cuspV c.a c.b y - cuspV c.a c.b z))
      .energyMismatch
  | .signs t0 t1 t2 t3 =>
    need (decide (0 < disc c.a c.b)) .regionMismatch ++ need (decide (t0 < t1 ∧ t1 < t2 ∧ t2 < t3)) .rootOrder ++
    need (decide (cuspF c.a c.b t0 < 0 ∧ 0 < cuspF c.a c.b t1 ∧ cuspF c.a c.b t2 < 0 ∧ 0 < cuspF c.a c.b t3))
      .signMismatch

/-- The number and place of the equilibria over every ordered field. Existence of irrational equilibria needs the
root property, which the real numbers have. -/
def Claim : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (φ : Rat → K), Emb φ →
    let F : K → K := cuspF (φ c.a) (φ c.b)
    let V : K → K := cuspV (φ c.a) (φ c.b)
    match c.evidence with
    | .single lo hi => (∀ x y, F x = 0 → F y = 0 → x = y) ∧ (∀ x, F x = 0 → φ lo < x ∧ x < φ hi) ∧
        (CubicRoots K → ∃ x, ∀ t, F t = 0 ↔ t = x)
    | .fold r jump release => (∀ t, F t = 0 ↔ t = φ (-r) ∨ t = φ (2 * r)) ∧ φ (2 * r) - φ (-r) = φ jump ∧
        V (φ (-r)) - V (φ (2 * r)) = φ release ∧ 0 < φ release ∧
        ∀ b' x, φ c.b < b' → cuspF (φ c.a) b' x = 0 → φ jump < x - φ (-r)
    | .wells x y z left right => (∀ t, F t = 0 ↔ t = φ x ∨ t = φ y ∨ t = φ z) ∧
        LocalMin V (φ x) ∧ LocalMin (fun t => -V t) (φ y) ∧ LocalMin V (φ z) ∧
        V (φ y) - V (φ x) = φ left ∧ V (φ y) - V (φ z) = φ right ∧ 0 < φ left ∧ 0 < φ right
    | .signs t0 t1 t2 t3 => CubicRoots K → ∃ x y z, (∀ t, F t = 0 ↔ t = x ∨ t = y ∨ t = z) ∧
        φ t0 < x ∧ x < φ t1 ∧ φ t1 < y ∧ y < φ t2 ∧ φ t2 < z ∧ z < φ t3

section Lemmas
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- With one equilibrium `x`, `V'` is negative to its left and positive to its right. -/
theorem single_side {a b x t : K} (h : disc a b < 0 ∨ a ≤ 0) (hx : cuspF a b x = 0) :
    (cuspF a b t < 0 → t < x) ∧ (0 < cuspF a b t → x < t) := by
  have q : 4 * a ≤ 3 * (x * x) := by
    rcases h with h | h
    · refine Classical.byContradiction fun n => ?_
      have e : disc a b = (4 * a - 3 * (x * x)) * ((a - 3 * (x * x)) * (a - 3 * (x * x))) := by
        have : b = x * x * x - a * x := by unfold cuspF at hx; grind
        subst this; unfold disc; grind
      have := mul_nonneg (show 0 ≤ 4 * a - 3 * (x * x) by grind) (sq_nonneg (a - 3 * (x * x)))
      grind
    · have := sq_nonneg x; grind
  have f : 4 * cuspF a b t = (t - x) * ((2 * t + x) * (2 * t + x) + (3 * (x * x) - 4 * a)) := by
    have : b = x * x * x - a * x := by unfold cuspF at hx; grind
    subst this; unfold cuspF; grind
  have s := sq_nonneg (2 * t + x)
  constructor <;> intro l <;> refine Classical.byContradiction fun n => ?_
  · have := mul_nonneg (show 0 ≤ t - x by grind)
      (show 0 ≤ (2 * t + x) * (2 * t + x) + (3 * (x * x) - 4 * a) by grind)
    grind
  · have := mul_nonneg (show 0 ≤ x - t by grind)
      (show 0 ≤ (2 * t + x) * (2 * t + x) + (3 * (x * x) - 4 * a) by grind)
    grind

/-- Between and outside three equilibria the signs of `V'` alternate. -/
theorem triple_side {a b x y z t : K} (hx : cuspF a b x = 0) (hz : cuspF a b z = 0) (xy : x < y) (yz : y < z)
    (s : x + y + z = 0) : (cuspF a b t < 0 → t < x ∨ (y < t ∧ t < z)) ∧ (0 < cuspF a b t → (x < t ∧ t < y) ∨ z < t) := by
  have f := three_factor hx hz (by grind) t
  rw [show t + x + z = t - y by grind] at f
  constructor <;> intro l <;> refine Classical.byContradiction fun n => ?_
  · rcases lt_or_le t y with p | p
    · have := mul_nonneg (mul_nonneg (show 0 ≤ t - x by grind) (show 0 ≤ z - t by grind)) (show 0 ≤ y - t by grind)
      grind
    · by_cases e : t = y
      · subst e; grind
      · have := mul_nonneg (mul_nonneg (show 0 ≤ t - x by grind) (show 0 ≤ t - z by grind)) (show 0 ≤ t - y by grind)
        grind
  · rcases lt_or_le t y with p | p
    · have := mul_nonneg (mul_nonneg (show 0 ≤ x - t by grind) (show 0 ≤ z - t by grind)) (show 0 ≤ y - t by grind)
      grind
    · have := mul_nonneg (mul_nonneg (show 0 ≤ t - x by grind) (show 0 ≤ z - t by grind)) (show 0 ≤ t - y by grind)
      grind

end Lemmas

theorem sound (h : c.faults = []) : c.Claim := by
  intro K _ _ _ _ _ _ φ E
  obtain ⟨a, b, ev⟩ := c
  have root : ∀ {t : Rat}, cuspF a b t = 0 → cuspF (φ a) (φ b) (φ t) = 0 := fun {t} e => by rw [← E.cuspF, e, E.zero]
  have neg : ∀ {t : Rat}, cuspF a b t < 0 → cuspF (φ a) (φ b) (φ t) < 0 := fun {t} e => by
    have := E.lt e; rwa [E.cuspF, E.zero] at this
  have pos : ∀ {t : Rat}, 0 < cuspF a b t → 0 < cuspF (φ a) (φ b) (φ t) := fun {t} e => by
    have := E.pos _ e; rwa [E.cuspF] at this
  cases ev with
  | single lo hi =>
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at h
    obtain ⟨⟨h1, _⟩, h3, h4⟩ := h
    have r : disc (φ a) (φ b) < 0 ∨ φ a ≤ 0 := by
      rcases h1 with q | q
      · left; have := E.lt q; rwa [E.disc, E.zero] at this
      · right; have := E.le q; rwa [E.zero] at this
    exact ⟨fun x y => unique_equilibrium r, fun x hx => ⟨(single_side r hx).1 (neg h3), (single_side r hx).2 (pos h4)⟩,
      fun R => one_equilibrium R r⟩
  | fold r jump release =>
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1, h2⟩, h3⟩, h4⟩ := h
    have ha : φ a = 3 * (φ r * φ r) := by rw [h1, E.mul, E.mul, E.three]
    have hb : φ b = 2 * (φ r * φ r * φ r) := by rw [h2, E.mul, E.mul, E.mul, E.two]
    have r0 := E.pos _ h0
    have e1 : φ (-r) = -φ r := E.neg r
    have e2 : φ (2 * r) = 2 * φ r := by rw [E.mul, E.two]
    have e3 : φ jump = 3 * φ r := by rw [h3, E.mul, E.three]
    have rel : cuspV (φ a) (φ b) (φ (-r)) - cuspV (φ a) (φ b) (φ (2 * r)) = φ release := by
      rw [h4, E.sub, E.cuspV, E.cuspV]
    refine ⟨fun t => ?_, by rw [e1, e2, e3]; grind, rel, ?_, fun b' x l e => ?_⟩
    · show cuspF (φ a) (φ b) t = 0 ↔ _
      rw [ha, hb, fold_factor, e1, e2]
      constructor
      · intro e
        by_cases q : t = -φ r
        · exact .inl q
        · right
          have : t + φ r ≠ 0 := by grind
          have : (t + φ r) * (t + φ r) ≠ 0 := by grind
          grind
      · rintro (q | q) <;> subst q <;> grind
    · rw [← rel, e1, e2, ha, hb, (fold_release (φ r)).1]
      have := mul_pos (mul_pos r0 r0) (mul_pos r0 r0); grind
    · rw [hb] at l
      rw [ha] at e
      rw [e1, e3]; exact (snap_through l e).2.2
  | wells x y z left right =>
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, h1, h2, h3⟩, h4, h5⟩, h6, h7⟩ := h
    have fx := root h1; have fy := root h2; have fz := root h3
    have xy := E.lt h4; have yz := E.lt h5
    have s : φ x + φ y + φ z = 0 := by
      have f := three_factor fx fy (by grind) (φ z)
      rw [fz] at f
      have : φ z - φ x ≠ 0 := by grind
      have : φ z - φ y ≠ 0 := by grind
      have : (φ z - φ x) * (φ z - φ y) ≠ 0 := by grind
      grind
    have st := stiffness_signs fx fy xy yz s
    have ba := barrier_above fx fy fz xy yz s
    have l : cuspV (φ a) (φ b) (φ y) - cuspV (φ a) (φ b) (φ x) = φ left := by rw [h6, E.sub, E.cuspV, E.cuspV]
    have r : cuspV (φ a) (φ b) (φ y) - cuspV (φ a) (φ b) (φ z) = φ right := by rw [h7, E.sub, E.cuspV, E.cuspV]
    refine ⟨fun t => ?_, stable_of_stiff fx st.1, unstable_of_soft fy st.2.1, stable_of_stiff fz st.2.2, l, r,
      by grind, by grind⟩
    show cuspF (φ a) (φ b) t = 0 ↔ _
    constructor
    · intro e
      rw [three_factor fx fy (by grind), show t + φ x + φ y = t - φ z by grind] at e
      by_cases p : t = φ x
      · exact .inl p
      · by_cases q : t = φ y
        · exact .inr (.inl q)
        · right; right
          have : t - φ x ≠ 0 := by grind
          have : t - φ y ≠ 0 := by grind
          have : (t - φ x) * (t - φ y) ≠ 0 := by grind
          grind
    · rintro (rfl | rfl | rfl) <;> assumption
  | signs t0 t1 t2 t3 =>
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
    intro _ _ R
    have D : 0 < disc (φ a) (φ b) := by have := E.pos _ h1; rwa [E.disc] at this
    obtain ⟨x, y, z, xy, yz, s, eq⟩ := three_equilibria R D
    have hx := (eq x).2 (.inl rfl)
    have hz := (eq z).2 (.inr (.inr rfl))
    have s0 := (triple_side (t := φ t0) hx hz xy yz s).1 (neg h5)
    have s1 := (triple_side (t := φ t1) hx hz xy yz s).2 (pos h6)
    have s2 := (triple_side (t := φ t2) hx hz xy yz s).1 (neg h7)
    have s3 := (triple_side (t := φ t3) hx hz xy yz s).2 (pos h8)
    have a1 := E.lt h2; have a2 := E.lt h3; have a3 := E.lt h4
    exact ⟨x, y, z, eq, by grind, by grind, by grind, by grind, by grind, by grind⟩

end CuspCert

/-! ### Collapse trajectories -/

/-- One recorded step: what is still standing, the forces, and the state afterwards. -/
structure StepData (n e : Nat) where
  dt : Rat
  members : Vector Bool e
  supports : Vector Bool n
  tension : Vec e
  reaction : Cfg n 2
  pos : Cfg n 2
  vel : Cfg n 2

def StepData.load {n e : Nat} (d : StepData n e) : Load (Fin n) (Fin e) Rat := ⟨d.dt, d.tension.get, d.reaction.fn⟩
def StepData.after {n e : Nat} (d : StepData n e) : State (Fin n) Rat := ⟨d.pos.fn, d.vel.fn⟩
/-- What stands at the later step `b` already stood at the earlier step `a`. -/
def StepData.later {n e : Nat} (a b : StepData n e) : Prop :=
  (∀ k, b.members.get k = true → a.members.get k = true) ∧ ∀ i, b.supports.get i = true → a.supports.get i = true
instance {n e : Nat} (a b : StepData n e) : Decidable (a.later b) := inferInstanceAs (Decidable (_ ∧ _))

structure TrajectoryCert (n e : Nat) where
  ends : Ends n e
  mass : Vec n
  gravity : Rat
  pos : Cfg n 2
  vel : Cfg n 2
  steps : List (StepData n e)

/-- Free fall, used after the last recorded step. -/
def idle {n e : Nat} : Load (Fin n) (Fin e) Rat := ⟨1, fun _ => 0, fun _ => 0⟩

/-- Every step together with the state before it. -/
def stages {n e : Nat} : State (Fin n) Rat → List (StepData n e) → List (State (Fin n) Rat × StepData n e)
  | _, [] => []
  | s, d :: l => (s, d) :: stages d.after l

def levelCheck {n : Nat} (R : Fin n × Fin 2 → Rat) (s : State (Fin n) Rat) : Bool :=
  every fun i => every fun j => decide (R (i, 0) = 0 ∨ R (j, 0) = 0 ∨ s.pos (i, 1) = s.pos (j, 1))

theorem levelCheck_sound {n : Nat} {R : Fin n × Fin 2 → Rat} {s : State (Fin n) Rat} (h : levelCheck R s = true) :
    LevelBase R s := by
  simp only [levelCheck, every_iff, decide_eq_true_eq] at h
  by_cases q : ∃ j, R (j, 0) ≠ 0
  · obtain ⟨j, hj⟩ := q
    refine ⟨s.pos (j, 1), fun i hi => ?_⟩
    rcases h i j with e | e | e
    · exact absurd e hi
    · exact absurd e hj
    · exact e
  · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ q⟩

namespace TrajectoryCert
variable {n e : Nat} (c : TrajectoryCert n e)

def start : State (Fin n) Rat := ⟨c.pos.fn, c.vel.fn⟩
def stepOf (d : StepData n e) (s : State (Fin n) Rat) : State (Fin n) Rat :=
  step c.ends.graph c.mass.get c.gravity d.load s
/-- The loads as a function of time, followed by free fall. -/
def loads : Nat → Load (Fin n) (Fin e) Rat := fun k => (c.steps[k]?).elim idle StepData.load
def motion (k : Nat) : State (Fin n) Rat := run c.ends.graph c.mass.get c.gravity c.loads c.start k
def final : State (Fin n) Rat := (c.steps.getLast?).elim c.start StepData.after

def faults : List Tag :=
  need (decide (0 < n) && every fun i => decide (0 < c.mass.get i)) .massNotPositive ++
  need (c.steps.all fun d => decide (0 < d.dt)) .stepNotPositive ++
  need (c.steps.all fun d => every fun k => d.members.get k || decide (d.tension.get k = 0)) .removedMemberLoaded ++
  need (c.steps.all fun d => every fun x : Fin n × Fin 2 => d.supports.get x.1 || decide (d.reaction.fn x = 0))
    .removedSupportLoaded ++
  need (decide (c.steps.Pairwise StepData.later)) .restored ++
  need (c.steps.all fun d => every fun i => decide (0 ≤ d.reaction.fn (i, 1))) .supportPulls ++
  need (decide (momentum c.mass.get 0 c.start = 0 ∧ spin c.mass.get c.start = 0)) .startMoving ++
  need (c.steps.all fun d => decide (side 0 d.reaction.fn = 0)) .horizontalImpulse ++
  need ((stages c.start c.steps).all fun t => levelCheck t.2.reaction.fn t.1) .baseNotLevel ++
  need ((stages c.start c.steps).all fun t => decide (baseMoment c.mass.get t.2.reaction.fn t.1 = 0)) .baseMomentOpen ++
  need ((stages c.start c.steps).all fun t =>
    same (c.stepOf t.2 t.1).pos t.2.after.pos && same (c.stepOf t.2 t.1).vel t.2.after.vel) .stateMismatch

/-- Removed parts carry nothing and are never put back, supports only push, the recorded end state is exact, and at
all times the horizontal and angular momentum are zero and the centre of mass stays on its vertical line. -/
def Claim : Prop :=
  c.steps.Pairwise StepData.later ∧
  (∀ d ∈ c.steps, (∀ k, d.members.get k = false → d.tension.get k = 0) ∧
    (∀ x : Fin n × Fin 2, d.supports.get x.1 = false → d.reaction.fn x = 0) ∧ ∀ i, 0 ≤ d.reaction.fn (i, 1)) ∧
  c.motion c.steps.length = c.final ∧
  ∀ k, momentum c.mass.get 0 (c.motion k) = 0 ∧ spin c.mass.get (c.motion k) = 0 ∧
    center c.mass.get 0 (c.motion k) = center c.mass.get 0 c.start

/-- Dropping the first step. -/
theorem run_shift {G : Graph (Fin n) (Fin e)} {m : Fin n → Rat} {g : Rat} (l : Nat → Load (Fin n) (Fin e) Rat)
    (s : State (Fin n) Rat) (k : Nat) :
    run G m g l s (k + 1) = run G m g (fun j => l (j + 1)) (step G m g (l 0) s) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih]; rfl

theorem balanced_step [Nonempty (Fin n)] {G : Graph (Fin n) (Fin e)} {m : Fin n → Rat} {g : Rat} (hm : ∀ i, 0 < m i)
    {l : Load (Fin n) (Fin e) Rat} {s : State (Fin n) Rat} (p : momentum m 0 s = 0) (q : spin m s = 0)
    (h : side 0 l.R = 0) (lv : LevelBase l.R s) (b : baseMoment m l.R s = 0) :
    momentum m 0 (step G m g l s) = 0 ∧ spin m (step G m g l s) = 0 ∧
      center m 0 (step G m g l s) = center m 0 s := by
  have a : momentum m 0 (step G m g l s) = 0 := by
    rw [momentum_step hm, p, h]; simp only [show ((0 : Fin 2) = 1) = False by simp, ite_false]; grind
  exact ⟨a, by rw [spin_step hm, q, torque_level lv h, b]; grind, by rw [center_step hm, a]; grind⟩

theorem walk [Nonempty (Fin n)] {G : Graph (Fin n) (Fin e)} {m : Fin n → Rat} {g : Rat} (hm : ∀ i, 0 < m i)
    (l : List (StepData n e)) (s : State (Fin n) Rat) (p : momentum m 0 s = 0) (q : spin m s = 0)
    (h1 : ∀ d ∈ l, side 0 d.reaction.fn = 0) (h2 : ∀ t ∈ stages s l, LevelBase t.2.reaction.fn t.1)
    (h3 : ∀ t ∈ stages s l, baseMoment m t.2.reaction.fn t.1 = 0)
    (h4 : ∀ t ∈ stages s l, step G m g t.2.load t.1 = t.2.after) :
    let load : Nat → Load (Fin n) (Fin e) Rat := fun k => (l[k]?).elim idle StepData.load
    run G m g load s l.length = (l.getLast?).elim s StepData.after ∧
    ∀ k, momentum m 0 (run G m g load s k) = 0 ∧ spin m (run G m g load s k) = 0 ∧
      center m 0 (run G m g load s k) = center m 0 s := by
  induction l generalizing s with
  | nil =>
    refine ⟨rfl, fun k => ?_⟩
    induction k with
    | zero => exact ⟨p, q, rfl⟩
    | succ k ih =>
      have z : side 0 (idle (n := n) (e := e)).R = 0 := sum_zero
      have := balanced_step (G := G) (g := g) hm (l := idle) ih.1 ih.2.1 z ⟨0, fun i hi => absurd rfl hi⟩
        (sum_eq_zero fun i => by show _ * (0 : Rat) = 0; grind)
      exact ⟨this.1, this.2.1, this.2.2.trans ih.2.2⟩
  | cons d l ih =>
    have st := h4 _ (List.mem_cons_self ..)
    have b := balanced_step (G := G) (g := g) hm (l := d.load) p q (h1 d (List.mem_cons_self ..))
      (h2 _ (List.mem_cons_self ..)) (h3 _ (List.mem_cons_self ..))
    simp only at st
    rw [st] at b
    have r := ih d.after b.1 b.2.1 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun t ht => h2 t (List.mem_cons_of_mem _ ht)) (fun t ht => h3 t (List.mem_cons_of_mem _ ht))
      fun t ht => h4 t (List.mem_cons_of_mem _ ht)
    have shift : ∀ k, run G m g (fun k => ((d :: l)[k]?).elim idle StepData.load) s (k + 1)
        = run G m g (fun k => (l[k]?).elim idle StepData.load) d.after k := fun k => by
      rw [run_shift]
      show run G m g _ (step G m g d.load s) k = _
      rw [st]; rfl
    refine ⟨?_, fun k => ?_⟩
    · rw [List.length_cons, shift, r.1]
      cases l with
      | nil => rfl
      | cons a l => rw [List.getLast?_cons_cons, List.getLast?_cons]; rfl
    · cases k with
      | zero => exact ⟨p, q, rfl⟩
      | succ k =>
        rw [shift]
        have := r.2 k
        exact ⟨this.1, this.2.1, this.2.2.trans b.2.2⟩

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, every_iff, same_iff, decide_eq_true_eq, List.all_eq_true,
    Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n0, hm⟩, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  have w := walk (G := c.ends.graph) (g := c.gravity) hm c.steps c.start h7 h8 h9
    (fun t ht => levelCheck_sound (h10 t ht)) h11 fun t ht => by
      have := h12 t ht
      have a : ∀ s s' : State (Fin n) Rat, (∀ x, s.pos x = s'.pos x) → (∀ x, s.vel x = s'.vel x) → s = s' := by
        rintro ⟨p, v⟩ ⟨p', v'⟩ e1 e2
        rw [show p = p' from funext e1, show v = v' from funext e2]
      exact a _ _ this.1 this.2
  refine ⟨h5, fun d hd => ⟨fun k f => ?_, fun x f => ?_, h6 d hd⟩, w.1, w.2⟩
  · rcases h3 d hd k with t | t
    · rw [f] at t; exact absurd t (by simp)
    · exact t
  · rcases h4 d hd x with t | t
    · rw [f] at t; exact absurd t (by simp)
    · exact t

end TrajectoryCert

/-! ### Mirror schedules -/

structure MirrorCert (n e : Nat) where
  ends : Ends n e
  mass : Vec n
  pos : Cfg n 2
  vel : Cfg n 2
  swapMass : Vector (Fin n) n
  swapMember : Vector (Fin e) e
  /-- Members and supports still standing at each step. -/
  schedule : List (Vector Bool e × Vector Bool n)

namespace MirrorCert
variable {n e : Nat} (c : MirrorCert n e)

def member (k : Nat) (j : Fin e) : Bool := (c.schedule[k]?).elim false fun s => s.1.get j
def support (k : Nat) (i : Fin n) : Bool := (c.schedule[k]?).elim false fun s => s.2.get i
def evenCheck (f : Fin n × Fin 2 → Rat) : Bool := every fun i =>
  decide (f (c.swapMass.get i, 0) = -f (i, 0) ∧ f (c.swapMass.get i, 1) = f (i, 1))

def faults : List Tag :=
  need (every fun i => decide (0 < c.mass.get i)) .massNotPositive ++
  need ((every fun i => decide (c.swapMass.get (c.swapMass.get i) = i)) &&
    every fun j => decide (c.swapMember.get (c.swapMember.get j) = j)) .notInvolution ++
  need ((every fun i => decide (c.mass.get (c.swapMass.get i) = c.mass.get i)) && every fun j =>
    decide (((c.ends.get (c.swapMember.get j)).1 = c.swapMass.get (c.ends.get j).1 ∧
        (c.ends.get (c.swapMember.get j)).2 = c.swapMass.get (c.ends.get j).2) ∨
      ((c.ends.get (c.swapMember.get j)).1 = c.swapMass.get (c.ends.get j).2 ∧
        (c.ends.get (c.swapMember.get j)).2 = c.swapMass.get (c.ends.get j).1))) .frameNotMirrored ++
  need (c.evenCheck c.pos.fn && c.evenCheck c.vel.fn) .stateNotMirrored ++
  need (c.schedule.all fun s => (every fun j => decide (s.1.get (c.swapMember.get j) = s.1.get j)) &&
    every fun i => decide (s.2.get (c.swapMass.get i) = s.2.get i)) .cutsNotMirrored

/-- For every gravity, all step lengths and all force laws that respect the mirror, the frame that follows this cut
schedule keeps its centre of mass on the axis and never gains horizontal or angular momentum. Over every ordered
field. -/
def Claim : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (φ : Rat → K), Emb φ →
    let m : Fin n → K := fun i => φ (c.mass.get i)
    let s : State (Fin n) K := ⟨fun x => φ (c.pos.fn x), fun x => φ (c.vel.fn x)⟩
    ∀ (g : K) (l : Nat → Load (Fin n) (Fin e) K)
      (law : (Fin n × Fin 2 → K) → (Fin n × Fin 2 → K) → Fin e → K)
      (ground : (Fin n × Fin 2 → K) → (Fin n × Fin 2 → K) → Fin n × Fin 2 → K),
      (∀ p v, Even c.swapMass.get p → Even c.swapMass.get v → ∀ j, law p v (c.swapMember.get j) = law p v j) →
      (∀ p v, Even c.swapMass.get p → Even c.swapMass.get v → Even c.swapMass.get (ground p v)) →
      (∀ k j, (l k).w j = if c.member k j then law (run c.ends.graph m g l s k).pos (run c.ends.graph m g l s k).vel j else 0) →
      (∀ k x, (l k).R x = if c.support k x.1 then ground (run c.ends.graph m g l s k).pos (run c.ends.graph m g l s k).vel x
        else 0) →
      ∀ k, center m 0 (run c.ends.graph m g l s k) = 0 ∧ momentum m 0 (run c.ends.graph m g l s k) = 0 ∧
        spin m (run c.ends.graph m g l s k) = 0

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, every_iff, decide_eq_true_eq, List.all_eq_true,
    Bool.and_eq_true, evenCheck] at h
  obtain ⟨⟨⟨⟨_, h2, h3⟩, h4, h5⟩, h6, h7⟩, h8⟩ := h
  intro K _ _ _ _ _ _ φ E m s g l law ground a1 a2 a3 a4 k
  let μ : Mirror c.ends.graph m := ⟨c.swapMass.get, c.swapMember.get, h2, h3, h5, fun i => congrArg φ (h4 i)⟩
  have ev : ∀ f : Fin n × Fin 2 → Rat,
      (∀ i, f (c.swapMass.get i, 0) = -f (i, 0) ∧ f (c.swapMass.get i, 1) = f (i, 1)) → Even μ.σ fun x => φ (f x) :=
    fun f hf i => ⟨by show φ (f (c.swapMass.get i, 0)) = _; rw [(hf i).1, E.neg], congrArg φ (hf i).2⟩
  refine symmetric_cuts μ (ev _ h6) (ev _ h7) c.member c.support law ground a1 a2 (fun k j => ?_) (fun k i => ?_) a3 a4 k
  · show c.member k (c.swapMember.get j) = _
    unfold member
    cases q : c.schedule[k]? with
    | none => rfl
    | some t => exact (h8 t (List.mem_of_getElem? q)).1 j
  · show c.support k (c.swapMass.get i) = _
    unfold support
    cases q : c.schedule[k]? with
    | none => rfl
    | some t => exact (h8 t (List.mem_of_getElem? q)).2 i

end MirrorCert

/-! ### Asymmetric cuts -/

/-- Remaining supports at offsets `offset` from the centre of mass, all at least `arm` to one side. -/
structure OneSidedCert (n : Nat) where
  mass : Rat
  gravity : Rat
  sink : Rat
  arm : Rat
  offset : Vec n
  reaction : Vec n
  moment : Rat

namespace OneSidedCert
variable {n : Nat} (c : OneSidedCert n)

def faults : List Tag :=
  need (decide (0 < c.mass ∧ 0 < c.gravity ∧ 0 < c.arm)) .parameterNotPositive ++
  need (every fun j => decide (c.arm ≤ c.offset.get j)) .supportInside ++
  need (every fun j => decide (0 ≤ c.reaction.get j)) .supportPulls ++
  need (decide (c.mass * c.sink = c.mass * c.gravity - sum c.reaction.get)) .balanceMismatch ++
  need (decide (c.moment = sum fun j => c.offset.get j * c.reaction.get j)) .momentMismatch

/-- The overturning moment is at least `M (g - a) d`, at least `M g d` while the frame is held up, and zero exactly
in free fall. -/
def Claim : Prop :=
  c.moment = (sum fun j => c.offset.get j * c.reaction.get j) ∧
  c.mass * (c.gravity - c.sink) * c.arm ≤ c.moment ∧
  (c.sink ≤ 0 → c.mass * c.gravity * c.arm ≤ c.moment) ∧ (c.moment = 0 ↔ c.sink = c.gravity)

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, every_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hM, _, hd⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have a := asymmetric_cut_moment hM hd h2 h3 h4
  have b := moment_zero_iff_free_fall hM hd h2 h3 h4
  unfold Claim
  rw [h5]
  exact ⟨rfl, a.1, a.2, b⟩

end OneSidedCert

/-- The instant of release on one support. `held = none` is a support without horizontal force; `held = some (h, H)`
is a support that also holds sideways, `h` below the centre of mass, with force `H`. -/
structure ReleaseCert where
  mass : Rat
  inertia : Rat
  gravity : Rat
  arm : Rat
  spinUp : Rat
  reaction : Rat
  held : Option (Rat × Rat)

namespace ReleaseCert
variable (c : ReleaseCert)

def faults : List Tag :=
  need (decide (0 < c.mass ∧ 0 < c.inertia ∧ 0 < c.gravity ∧ 0 < c.arm) && c.held.all fun q => decide (0 < q.1))
    .parameterNotPositive ++
  need (match c.held with
    | none => decide (c.mass * (c.spinUp * c.arm) = c.mass * c.gravity - c.reaction ∧
        c.inertia * c.spinUp = c.reaction * c.arm)
    | some (h, H) => decide (c.mass * -(c.spinUp * h) = H ∧ c.mass * (c.spinUp * c.arm) = c.mass * c.gravity - c.reaction ∧
        c.inertia * c.spinUp = c.reaction * c.arm + H * h)) .releaseMismatch

/-- Free support: the reaction is `M g I / (I + M d²)` and the moment lies strictly between `0` and `M g d`. Held
support: the body turns and the support pushes sideways. -/
def Claim : Prop := match c.held with
  | none => c.reaction = c.mass * c.gravity * c.inertia / (c.inertia + c.mass * (c.arm * c.arm)) ∧
      0 < c.reaction * c.arm ∧ c.reaction * c.arm < c.mass * c.gravity * c.arm
  | some (h, H) => c.spinUp = c.mass * c.gravity * c.arm / (c.inertia + c.mass * (c.arm * c.arm + h * h)) ∧
      0 < c.spinUp ∧ H < 0

theorem sound (h : c.faults = []) : c.Claim := by
  obtain ⟨M, I, g, d, α, r, held⟩ := c
  cases held with
  | none =>
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hM, hI, hg, hd⟩, _⟩, h1, h2⟩ := h
    have := release_exact (a := α * d) hM hI hg hd ⟨h1, h2, rfl⟩
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  | some q =>
    obtain ⟨y, H⟩ := q
    simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, Bool.and_eq_true, Option.all_some] at h
    obtain ⟨⟨⟨hM, hI, hg, hd⟩, hy⟩, h1, h2, h3⟩ := h
    exact pinned_release hM hI hg hd hy ⟨h1, h2, h3⟩

end ReleaseCert

/-- Columns with constant forces, a counter-cut, and prices that prove it least. -/
structure CounterCutCert (n : Nat) where
  offset : Vec n
  force : Vec n
  cut : Vec n
  price : Rat
  limitPrice : Vec n
  total : Rat

namespace CounterCutCert
variable {n : Nat} (c : CounterCutCert n)

def faults : List Tag :=
  need (every fun j => decide (0 ≤ c.cut.get j ∧ c.cut.get j ≤ c.force.get j)) .limitExceeded ++
  need (decide ((sum fun j => c.offset.get j * (c.force.get j - c.cut.get j)) = 0)) .momentOpen ++
  need (decide (c.total = sum c.cut.get)) .totalMismatch ++
  need (every fun j => decide (0 ≤ c.limitPrice.get j ∧ c.price * c.offset.get j ≤ 1 + c.limitPrice.get j))
    .priceInfeasible ++
  need (decide (c.total ≤ c.price * (sum fun j => c.offset.get j * c.force.get j)
    - sum fun j => c.force.get j * c.limitPrice.get j)) .notLeast

/-- The cut restores a zero moment, and no counter-cut removes less in total. -/
def Claim : Prop := CounterCut c.offset.get c.force.get c.cut.get ∧ sum c.cut.get = c.total ∧
  ∀ other, CounterCut c.offset.get c.force.get other → c.total ≤ sum other

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, every_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨h1, h2⟩, h3.symm, fun other ho =>
    Std.le_trans h5 (counter_cut_bound ho (fun j => (h4 j).1) fun j => (h4 j).2)⟩

end CounterCutCert

/-- A counter-cut that comes `wait` steps late and then acts for `hold` steps. `moment` acts during the wait and
`counter` against it afterwards. -/
structure DelayCert where
  inertia : Rat
  dt : Rat
  moment : Rat
  counter : Rat
  wait : Nat
  hold : Nat
  tilt : Rat

namespace DelayCert
variable (c : DelayCert)

def faults : List Tag :=
  need (decide (0 < c.inertia ∧ 0 < c.dt ∧ 0 < c.moment ∧ 0 < c.counter ∧ 0 < c.wait)) .parameterNotPositive ++
  need (decide (nat c.wait * c.moment ≤ nat c.hold * c.counter)) .notStopped ++
  need (decide (nat c.hold * c.counter < nat c.wait * c.moment + c.counter)) .notShortest ++
  need (decide (2 * c.inertia * c.tilt = c.dt * c.dt * (nat c.wait * (nat c.wait + 1 + 2 * nat c.hold) * c.moment
    - nat c.hold * (nat c.hold + 1) * c.counter))) .tiltMismatch

/-- The rotation has stopped or reversed after `hold` counter-steps and not earlier, and `tilt` is the exact angle
that is left. -/
def Claim : Prop :=
  (cutAndCounter c.inertia c.dt c.moment c.counter c.wait c.hold).1 ≤ 0 ∧
  (∀ q, (cutAndCounter c.inertia c.dt c.moment c.counter c.wait q).1 ≤ 0 → c.hold ≤ q) ∧
  (cutAndCounter c.inertia c.dt c.moment c.counter c.wait c.hold).2 = c.tilt

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hI, hdt, _, hS, _⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨((counter_steps hI hdt _ _).1).2 h2, fun q hq => ?_, ?_⟩
  · have a := ((counter_steps hI hdt _ _).1).1 hq
    have b := pos_of_mul_pos hS (show 0 < c.counter * (nat (q + 1) - nat c.hold) by rw [nat_succ]; grind)
    have := (nat_lt (K := Rat) (m := c.hold) (n := q + 1)).1 (by grind)
    omega
  · have e : 2 * c.inertia * (cutAndCounter c.inertia c.dt c.moment c.counter c.wait c.hold).2
        = 2 * c.inertia * c.tilt := by
      unfold cutAndCounter
      rw [turns_tilt hI, turns_tilt hI, turns_spin hI, h4]; grind
    have : c.inertia ≠ 0 := by grind
    have : c.inertia * ((cutAndCounter c.inertia c.dt c.moment c.counter c.wait c.hold).2 - c.tilt) = 0 := by grind
    grind

end DelayCert

/-- The longest admissible delay of the mirror cut when `fall` steps of free fall follow and the tilt may not exceed
`limit`. -/
structure LatestCert where
  inertia : Rat
  dt : Rat
  moment : Rat
  fall : Nat
  limit : Rat
  delay : Nat

namespace LatestCert
variable (c : LatestCert)

def reach (p : Nat) : Rat := nat p * (nat p + 1 + 2 * nat c.fall)

def faults : List Tag :=
  need (decide (0 < c.inertia ∧ 0 < c.dt ∧ 0 < c.moment)) .parameterNotPositive ++
  need (decide (c.reach c.delay ≤ 2 * c.inertia * c.limit / (c.dt * c.dt * c.moment))) .tiltExceeded ++
  need (decide (2 * c.inertia * c.limit / (c.dt * c.dt * c.moment) < c.reach (c.delay + 1))) .notLatest

/-- A delay of `p` steps keeps the final tilt within the limit exactly when `p ≤ delay`. -/
def Claim : Prop :=
  ∀ p, (turns c.inertia c.dt 0 c.fall (turns c.inertia c.dt c.moment p (0, 0))).2 ≤ c.limit ↔ p ≤ c.delay

theorem reach_mono {p q : Nat} (h : p ≤ q) : c.reach p ≤ c.reach q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold reach
  rw [nat_add]
  have a := nat_nonneg (K := Rat) p
  have b := nat_nonneg (K := Rat) r
  have f := nat_nonneg (K := Rat) c.fall
  have := mul_nonneg a b; have := mul_nonneg b b; have := mul_nonneg b f
  grind

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hI, hdt, hT⟩, h2⟩, h3⟩ := h
  intro p
  rw [delay_bound hI hdt hT p c.fall]
  constructor
  · intro a
    refine Classical.byContradiction fun n => ?_
    have := c.reach_mono (show c.delay + 1 ≤ p by omega)
    exact absurd (Std.lt_of_lt_of_le h3 (Std.le_trans this a)) (Std.lt_irrefl)
  · exact fun a => Std.le_trans (c.reach_mono a) h2

end LatestCert
end RigidityCollapse
