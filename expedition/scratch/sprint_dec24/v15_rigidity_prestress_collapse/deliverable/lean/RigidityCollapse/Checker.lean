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
  | notInvolution | frameNotMirrored | stateNotMirrored | loadNotMirrored
  | supportInside | balanceMismatch | momentMismatch | releaseMismatch
  | limitExceeded | momentOpen | priceInfeasible | totalMismatch | notLeast
  | notStopped | notShortest | tiltMismatch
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
end RigidityCollapse
