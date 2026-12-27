import HybridAlgebra.Coupling
/-
Certificates as plain data, checkers that list every fault, and soundness: an empty fault list
implies the mathematical claim.
-/
namespace HybridAlgebra
open Grp

/-- Obstructions a checker can report. -/
inductive Tag where
  | notStochastic | notDistribution | alphaMismatch | notContractive | traceStep
  | separationMismatch | boundMismatch
  | shieldDiagonal | shieldOpen | startOutsideShield
  | fiberStep | lawStep | guardFired | outputMismatch
  | edgeViolated | walkBroken | walkOpen | holonomyMismatch | holonomyTrivial
  | weightNegative | edgeOverloaded | floorMismatch | witnessMismatch | notOptimal
  | inputRange | diagonalWrong | crossOpen | rowsEqual | sizeMismatch | messagesSuffice
  deriving DecidableEq, Repr

/-- Report `t` unless `b` holds. -/
def need (b : Bool) (t : Tag) : List Tag := if b then [] else [t]

theorem need_nil {b : Bool} {t : Tag} : need b t = [] ↔ b = true := by
  cases b <;> simp [need]

abbrev Row (n : Nat) := Vector Rat n
abbrev Mat (n : Nat) := Vector (Row n) n

/-- The matrix function of a table. -/
def Mat.fn {n : Nat} (m : Mat n) : Fin n → Fin n → Rat := fun i j => (m.get i).get j

def stochasticB {n : Nat} (m : Mat n) : Bool :=
  decide ((∀ i j, 0 ≤ m.fn i j) ∧ ∀ i, sum (m.fn i) = 1)

def distB {n : Nat} (v : Row n) : Bool := decide ((∀ i, 0 ≤ v.get i) ∧ sum v.get = 1)

theorem stochasticB_sound {n : Nat} {m : Mat n} (h : stochasticB m = true) : Stochastic m.fn :=
  have := of_decide_eq_true h; ⟨this.1, this.2⟩

theorem distB_sound {n : Nat} {v : Row n} (h : distB v = true) : IsDist v.get :=
  have := of_decide_eq_true h; ⟨this.1, this.2⟩

/-- Letters are indices into a list of moves; an unknown letter does nothing. -/
def moveFn {s : Nat} (moves : List (Vector (Fin s) s)) (a : Nat) (i : Fin s) : Fin s :=
  match moves[a]? with
  | none => i
  | some m => m.get i

/-- The last law of a trace that starts at `μ`. -/
def final {n : Nat} : (Fin n → Rat) → List (Row n) → Fin n → Rat
  | μ, [] => μ
  | _, v :: t => final v.get t

/-- Every step of the trace is the exact image of the previous one. -/
def traceB {n : Nat} {A : Type} (K : A → Fin n → Fin n → Rat) :
    List A → (Fin n → Rat) → List (Row n) → Bool
  | [], _, [] => true
  | a :: w, μ, v :: t => decide (∀ k, push μ (K a) k = v.get k) && traceB K w v.get t
  | _, _, _ => false

theorem traceB_sound {n : Nat} {A : Type} {K : A → Fin n → Fin n → Rat} {w : List A}
    {μ : Fin n → Rat} {t : List (Row n)} (h : traceB K w μ t = true) :
    final μ t = runWord K w μ := by
  induction w generalizing μ t with
  | nil =>
    cases t with
    | nil => rfl
    | cons => cases h
  | cons a w ih =>
    cases t with
    | nil => cases h
    | cons v t =>
      simp only [traceB, Bool.and_eq_true, decide_eq_true_eq] at h
      show final v.get t = runWord K w (push μ (K a))
      rw [ih h.2, show push μ (K a) = v.get from funext h.1]

/-! ### Contraction and erasure -/

/-- Two laws sent through a channel after every exact update, with the full trace of both. The
homogeneous chain is the case of the identity update. -/
structure ChainCert (n : Nat) where
  channel : Mat n
  moves : List (Vector (Fin n) n)
  word : List Nat
  mu : Row n
  nu : Row n
  muTrace : List (Row n)
  nuTrace : List (Row n)
  alpha : Rat
  separation : Rat
  bound : Rat

namespace ChainCert
variable {n : Nat} (c : ChainCert n)

def kernel : Nat → Fin n → Fin n → Rat := serial (moveFn c.moves) c.channel.fn

def faults : List Tag :=
  need (stochasticB c.channel) .notStochastic ++
  need (distB c.mu && distB c.nu) .notDistribution ++
  need (decide (HybridAlgebra.alpha c.channel.fn = c.alpha)) .alphaMismatch ++
  need (decide (c.alpha < 1)) .notContractive ++
  need (traceB c.kernel c.word c.mu.get c.muTrace && traceB c.kernel c.word c.nu.get c.nuTrace) .traceStep ++
  need (decide (tv (final c.mu.get c.muTrace) (final c.nu.get c.nuTrace) = c.separation)) .separationMismatch ++
  need (decide (c.alpha ^ c.word.length * tv c.mu.get c.nu.get = c.bound)) .boundMismatch

/-- What an accepted certificate proves. -/
structure Claim : Prop where
  stochastic : Stochastic c.channel.fn
  coefficient : HybridAlgebra.alpha c.channel.fn = c.alpha
  contractive : c.alpha < 1
  separation : tv (runWord c.kernel c.word c.mu.get) (runWord c.kernel c.word c.nu.get) = c.separation
  ceiling : c.separation ≤ c.bound
  bound : c.bound = c.alpha ^ c.word.length * tv c.mu.get c.nu.get
  errorFloor : ∀ g : Fin n → Rat, (∀ a, 0 ≤ g a) → (∀ a, g a ≤ 1) →
    1 - c.separation ≤ totalError g (runWord c.kernel c.word c.mu.get) (runWord c.kernel c.word c.nu.get)

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6, h7⟩, h8⟩, h9⟩ := h
  have hQ := stochasticB_sound h1
  have hμ := distB_sound h2
  have hν := distB_sound h3
  have hs : ∀ a, Stochastic (c.kernel a) := fun a => serial_stochastic hQ a
  rw [traceB_sound h6, traceB_sound h7] at h8
  have hc := serial_contraction (δ := moveFn c.moves) hQ c.word hμ hν
  refine ⟨hQ, h4, h5, h8, ?_, h9.symm, fun g g0 g1 => ?_⟩
  · rw [← h8, ← h9, ← h4]; exact hc
  · rw [← h8]
    exact totalError_ge ((IsDist.runWord hs hμ _).total.trans (IsDist.runWord hs hν _).total.symm) g0 g1

/-- With no moves the certificate is about powers of one matrix. -/
theorem homogeneous (h : c.moves = []) (μ : Fin n → Rat) :
    runWord c.kernel c.word μ = run c.channel.fn μ c.word.length := by
  rw [← runWord_const (A := Nat)]
  congr 1
  funext a s
  simp [kernel, serial, moveFn, h]

end ChainCert

/-! ### Exact separation forever -/

/-- A finite set of ordered pairs of states that one joint step cannot leave. -/
structure ShieldCert (n : Nat) where
  channel : Mat n
  pairs : List (Fin n × Fin n)
  start : Fin n × Fin n

namespace ShieldCert
variable {n : Nat} (c : ShieldCert n)

def faults : List Tag :=
  need (stochasticB c.channel) .notStochastic ++
  need (c.pairs.all fun p => decide (p.1 ≠ p.2)) .shieldDiagonal ++
  need (c.pairs.all fun p => decide (∀ k l, 0 < c.channel.fn p.1 k → 0 < c.channel.fn p.2 l →
    (k, l) ∈ c.pairs)) .shieldOpen ++
  need (decide (c.start ∈ c.pairs)) .startOutsideShield

structure Claim : Prop where
  stochastic : Stochastic c.channel.fn
  eternal : Eternal c.channel.fn (dirac c.start.1) (dirac c.start.2)
  coefficient : ∀ L, alpha (mpow c.channel.fn L) = 1

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hP := stochasticB_sound h1
  have hR : Shield c.channel.fn fun i j => (i, j) ∈ c.pairs :=
    ⟨⟨c.start.1, c.start.2, h4⟩, fun i hi => h2 _ hi rfl, fun i j k l hij => h3 _ hij k l⟩
  have he := hR.eternal hP h4
  exact ⟨hP, he, (sharp_boundary hP).1.1 ⟨_, _, IsDist.dirac _, IsDist.dirac _, he⟩⟩

end ShieldCert

/-! ### A power that mixes although one step does not -/

/-- The powers `P^1, …, P^L` with the coefficients of the first and of the last. -/
structure PowerCert (n : Nat) where
  channel : Mat n
  powers : List (Mat n)
  first : Rat
  last : Rat

namespace PowerCert
variable {n : Nat} (c : PowerCert n)

/-- Each table is the previous one times `P`. -/
def chainB (P : Mat n) : Mat n → List (Mat n) → Bool
  | _, [] => true
  | m, m' :: t => decide (∀ i j, push (m.fn i) P.fn j = m'.fn i j) && chainB P m' t

def lastOf : Mat n → List (Mat n) → Mat n
  | m, [] => m
  | _, m' :: t => lastOf m' t

def faults : List Tag :=
  need (stochasticB c.channel) .notStochastic ++
  need (chainB c.channel c.channel c.powers) .traceStep ++
  need (decide (alpha c.channel.fn = c.first) && decide (alpha (lastOf c.channel c.powers).fn = c.last))
    .alphaMismatch ++
  need (decide (c.last < 1)) .notContractive

structure Claim : Prop where
  stochastic : Stochastic c.channel.fn
  first : alpha c.channel.fn = c.first
  last : alpha (mpow c.channel.fn (c.powers.length + 1)) = c.last
  contractive : c.last < 1
  noEternal : ¬ ∃ μ ν, IsDist μ ∧ IsDist ν ∧ Eternal c.channel.fn μ ν

theorem chainB_sound {P : Mat n} {m : Mat n} {t : List (Mat n)} {L : Nat} (hm : m.fn = mpow P.fn L)
    (h : chainB P m t = true) : (lastOf m t).fn = mpow P.fn (L + t.length) := by
  induction t generalizing m L with
  | nil => exact hm
  | cons m' t ih =>
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : m'.fn = mpow P.fn (L + 1) := by
      funext i j
      rw [← h.1 i j, hm]; rfl
    have := ih h1 h.2
    show (lastOf m' t).fn = _
    rw [this, List.length_cons]; congr 1; omega

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  have hP := stochasticB_sound h1
  have h6 : c.channel.fn = mpow c.channel.fn 1 := by
    funext i
    show _ = push (dirac i) _
    rw [push_dirac]
  have h7 := chainB_sound h6 h2
  rw [h7, Nat.add_comm] at h4
  refine ⟨hP, h3, h4, h5, fun he => ?_⟩
  have := (sharp_boundary hP).1.1 he (c.powers.length + 1)
  rw [h4] at this
  rw [this] at h5
  exact absurd h5 (by decide +kernel)

end PowerCert

/-! ### Split stream -/

/-- A run of the guarded product with its full trace and the law of the final readout. -/
structure SplitCert (nx ns nb : Nat) where
  free : Mat nx
  overrides : List (Mat nx)
  guard : Vector (Option Nat) ns
  moves : List (Vector (Fin ns) ns)
  word : List Nat
  start : Fin ns
  mu : Row nx
  fiberTrace : List (Fin ns)
  lawTrace : List (Row nx)
  quiet : Bool
  exact : Vector (Option (Fin nb)) ns
  guess : Vector (Fin nb) nx
  output : Row nb

namespace SplitCert
variable {nx ns nb : Nat} (c : SplitCert nx ns nb)

/-- Override matrices; an unknown index falls back to the free matrix. -/
def over (y : Nat) : Fin nx → Fin nx → Rat :=
  match c.overrides[y]? with
  | none => c.free.fn
  | some m => m.fn

def δ : Nat → Fin ns → Fin ns := moveFn c.moves

/-- The joint matrix for each letter. -/
def kernel : Nat → Fin nx × Fin ns → Fin nx × Fin ns → Rat :=
  guarded c.free.fn c.over c.guard.get c.δ

def fiberB (δ : Nat → Fin ns → Fin ns) : List Nat → Fin ns → List (Fin ns) → Bool
  | [], _, [] => true
  | a :: w, s, s' :: t => decide (δ a s = s') && fiberB δ w s' t
  | _, _, _ => false

def fiberEnd : Fin ns → List (Fin ns) → Fin ns
  | s, [] => s
  | _, s' :: t => fiberEnd s' t

def lawB (P : Fin nx → Fin nx → Rat) (R : Nat → Fin nx → Fin nx → Rat) (guard : Fin ns → Option Nat)
    (δ : Nat → Fin ns → Fin ns) : List Nat → Fin ns → (Fin nx → Rat) → List (Row nx) → Bool
  | [], _, _, [] => true
  | a :: w, s, μ, v :: t =>
    decide (∀ k, push μ (driver P R (guard s)) k = v.get k) && lawB P R guard δ w (δ a s) v.get t
  | _, _, _, _ => false

def quietB (guard : Fin ns → Option Nat) (δ : Nat → Fin ns → Fin ns) : List Nat → Fin ns → Bool
  | [], _ => true
  | a :: w, s => decide (guard s = none) && quietB guard δ w (δ a s)

def faults : List Tag :=
  need (stochasticB c.free && c.overrides.all stochasticB) .notStochastic ++
  need (distB c.mu) .notDistribution ++
  need (fiberB c.δ c.word c.start c.fiberTrace) .fiberStep ++
  need (lawB c.free.fn c.over c.guard.get c.δ c.word c.start c.mu.get c.lawTrace) .lawStep ++
  need (!c.quiet || quietB c.guard.get c.δ c.word c.start) .guardFired ++
  need (decide (∀ b, push (final c.mu.get c.lawTrace)
    (det fun x => (c.exact.get (act c.δ c.word c.start)).getD (c.guess.get x)) b = c.output.get b))
    .outputMismatch

structure Claim : Prop where
  /-- the joint law is independent, with a point mass on the exact fiber value -/
  joint : runWord c.kernel c.word (prodLaw c.mu.get (dirac c.start))
    = prodLaw (final c.mu.get c.lawTrace) (dirac (fiberEnd c.start c.fiberTrace))
  fiber : fiberEnd c.start c.fiberTrace = act c.δ c.word c.start
  marginal : margX (runWord c.kernel c.word (prodLaw c.mu.get (dirac c.start)))
    = final c.mu.get c.lawTrace
  /-- when the certificate says the guard was quiet, the marginal is the uncoupled law -/
  noInterference : c.quiet = true → final c.mu.get c.lawTrace = run c.free.fn c.mu.get c.word.length
  output : outLaw c.exact.get c.guess.get (runWord c.kernel c.word (prodLaw c.mu.get (dirac c.start)))
    = c.output.get

theorem fiberB_sound {δ : Nat → Fin ns → Fin ns} {w : List Nat} {s : Fin ns} {t : List (Fin ns)}
    (h : fiberB δ w s t = true) : fiberEnd s t = act δ w s := by
  induction w generalizing s t with
  | nil => cases t with
    | nil => rfl
    | cons => cases h
  | cons a w ih => cases t with
    | nil => cases h
    | cons s' t =>
      simp only [fiberB, Bool.and_eq_true, decide_eq_true_eq] at h
      show fiberEnd s' t = act δ w (δ a s)
      rw [ih h.2, h.1]

theorem lawB_sound {P : Fin nx → Fin nx → Rat} {R : Nat → Fin nx → Fin nx → Rat}
    {guard : Fin ns → Option Nat} {δ : Nat → Fin ns → Fin ns} {w : List Nat} {s : Fin ns}
    {μ : Fin nx → Rat} {t : List (Row nx)} (h : lawB P R guard δ w s μ t = true) :
    final μ t = driven P R guard δ w s μ := by
  induction w generalizing s μ t with
  | nil => cases t with
    | nil => rfl
    | cons => cases h
  | cons a w ih => cases t with
    | nil => cases h
    | cons v t =>
      simp only [lawB, Bool.and_eq_true, decide_eq_true_eq] at h
      show final v.get t = driven P R guard δ w (δ a s) (push μ (driver P R (guard s)))
      rw [ih h.2, show push μ (driver P R (guard s)) = v.get from funext h.1]

theorem quietB_sound {guard : Fin ns → Option Nat} {δ : Nat → Fin ns → Fin ns} {w : List Nat}
    {s : Fin ns} (h : quietB guard δ w s = true) : Quiet guard δ w s := by
  induction w generalizing s with
  | nil => trivial
  | cons a w ih =>
    simp only [quietB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ih h.2⟩

theorem sound (h : c.faults = []) : c.Claim := by
  simp only [faults, List.append_eq_nil_iff, need_nil, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e1 := fiberB_sound h3
  have e2 := lawB_sound h4
  have hj : runWord c.kernel c.word (prodLaw c.mu.get (dirac c.start))
      = prodLaw (final c.mu.get c.lawTrace) (dirac (fiberEnd c.start c.fiberTrace)) := by
    rw [e1, e2]; exact guarded_law _ _ _ _ _ _ _
  refine ⟨hj, e1, ?_, fun hq => ?_, ?_⟩
  · rw [hj, margX_prodLaw _ (IsDist.dirac _)]
  · rw [e2]
    refine driven_quiet _ _ _ _ _ _ _ (quietB_sound ?_)
    rw [hq] at h5; simpa using h5
  · rw [hj, e1, outLaw_prodLaw]; exact funext h6

end SplitCert

/-! ### Labelled graphs -/

/-- A labelled graph as tables. -/
structure GraphData (nv ne : Nat) (Γ : Type) where
  edges : Vector (Fin nv × Fin nv × Γ) ne

namespace GraphData
variable {nv ne : Nat} {Γ : Type}

def toGraph (g : GraphData nv ne Γ) : LGraph (Fin nv) (Fin ne) Γ :=
  ⟨fun e => (g.edges.get e).1, fun e => (g.edges.get e).2.1, fun e => (g.edges.get e).2.2⟩

/-- End of the walk that starts at `u`, if consecutive steps fit together. -/
def walkEnd (g : GraphData nv ne Γ) : Fin nv → List (Fin ne × Bool) → Option (Fin nv)
  | u, [] => some u
  | u, s :: p => if g.toGraph.tail s = u then walkEnd g (g.toGraph.head s) p else none

theorem walkEnd_sound {g : GraphData nv ne Γ} {u v : Fin nv} {p : List (Fin ne × Bool)}
    (h : g.walkEnd u p = some v) : g.toGraph.IsWalk u p v := by
  induction p generalizing u with
  | nil => exact Option.some.inj h
  | cons s p ih =>
    unfold walkEnd at h
    split at h
    · rename_i h1; exact ⟨h1, ih h⟩
    · cases h

/-- `none` for a walk that breaks, `some false` for one that does not close. -/
def closesB (g : GraphData nv ne Γ) (u : Fin nv) (p : List (Fin ne × Bool)) : Bool :=
  match g.walkEnd u p with
  | none => true
  | some v => decide (v = u)

theorem closed_sound {g : GraphData nv ne Γ} {u : Fin nv} {p : List (Fin ne × Bool)}
    (h1 : (g.walkEnd u p).isSome = true) (h2 : g.closesB u p = true) : g.toGraph.IsWalk u p u := by
  unfold closesB at h2
  cases h : g.walkEnd u p with
  | none => rw [h] at h1; cases h1
  | some v =>
    rw [h] at h2
    have : v = u := of_decide_eq_true h2
    exact walkEnd_sound (this ▸ h)

end GraphData

/-- A solution of all constraints. -/
structure PotentialCert (nv ne : Nat) (Γ : Type) where
  graph : GraphData nv ne Γ
  potential : Vector Γ nv

namespace PotentialCert
variable {nv ne : Nat} {Γ : Type} [Grp Γ] [DecidableEq Γ] (c : PotentialCert nv ne Γ)

def faults : List Tag :=
  need (decide (∀ e, c.graph.toGraph.SatEdge c.potential.get e)) .edgeViolated

theorem sound (h : c.faults = []) : c.graph.toGraph.Sat c.potential.get := by
  simp only [faults, need_nil, decide_eq_true_eq] at h
  exact h

end PotentialCert

/-- A closed walk with its nontrivial holonomy: the reason to abstain. -/
structure FrustratedCert (nv ne : Nat) (Γ : Type) where
  graph : GraphData nv ne Γ
  start : Fin nv
  walk : List (Fin ne × Bool)
  holonomy : Γ

namespace FrustratedCert
variable {nv ne : Nat} {Γ : Type} [Grp Γ] [DecidableEq Γ] (c : FrustratedCert nv ne Γ)

def faults : List Tag :=
  need (c.graph.walkEnd c.start c.walk).isSome .walkBroken ++
  need (c.graph.closesB c.start c.walk) .walkOpen ++
  need (decide (c.graph.toGraph.hol c.walk = c.holonomy)) .holonomyMismatch ++
  need (decide (c.graph.toGraph.hol c.walk ≠ 1)) .holonomyTrivial

theorem sound (h : c.faults = []) :
    ¬ c.graph.toGraph.Satisfiable ∧ c.graph.toGraph.hol c.walk = c.holonomy := by
  simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨LGraph.frustrated_of_closed_walk (GraphData.closed_sound h1 h2) h4, h3⟩

end FrustratedCert

/-- **The two graph certificates never both pass, and one of them always can.** The abstain
certificate can be taken with at most `n` steps on `n` vertices. -/
theorem graph_certificates_complete {nv ne : Nat} {Γ : Type} [Grp Γ] [DecidableEq Γ]
    (g : GraphData nv ne Γ) :
    ((∃ φ, (PotentialCert.mk g φ).faults = []) ∨
      ∃ u p h, (FrustratedCert.mk g u p h).faults = [] ∧ p.length ≤ nv) ∧
    ¬ ((∃ φ, (PotentialCert.mk g φ).faults = []) ∧ ∃ u p h, (FrustratedCert.mk g u p h).faults = []) := by
  constructor
  · by_cases hs : g.toGraph.Satisfiable
    · left
      obtain ⟨φ, hφ⟩ := hs
      refine ⟨Vector.ofFn φ, ?_⟩
      simp only [PotentialCert.faults, need_nil, decide_eq_true_eq]
      have : (Vector.ofFn φ).get = φ := by
        funext i; simp [Vector.get]; rfl
      rw [this]; exact hφ
    · right
      obtain ⟨u, p, h1, h2, _, h3⟩ := LGraph.exists_short_certificate _ hs
      have hend : ∀ (p : List (Fin ne × Bool)) u v, g.toGraph.IsWalk u p v → g.walkEnd u p = some v := by
        intro p
        induction p with
        | nil => intro u v h; exact congrArg some h
        | cons s p ih =>
          intro u v h
          unfold GraphData.walkEnd
          rw [ite_eq_left h.1]; exact ih _ _ h.2
      refine ⟨u, p, g.toGraph.hol p, ?_, by rw [card_fin] at h3; exact h3⟩
      have h4 := hend p u u h1
      simp [FrustratedCert.faults, need_nil, GraphData.closesB, h4, h2]
  · rintro ⟨⟨φ, hφ⟩, u, p, h, hc⟩
    exact (FrustratedCert.sound _ hc).1 ⟨_, PotentialCert.sound _ hφ⟩

/-- Weighted closed walks against a potential. Equal values, or a gap below 1 with whole-number
costs, prove that the potential is optimal. -/
structure PackingCert (nv ne : Nat) (Γ : Type) where
  graph : GraphData nv ne Γ
  cost : Row ne
  packing : List (Rat × Fin nv × List (Fin ne × Bool))
  floor : Rat
  witness : Vector Γ nv
  minimum : Rat

namespace PackingCert
variable {nv ne : Nat} {Γ : Type} [Grp Γ] [DecidableEq Γ] (c : PackingCert nv ne Γ)

/-- Total weight of the walks that use an edge. -/
def load (e : Fin ne) : Rat :=
  lsum c.packing fun q => if e ∈ q.2.2.map Prod.fst then q.1 else 0

def integralB : Bool := decide (∀ e, (c.cost.get e).den = 1)

def faults : List Tag :=
  need (c.packing.all fun q => decide (0 ≤ q.1)) .weightNegative ++
  need (c.packing.all fun q => (c.graph.walkEnd q.2.1 q.2.2).isSome) .walkBroken ++
  need (c.packing.all fun q => c.graph.closesB q.2.1 q.2.2) .walkOpen ++
  need (c.packing.all fun q => decide (c.graph.toGraph.hol q.2.2 ≠ 1)) .holonomyTrivial ++
  need (decide (∀ e, c.load e ≤ c.cost.get e)) .edgeOverloaded ++
  need (decide (lsum c.packing (fun q => q.1) = c.floor)) .floorMismatch ++
  need (decide (c.graph.toGraph.violation c.cost.get c.witness.get = c.minimum)) .witnessMismatch ++
  need (decide (c.minimum ≤ c.floor) || (c.integralB && decide (c.minimum < c.floor + 1))) .notOptimal

theorem lsum_get {α : Type} (l : List α) (f : α → Rat) :
    sum (fun i : Fin l.length => f (l.get i)) = lsum l f := by
  show lsum (List.finRange l.length) _ = _
  rw [← lsum_map (List.finRange l.length) l.get f]
  congr 1
  apply List.ext_getElem <;> simp

theorem integral_sum {α : Type} (l : List α) (f : α → Rat) (h : ∀ a ∈ l, ∃ z : Int, f a = z) :
    ∃ z : Int, lsum l f = z := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a l ih =>
    obtain ⟨x, hx⟩ := h a (by simp)
    obtain ⟨y, hy⟩ := ih fun b hb => h b (by simp [hb])
    exact ⟨x + y, by rw [lsum_cons, hx, hy, Rat.intCast_add]⟩

theorem sound (h : c.faults = []) :
    (∀ φ, c.minimum ≤ c.graph.toGraph.violation c.cost.get φ) ∧
    c.graph.toGraph.violation c.cost.get c.witness.get = c.minimum := by
  simp only [faults, List.append_eq_nil_iff, need_nil, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨fun φ => ?_, h7⟩
  have hF : c.graph.toGraph.FrustratedFamily (Fin c.packing.length)
      (fun i => (c.packing.get i).2.1) (fun i => (c.packing.get i).2.2) :=
    ⟨fun i => GraphData.closed_sound (h2 _ (List.get_mem _ _)) (h3 _ (List.get_mem _ _)),
     fun i => h4 _ (List.get_mem _ _)⟩
  have hfl := LGraph.weighted_floor hF (y := fun i => (c.packing.get i).1)
    (fun i => h1 _ (List.get_mem _ _)) (c := c.cost.get) (fun e => by
      have := h5 e
      unfold load at this
      rw [← lsum_get] at this
      exact this) φ
  rw [lsum_get c.packing fun q => q.1, h6] at hfl
  rcases h8 with h8 | ⟨h8, h9⟩
  · exact Rat.le_trans h8 hfl
  · -- both sides are integers, and they differ by less than 1
    have hint : ∀ ψ, ∃ z : Int, c.graph.toGraph.violation c.cost.get ψ = z := fun ψ => by
      refine integral_sum _ _ fun e _ => ?_
      split
      · exact ⟨0, rfl⟩
      · have hd : (c.cost.get e).den = 1 := of_decide_eq_true h8 e
        exact ⟨(c.cost.get e).num, Rat.ext rfl hd⟩
    obtain ⟨x, hx⟩ := hint φ
    obtain ⟨y, hy⟩ := hint c.witness.get
    rw [h7] at hy
    rw [hx] at hfl ⊢
    rw [hy] at h9 ⊢
    have : (y : Rat) < ((x + 1 : Int) : Rat) := by
      rw [Rat.intCast_add]
      have : ((1 : Int) : Rat) = 1 := rfl
      grind
    have := Rat.intCast_lt_intCast.1 this
    exact Rat.intCast_le_intCast.2 (by omega)

end PackingCert

/-! ### Interfaces -/

/-- A predicate with the inputs that count. -/
structure Task (U V B : Type) where
  left : U → Bool
  right : V → Bool
  fn : U → V → B

/-- A fooling set for a task, and a message count that it rules out. -/
structure FoolingCert (U V B : Type) where
  pairs : List (U × V)
  value : B
  size : Nat
  messages : Nat

namespace FoolingCert
variable {U V B : Type} [DecidableEq B] (T : Task U V B) (c : FoolingCert U V B)

def faults : List Tag :=
  need (c.pairs.all fun p => T.left p.1 && T.right p.2) .inputRange ++
  need (c.pairs.all fun p => decide (T.fn p.1 p.2 = c.value)) .diagonalWrong ++
  need (decide (∀ i j : Fin c.pairs.length, i < j →
    T.fn (c.pairs.get i).1 (c.pairs.get j).2 ≠ c.value ∨
    T.fn (c.pairs.get j).1 (c.pairs.get i).2 ≠ c.value)) .crossOpen ++
  need (decide (c.pairs.length = c.size)) .sizeMismatch ++
  need (decide (c.messages < c.size)) .messagesSuffice

structure Claim : Prop where
  /-- one way: some admissible input pair is answered wrongly -/
  oneWay : ∀ (enc : U → Fin c.messages) (dec : Fin c.messages → V → B),
    ∃ u v, T.left u = true ∧ T.right v = true ∧ dec (enc u) v ≠ T.fn u v
  /-- two way: every conversation correct on admissible inputs has at least `size` transcripts -/
  twoWay : ∀ p : Protocol U V B, (∀ u v, T.left u = true → T.right v = true → p.eval u v = T.fn u v) →
    c.size ≤ p.leaves ∧ c.size ≤ 2 ^ p.depth

theorem sound (h : c.faults T = []) : c.Claim T := by
  simp only [faults, List.append_eq_nil_iff, need_nil, List.all_eq_true, decide_eq_true_eq,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hF : Fooling T.fn c.value (fun i => (c.pairs.get i).1) (fun i => (c.pairs.get i).2) := by
    refine ⟨fun i => h2 _ (List.get_mem _ _), fun i j hij => ?_⟩
    rcases Nat.lt_or_gt_of_ne fun h => hij (Fin.ext h) with h | h
    · exact h3 i j h
    · exact (h3 j i h).symm
  constructor
  · intro enc dec
    obtain ⟨i, j, h⟩ := fooling_must_fail hF (by omega) enc dec
    exact ⟨_, _, (h1 _ (List.get_mem _ i)).1, (h1 _ (List.get_mem _ j)).2, h⟩
  · intro p hp
    have := p.fooling_bound hF fun i j =>
      hp _ _ (h1 _ (List.get_mem _ i)).1 (h1 _ (List.get_mem _ j)).2
    rw [h4] at this; exact this

end FoolingCert

/-- Pairwise different rows for a task, told apart by a list of probes. -/
structure RowsCert (U V : Type) where
  inputs : List U
  probes : List V
  size : Nat
  messages : Nat

namespace RowsCert
variable {U V B : Type} [DecidableEq B] (T : Task U V B) (c : RowsCert U V)

def faults : List Tag :=
  need (c.inputs.all T.left && c.probes.all T.right) .inputRange ++
  need (decide (∀ i j : Fin c.inputs.length, i < j →
    ∃ v ∈ c.probes, T.fn (c.inputs.get i) v ≠ T.fn (c.inputs.get j) v)) .rowsEqual ++
  need (decide (c.inputs.length = c.size)) .sizeMismatch ++
  need (decide (c.messages < c.size)) .messagesSuffice

theorem sound (h : c.faults T = []) (enc : U → Fin c.messages) (dec : Fin c.messages → V → B) :
    ∃ u v, T.left u = true ∧ T.right v = true ∧ dec (enc u) v ≠ T.fn u v := by
  simp only [faults, List.append_eq_nil_iff, need_nil, List.all_eq_true, decide_eq_true_eq,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨i, j, hij, e⟩ := pigeonhole (show c.messages < c.inputs.length by omega)
    fun i => enc (c.inputs.get i)
  have hsep : ∃ v ∈ c.probes, T.fn (c.inputs.get i) v ≠ T.fn (c.inputs.get j) v := by
    rcases Nat.lt_or_gt_of_ne fun h => hij (Fin.ext h) with h | h
    · exact h2 i j h
    · obtain ⟨v, hv, hne⟩ := h2 j i h
      exact ⟨v, hv, Ne.symm hne⟩
  obtain ⟨v, hv, hne⟩ := hsep
  by_cases ho : dec (enc (c.inputs.get i)) v = T.fn (c.inputs.get i) v
  · refine ⟨c.inputs.get j, v, h1 _ (List.get_mem _ _), h1' _ hv, fun h' => hne ?_⟩
    rw [← ho, ← h']; simp only [e]
  · exact ⟨c.inputs.get i, v, h1 _ (List.get_mem _ _), h1' _ hv, ho⟩

end RowsCert

/-! ### Tasks -/

/-- Equality of numbers below `2^k`. -/
def eqTask (k : Nat) : Task Nat Nat Bool :=
  ⟨fun u => decide (u < 2 ^ k), fun v => decide (v < 2 ^ k), fun u v => decide (u = v)⟩

/-- Disjointness of subsets of `k` points, as bit masks. -/
def disjTask (k : Nat) : Task Nat Nat Bool :=
  ⟨fun u => decide (u < 2 ^ k), fun v => decide (v < 2 ^ k), fun u v => decide (u &&& v = 0)⟩

/-- Completing a group product. -/
def productTask (Γ : Type) [Grp Γ] : Task Γ Γ Γ := ⟨fun _ => true, fun _ => true, fun u v => u * v⟩

/-- An arbitrary finite table. -/
def tableTask {a b : Nat} (t : Vector (Vector Nat b) a) : Task (Fin a) (Fin b) Nat :=
  ⟨fun _ => true, fun _ => true, fun u v => (t.get u).get v⟩

/-- Merge the component names of the two ends of an edge. -/
def relabel (labs : List Nat) (e : Nat × Nat) : List Nat :=
  let x := labs.getD e.1 0
  let y := labs.getD e.2 0
  labs.map fun l => if l = x then y else l

/-- Component names of the vertices `0, …, n-1`. -/
def components (n : Nat) (es : List (Nat × Nat)) : List Nat := es.foldl relabel (List.range n)

/-- Is `t` connected to `s`? -/
def reachB (n s t : Nat) (es : List (Nat × Nat)) : Bool :=
  decide ((components n es).getD s 0 = (components n es).getD t 0)

/-- Undirected `s`-`t` reachability on `n` vertices, with the edges split between the two sides. -/
def reachTask (n : Nat) (s t : Fin n) : Task (List (Fin n × Fin n)) (List (Fin n × Fin n)) Bool :=
  ⟨fun _ => true, fun _ => true,
   fun u v => reachB n s.val t.val ((u ++ v).map fun e => (e.1.val, e.2.val))⟩

theorem Conn.trans' {W : Type} {R : W → W → Prop} {a b c : W} (h1 : Conn R a b) (h2 : Conn R b c) :
    Conn R a c := by
  induction h2 with
  | refl => exact h1
  | step _ h ih => exact ih.step h

theorem Conn.symm' {W : Type} {R : W → W → Prop} {a b : W} (h : Conn R a b) : Conn R b a := by
  induction h with
  | refl => exact .refl
  | step _ h ih => exact Conn.trans' (Conn.refl.step h.symm) ih

theorem Conn.mono {W : Type} {R R' : W → W → Prop} (h : ∀ a b, R a b → R' a b) {a b : W}
    (hc : Conn R a b) : Conn R' a b := by
  induction hc with
  | refl => exact .refl
  | step _ hs ih => exact ih.step (hs.imp (h _ _) (h _ _))

/-- Adding one edge joins at most the two components at its ends. -/
theorem conn_add_edge {es : List (Nat × Nat)} {x y a b : Nat} :
    Conn (fun p q => (p, q) ∈ es ++ [(x, y)]) a b ↔
      Conn (fun p q => (p, q) ∈ es) a b ∨
      (Conn (fun p q => (p, q) ∈ es) a x ∧ Conn (fun p q => (p, q) ∈ es) y b) ∨
      (Conn (fun p q => (p, q) ∈ es) a y ∧ Conn (fun p q => (p, q) ∈ es) x b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | @step b c _ hbc ih =>
      have old : (b, c) ∈ es ∨ (c, b) ∈ es →
          Conn (fun p q => (p, q) ∈ es) a c ∨ (Conn (fun p q => (p, q) ∈ es) a x ∧
          Conn (fun p q => (p, q) ∈ es) y c) ∨ (Conn (fun p q => (p, q) ∈ es) a y ∧
          Conn (fun p q => (p, q) ∈ es) x c) := by
        intro hs
        rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inl (h.step hs)
        · exact Or.inr (Or.inl ⟨h, h'.step hs⟩)
        · exact Or.inr (Or.inr ⟨h, h'.step hs⟩)
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hbc
      rcases hbc with (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)
      · exact old (Or.inl h)
      · rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inr (Or.inl ⟨h, .refl⟩)
        · exact Or.inr (Or.inl ⟨h, .refl⟩)
        · exact Or.inl h
      · exact old (Or.inr h)
      · rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inr (Or.inr ⟨h, .refl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, .refl⟩)
  · have up : ∀ {p q}, Conn (fun p q => (p, q) ∈ es) p q →
        Conn (fun p q => (p, q) ∈ es ++ [(x, y)]) p q :=
      fun h => h.mono fun _ _ h => List.mem_append_left _ h
    have new : Conn (fun p q => (p, q) ∈ es ++ [(x, y)]) x y :=
      Conn.refl.step (Or.inl (by simp))
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact up h
    · exact ((up h).trans' new).trans' (up h')
    · exact ((up h).trans' new.symm').trans' (up h')

theorem components_spec {n : Nat} {es : List (Nat × Nat)} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (components n es).length = n ∧ ∀ a b, a < n → b < n →
      ((components n es).getD a 0 = (components n es).getD b 0 ↔
        Conn (fun p q => (p, q) ∈ es) a b) := by
  -- induction from the back, one edge at a time
  have key : ∀ r : List (Nat × Nat), (∀ e ∈ r, e.1 < n ∧ e.2 < n) →
      (components n r.reverse).length = n ∧ ∀ a b, a < n → b < n →
      ((components n r.reverse).getD a 0 = (components n r.reverse).getD b 0 ↔
        Conn (fun p q => (p, q) ∈ r.reverse) a b) := by
    intro r
    induction r with
    | nil =>
      intro _
      refine ⟨by simp [components], fun a b ha hb => ?_⟩
      have e : ∀ x, x < n → (components n ([] : List (Nat × Nat)).reverse).getD x 0 = x := by
        intro x hx; simp [components, List.getD, hx]
      rw [e a ha, e b hb]
      constructor
      · rintro rfl; exact .refl
      · intro hc
        cases hc with
        | refl => rfl
        | step _ hs => simp at hs
    | cons e r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih fun e' he' => hr e' (by simp [he'])
      obtain ⟨x, y⟩ := e
      have hxy : x < n ∧ y < n := hr (x, y) (by simp)
      have hc : components n ((x, y) :: r).reverse = relabel (components n r.reverse) (x, y) := by
        simp [components, List.foldl_append]
      rw [hc]
      generalize components n r.reverse = labs at h1 h2
      have hget : ∀ a, a < n → (relabel labs (x, y)).getD a 0
          = if labs.getD a 0 = labs.getD x 0 then labs.getD y 0 else labs.getD a 0 := by
        intro a ha
        have ha' : a < labs.length := by omega
        simp [relabel, List.getD, ha']; rfl
      refine ⟨by simp [relabel, h1], fun a b ha hb => ?_⟩
      rw [hget a ha, hget b hb, List.reverse_cons, conn_add_edge, ← h2 a b ha hb,
        ← h2 a x ha hxy.1, ← h2 y b hxy.2 hb, ← h2 a y ha hxy.2, ← h2 x b hxy.1 hb]
      generalize labs.getD a 0 = la
      generalize labs.getD b 0 = lb
      generalize labs.getD x 0 = lx
      generalize labs.getD y 0 = ly
      by_cases h3 : la = lx <;> by_cases h4 : lb = lx <;> simp only [h3, h4, ite_true, ite_false] <;> grind
  have := key es.reverse fun e he => h e (List.mem_reverse.1 he)
  rwa [List.reverse_reverse] at this

/-- The computed answer is true connectivity in the union of the two edge sets. -/
theorem reachTask_correct {n : Nat} (s t : Fin n) (u v : List (Fin n × Fin n)) :
    (reachTask n s t).fn u v = true ↔
      Conn (both (fun a b => (a, b) ∈ u) fun a b => (a, b) ∈ v) s t := by
  let es : List (Nat × Nat) := (u ++ v).map fun e => (e.1.val, e.2.val)
  have hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
    intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
    exact ⟨p.1.isLt, p.2.isLt⟩
  have hmem : ∀ a b : Fin n, (a.val, b.val) ∈ es ↔ (a, b) ∈ u ∨ (a, b) ∈ v := by
    intro a b
    rw [← List.mem_append]
    constructor
    · intro h
      obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      have h1 := Fin.ext (Prod.mk.inj e).1
      have h2 := Fin.ext (Prod.mk.inj e).2
      rwa [← h1, ← h2]
    · exact fun h => List.mem_map.2 ⟨(a, b), h, rfl⟩
  have h := (components_spec hes).2 s.val t.val s.isLt t.isLt
  show decide _ = true ↔ _
  rw [decide_eq_true_iff]
  refine h.trans ⟨fun hc => ?_, fun hc => ?_⟩
  · have key : ∀ b, Conn (fun p q => (p, q) ∈ es) s.val b →
        ∃ hb : b < n, Conn (both (fun a b => (a, b) ∈ u) fun a b => (a, b) ∈ v) s ⟨b, hb⟩ := by
      intro b hb
      induction hb with
      | refl => exact ⟨s.isLt, .refl⟩
      | @step b c _ hs ih =>
        obtain ⟨hb, ih⟩ := ih
        have hc : c < n := hs.elim (fun h => (hes _ h).2) (fun h => (hes _ h).1)
        exact ⟨hc, ih.step (hs.imp (hmem ⟨b, hb⟩ ⟨c, hc⟩).1 (hmem ⟨c, hc⟩ ⟨b, hb⟩).1)⟩
    exact (key _ hc).2
  · clear h
    induction hc with
    | refl => exact .refl
    | step _ hs ih => exact ih.step (hs.imp (hmem _ _).2 (hmem _ _).2)

end HybridAlgebra
