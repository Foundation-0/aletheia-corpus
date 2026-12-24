/-!
# Finite derivations across languages

Each site has its own formula type. A message licenses one specified pair of
formulas. Every compatible world must agree on that pair's meaning. The graph
of sites can contain cycles, but a derivation must have a finite proof tree.
-/

namespace Formality.Transfer

universe u v w t

/-- The finitary rules, input permissions and directed bridges of a network. -/
structure Network (Site : Type u) (F : Site → Type v) where
  input : (i : Site) → F i → Prop
  rule : (i : Site) → (n : Nat) → (Fin n → F i) → F i → Prop
  bridge : (i j : Site) → F i → F j → Prop

variable {Site : Type u} {F : Site → Type v}

/-- A rule has one child for each premise. A message has a child at its source. -/
inductive Derivation (N : Network Site F) : (i : Site) → F i → Type (max u v) where
  | input {i} {a : F i} (permitted : N.input i a) :
      Derivation N i a
  | infer {i n} {premises : Fin n → F i} {a : F i}
      (permitted : N.rule i n premises a)
      (children : ∀ k, Derivation N i (premises k)) :
      Derivation N i a
  | send {i j} {a : F i} {b : F j}
      (permitted : N.bridge i j a b) (source : Derivation N i a) :
      Derivation N j b

variable {N : Network Site F} {i : Site} {a : F i} {W : Type w}

/-- One possible world for the whole network. No total translation is assumed. -/
structure Compatible (N : Network Site F) (sem : (i : Site) → F i → W → Prop)
    (world : W) : Prop where
  inputs : ∀ {i} {a : F i}, N.input i a → sem i a world
  rules : ∀ {i n} {ps : Fin n → F i} {a : F i}, N.rule i n ps a →
    (∀ k, sem i (ps k) world) → sem i a world
  messages : ∀ {i j} {a : F i} {b : F j}, N.bridge i j a b →
    (sem i a world ↔ sem j b world)

/-- Every distributed conclusion holds in each compatible world. -/
theorem sound {sem : (i : Site) → F i → W → Prop} {world : W}
    (d : Derivation N i a) (h : Compatible N sem world) : sem i a world := by
  induction d with
  | input permitted => exact h.inputs permitted
  | infer permitted _ ih => exact h.rules permitted ih
  | send permitted _ ih => exact (h.messages permitted).mp ih


/-! ## Replaying a particular tree in a receiving calculus

The receiver has formulas G and a derivability predicate Proves. The relation
represents specifies acceptable translations. It can be partial and need
not be unique. A replay chooses a target only for each node actually used.
-/

variable {G : Type t}

/-- The receiver must discharge each leaf and justify the transfer of
derivability across each rule and message used by the given tree. -/
inductive Replay (represents : (i : Site) → F i → G → Prop) (Proves : G → Prop) :
    {i : Site} → {a : F i} → Derivation N i a → G → Prop where
  | input {i} {a : F i} {h : N.input i a} {goal : G}
      (named : represents i a goal) (discharged : Proves goal) :
      Replay represents Proves (.input h) goal
  | infer {i n} {ps : Fin n → F i} {a : F i} {h : N.rule i n ps a}
      {children : ∀ k, Derivation N i (ps k)} {targets : Fin n → G} {goal : G}
      (named : represents i a goal)
      (subplans : ∀ k, Replay represents Proves (children k) (targets k))
      (preserves : (∀ k, Proves (targets k)) → Proves goal) :
      Replay represents Proves (.infer h children) goal
  | send {i j} {a : F i} {b : F j} {h : N.bridge i j a b}
      {source : Derivation N i a} {origin goal : G}
      (named : represents j b goal)
      (subplan : Replay represents Proves source origin)
      (transfers : Proves origin → Proves goal) :
      Replay represents Proves (.send h source) goal

variable {represents : (i : Site) → F i → G → Prop} {Proves : G → Prop}
  {d : Derivation N i a} {goal : G}

/-- Replay gives a derivation of the translated conclusion at the receiver. -/
theorem replay (plan : Replay represents Proves d goal) :
    represents i a goal ∧ Proves goal := by
  induction plan with
  | input named discharged => exact ⟨named, discharged⟩
  | infer named _ preserves ih => exact ⟨named, preserves (fun k => (ih k).2)⟩
  | send named _ transfers ih => exact ⟨named, transfers ih.2⟩

/-- An independent proof barrier precludes such a replay of any source tree. -/
theorem no_replay (blocked : ¬ Proves goal) : ¬ Replay represents Proves d goal :=
  fun plan => blocked (replay plan).2

/-- A sufficient condition that works for any tree with a represented root.
For each named conclusion, choose translations of the required premises whose
proofs suffice. Conclusions without a translation impose no obligation. -/
structure Simulation (N : Network Site F)
    (represents : (i : Site) → F i → G → Prop) (Proves : G → Prop) : Prop where
  inputs : ∀ {i} {a : F i} {b}, N.input i a → represents i a b → Proves b
  rules : ∀ {i n} {ps : Fin n → F i} {a : F i} {b},
    N.rule i n ps a → represents i a b →
    ∃ ts : Fin n → G, (∀ k, represents i (ps k) (ts k)) ∧
      ((∀ k, Proves (ts k)) → Proves b)
  messages : ∀ {i j} {a : F i} {b : F j} {g},
    N.bridge i j a b → represents j b g →
    ∃ t, represents i a t ∧ (Proves t → Proves g)

/-- Construct a replay by working backwards from the chosen target formula. -/
theorem simulation_replays (h : Simulation N represents Proves)
    (tree : Derivation N i a) (named : represents i a goal) :
    Replay represents Proves tree goal := by
  induction tree generalizing goal with
  | input permitted => exact .input named (h.inputs permitted named)
  | infer permitted _ ih =>
    obtain ⟨targets, translated, step⟩ := h.rules permitted named
    exact .infer named (fun k => ih k (translated k)) step
  | send permitted _ ih =>
    obtain ⟨origin, translated, step⟩ := h.messages permitted named
    exact .send named (ih translated) step

theorem transfer (h : Simulation N represents Proves)
    (tree : Derivation N i a) (named : represents i a goal) : Proves goal :=
  (replay (simulation_replays h tree named)).2

end Formality.Transfer
