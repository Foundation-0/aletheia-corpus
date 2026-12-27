import GridResilience.Inertia
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace GridResilience
/-! ## 7. From fractions to every ordered field

Each lemma says that a relation checked on rational data still holds after the data are read in `K`. -/
namespace Emb
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {φ : Rat → K} (E : Emb φ)
include E

theorem two : φ 2 = 2 := by
  have : (2 : Rat) = 1 + 1 := by grind
  rw [this, E.add, E.one]; grind
theorem four : φ 4 = 4 := by
  have : (4 : Rat) = 2 + 2 := by grind
  rw [this, E.add, E.two]; grind
theorem nonneg {a : Rat} : 0 ≤ φ a ↔ 0 ≤ a := by have := E.le (a := 0) (b := a); rwa [E.zero] at this
theorem positive {a : Rat} : 0 < φ a ↔ 0 < a := by have := E.lt (a := 0) (b := a); rwa [E.zero] at this
theorem negative {a : Rat} : φ a < 0 ↔ a < 0 := by have := E.lt (a := a) (b := 0); rwa [E.zero] at this

theorem drop (N : Net) (v : Nat → Rat) (e : Nat) : φ (drop N v e) = GridResilience.drop N (fun i => φ (v i)) e := E.sub _ _
theorem div' (N : Net) (f : Nat → Rat) (i : Nat) : φ (GridResilience.div N f i) = GridResilience.div N (fun e => φ (f e)) i := by
  unfold GridResilience.div; rw [E.sum]
  exact sum_congr fun e _ => by rw [E.mul, E.sub, E.delta, E.delta]
theorem carries {N : Net} {p f : Nat → Rat} (h : Carries N p f) : Carries N (fun i => φ (p i)) (fun e => φ (f e)) :=
  fun i hi => by rw [← E.div', h i hi]
theorem carries' {N : Net} {p f : Nat → Rat} {p' f' : Nat → K} (h : Carries N p f) (hp : ∀ i, φ (p i) = p' i)
    (hf : ∀ e, φ (f e) = f' e) : Carries N p' f' := fun i hi => by
  rw [← hp i, ← h i hi, E.div']; exact div_congr (fun e _ => (hf e).symm) i
theorem lineFlow (N : Net) (b v : Nat → Rat) (e : Nat) :
    φ (GridResilience.lineFlow N b v e) = GridResilience.lineFlow N (fun e => φ (b e)) (fun i => φ (v i)) e := by
  unfold GridResilience.lineFlow; rw [E.mul, E.drop]
theorem solves {N : Net} {b p v : Nat → Rat} (h : Solves N b p v) :
    Solves N (fun e => φ (b e)) (fun i => φ (p i)) (fun i => φ (v i)) :=
  E.carries' h (fun _ => rfl) fun e => E.lineFlow N b v e
theorem transfer {N : Net} {b h : Nat → Rat} {s t : Nat} (H : Transfer N b s t h) :
    Transfer N (fun e => φ (b e)) s t (fun i => φ (h i)) :=
  E.carries' H (fun i => by rw [E.sub, E.delta, E.delta]) fun e => E.lineFlow N b h e
theorem energy (N : Net) (r f : Nat → Rat) :
    φ (GridResilience.energy N r f) = GridResilience.energy N (fun e => φ (r e)) (fun e => φ (f e)) := by
  unfold GridResilience.energy; rw [E.sum]; exact sum_congr fun e _ => by rw [E.mul, E.mul]
theorem loss (N : Net) (c x : Nat → Rat) :
    φ (GridResilience.loss N c x) = GridResilience.loss N (fun e => φ (c e)) (fun i => φ (x i)) := by
  unfold GridResilience.loss; rw [E.sum]; exact sum_congr fun e _ => by rw [E.mul, E.mul, E.drop]
theorem bit (b : Bool) : φ (GridResilience.bit b) = GridResilience.bit b := by
  cases b
  · exact E.zero
  · exact E.one
theorem inside (N : Net) (S : Nat → Bool) (p : Nat → Rat) :
    φ (GridResilience.inside N S p) = GridResilience.inside N S (fun i => φ (p i)) := by
  unfold GridResilience.inside; rw [E.sum]; exact sum_congr fun i _ => by rw [E.mul, E.bit]
theorem across (N : Net) (S : Nat → Bool) (k : Nat → Rat) :
    φ (GridResilience.across N S k) = GridResilience.across N S (fun e => φ (k e)) := by
  unfold GridResilience.across; rw [E.sum]
  exact sum_congr fun e _ => by split
                                · exact E.zero
                                · rfl
theorem delay (a c f : Nat → Rat) (e : Nat) :
    φ (delay a c f e) = GridResilience.delay (fun e => φ (a e)) (fun e => φ (c e)) (fun e => φ (f e)) e := by
  unfold GridResilience.delay; rw [E.add, E.mul]
theorem wardrop {N : Net} {a c : Nat → Rat} {s t : Nat} {d : Rat} {f w : Nat → Rat} (W : Wardrop N a c s t d f w) :
    Wardrop N (fun e => φ (a e)) (fun e => φ (c e)) s t (φ d) (fun e => φ (f e)) (fun i => φ (w i)) where
  carries := E.carries' W.carries (fun i => by unfold demand; rw [E.mul, E.sub, E.delta, E.delta]) fun _ => rfl
  nonneg e he := E.nonneg.2 (W.nonneg e he)
  noShortcut e he := by rw [← E.delay, ← E.add]; exact E.le.2 (W.noShortcut e he)
  usedTight e he p := by rw [← E.delay, ← E.add]; exact congrArg φ (W.usedTight e he (E.positive.1 p))
theorem lodf (N : Net) (b h : Nat → Rat) (l e : Nat) :
    φ (lodf N b h l e) = GridResilience.lodf N (fun e => φ (b e)) (fun i => φ (h i)) l e := by
  unfold GridResilience.lodf; rw [E.div, E.sub, E.one, E.lineFlow, E.lineFlow]
theorem mask (on : Nat → Bool) (b : Nat → Rat) :
    (fun e => φ (GridResilience.mask on b e)) = GridResilience.mask on fun e => φ (b e) := by
  funext e; unfold GridResilience.mask; split
  · rfl
  · exact E.zero
theorem trip {N : Net} {b C p : Nat → Rat} {on on' : Nat → Bool} (h : Trip N b C p on on') :
    Trip N (fun e => φ (b e)) (fun e => φ (C e)) (fun i => φ (p i)) on on' := by
  obtain ⟨v, s, ⟨e, he, oe, bad⟩, q⟩ := h
  have s' := E.solves s
  rw [E.mask] at s'
  have fl : ∀ e, GridResilience.lineFlow N (GridResilience.mask on fun e => φ (b e)) (fun i => φ (v i)) e
      = φ (GridResilience.lineFlow N (GridResilience.mask on b) v e) := fun e => by
    rw [E.lineFlow, E.mask]
  refine ⟨_, s', ⟨e, he, oe, ?_⟩, fun e he => ?_⟩
  · rw [fl, E.within]; exact bad
  · rw [fl, E.within]; exact q e he
theorem chain {N : Net} {b C p : Nat → Rat} {k : Nat} {on on' : Nat → Bool} (h : Chain N b C p k on on') :
    Chain N (fun e => φ (b e)) (fun e => φ (C e)) (fun i => φ (p i)) k on on' := by
  induction h with
  | done on => exact .done on
  | round t _ ih => exact .round (E.trip t) ih
theorem sn (N : Net) (x y : Nat → Rat) (e : Nat) :
    φ (sn N x y e) = GridResilience.sn N (fun i => φ (x i)) (fun i => φ (y i)) e := by
  unfold GridResilience.sn; rw [E.sub, E.mul, E.mul]
theorem routed {N : Net} {q : Nat → Rat} {g : Nat → Nat → Rat} (R : Routed N q g) :
    Routed N (fun j => φ (q j)) (fun i e => φ (g i e)) := fun i hi =>
  E.carries' (R i hi) (fun j => by rw [E.sub, E.delta]) fun _ => rfl
theorem routeCost (N : Net) (c : Nat → Rat) (g : Nat → Nat → Rat) :
    φ (routeCost N c g) = GridResilience.routeCost N (fun e => φ (c e)) (fun i e => φ (g i e)) := by
  unfold GridResilience.routeCost; rw [E.sum]
  exact sum_congr fun i _ => by
    rw [E.energy]; unfold GridResilience.energy; exact sum_congr fun e _ => by simp only [E.inv]
theorem govRun (M D k h P : Rat) : ∀ n, GridResilience.govRun (φ M) (φ D) (φ k) (φ h) (φ P) n
      = (φ (GridResilience.govRun M D k h P n).1, φ (GridResilience.govRun M D k h P n).2)
  | 0 => by show ((0 : K), (0 : K)) = (φ 0, φ 0); rw [E.zero]
  | n + 1 => by
    show govNext _ _ _ _ _ (GridResilience.govRun _ _ _ _ _ n) = (φ (govNext M D k h P _).1, φ (govNext M D k h P _).2)
    rw [govRun M D k h P n]
    simp only [govNext, E.sub, E.mul, E.div, E.add, E.two, E.four]
end Emb

/-- `Q` holds in every linearly ordered field, for every way of reading the rationals in it. -/
def Everywhere (Q : (K : Type) → [Field K] → [LE K] → [LT K] → (Rat → K) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] (φ : Rat → K),
    Emb φ → Q K φ
end GridResilience
