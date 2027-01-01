import HarnessLisp.RelayComplete
import HarnessLisp.RelayReference
import HarnessLisp.RelayFinite
import HarnessLisp.ProductFormat
import HarnessLisp.WidthMinimum

/-! Unique minimization of external recovery information. This is the
    point where the earlier stateful classification enters the proof. -/
namespace HarnessLisp.Relay
open Unmarked Recovery RichTree

variable {M N : System}

theorem least : Optimal T ∧ Minimum T 1 := by
  have sw := software_of_strong DataMain.tree UniversalIso.computed ⟨RichLive.strong⟩
  have one : Feasible T 1 := ⟨id, reference⟩
  exact ⟨⟨sw, 1, one, fun _ _ _ h => bound h⟩, one, fun _ h => bound h⟩

theorem optimum : Optimal M ↔ Software M ∧ Feasible M 1 := by
  constructor
  · rintro ⟨sw, k, h, best⟩
    have eq := Nat.le_antisymm (best T least.1.1 1 least.2.1) (bound h)
    exact ⟨sw, eq ▸ h⟩
  · rintro ⟨sw, h⟩
    exact ⟨sw, 1, h, fun _ _ _ p => bound p⟩

/-- The old completeness predicate is exactly global optimality.
    Neither implication here uses the classification theorem. -/
theorem complete_iff : Optimal M ↔ UniversalHarness.Complete M := by
  rw [optimum]
  constructor
  · exact fun ⟨sw, one⟩ => complete sw one
  · rintro ⟨a, e, rest⟩
    exact of_acceptable a e ((UniversalIso.conditions e).mp rest)

theorem characterization : Optimal M ↔ Nonempty (Iso M T) :=
  complete_iff.trans UniversalIso.characterization

theorem unique (h : Optimal M) (q : Optimal N) : Nonempty (Iso M N) :=
  UniversalIso.categorical (complete_iff.mp h) (complete_iff.mp q)

/-- Autonomous enumeration and internal self-replacement are consequences
    of optimality. They are not needed to define the recovery cost. -/
theorem internal (h : Optimal M) :
    Width.Candidate M ∧ M.Evolves ∧ Width.Minimum M 3 ∧
    ∃ a : M.X, Width.Generates M (fun _ : Fin 1 => a) := by
  have c := complete_iff.mp h
  have w := Width.complete_minimum c
  exact ⟨Width.complete c, (UniversalFeatures.capable c).2.2, w, (Width.rank_one w.1).1⟩

/-- The earlier tie is a genuine competitor with effective evaluation
    and composition. It loses on every finite recovery budget. -/
theorem separate : Software Product.D ∧ Width.Candidate Product.D ∧
    Width.Minimum Product.D 3 ∧ (∃ a : Product.D.X, Width.Generates Product.D (fun _ : Fin 1 => a)) ∧
    ∀ k, ¬ Feasible Product.D k := by
  obtain ⟨a, e⟩ := Product.computed
  refine ⟨software_of_strong a e Width.product.2.2, Width.product,
    ⟨Width.product_upper, fun _ h => Width.bound Width.product.1 h⟩,
    (Width.rank_one Width.product_upper).1, ?_⟩
  rintro _ ⟨_, read, route⟩
  exact no_pair read route

theorem no_sync (A B : System) (l : ∃ x y : A.X, x ≠ y) (r : ∃ x y : B.X, x ≠ y) :
    ¬ Optimal (PointTest.sync A B) := by
  intro h
  obtain ⟨f⟩ := characterization.mp h
  exact PointTest.no_sync A B l r ((PointTest.invariant f).mpr PointTest.reference)

theorem intermediate : ∃ M : System, Software M ∧ Minimum M 2 := by
  obtain ⟨P, sw, found, missing⟩ := two
  refine ⟨P, sw, found, fun k h => ?_⟩
  have pos := bound h
  have ne : k ≠ 1 := by
    rintro rfl
    exact missing h
  omega

end HarnessLisp.Relay
