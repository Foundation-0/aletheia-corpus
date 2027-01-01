import Continuum.MixedExpanded
import Foundations.Closed
namespace CanonicalContinuum.Long
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Successor
variable {s₀ s₁ : Presentation} {U D G H P R Q T X A Y S : Z} {δ α β η : UniversalDet.Ord}
open UniversalDet.Foundations UniversalDet.Foundations.Berkeley
open UniversalDet.Companion CanonicalContinuum.Definition CanonicalContinuum.Referee
variable {z : Z} {π : Z → Prop}
local notation "L₁" => extension D G
local notation "L₂" => extension D H
local notation "I₀" => η.toZFSet
local notation "J₁" => Expanded.carrier (N (extension D G))

namespace Restores
variable (w : Restores s₀ U D G P R)
include w

theorem canonical : J₁ = Successor.next s₀ language D :=
  identify_universal w.present w.exterior w.basis.dc w.common w.joins Berkeley.One.interpretation

theorem carrier : J₁ ⊆ D := by
  rw [w.canonical]
  exact sep_subset

theorem definable : Definition.Class L₁ ZFSet.IsOrdinal J₁ := by
  apply ((Pred.pure language.inside).relabel (fun _ => ())).change
  intro v h
  exact (Berkeley.describes w.zfc.1).inside _ (h ())

theorem ord (h : I₀ ∈ D) : I₀ ∈ J₁ :=
  (Berkeley.search w.zfc (extension_countable w.count G) w.large
    Concrete.tower_theorem).canonical.ordinals _ (w.present.sub h) (isOrdinal_toZFSet _)

theorem determined : AllGroundGames J₁ L₁ :=
  (UniversalDet.Foundations.Closed.games w.zfc (extension_countable w.count G)
    (unbounded_supercompacts w.zfc.1 w.large)).2.1

theorem lower (old : ∀ y ∈ L₁, π y → y ∈ D) (o : ∀ y : Z, y.IsOrdinal → π y)
    (x : X ∈ D) (p : IsPayoff L₁ X A) (a : Def L₁ π A) : IsPayoff D X A ∧ Def D π A :=
  w.prefixes.down o (fun _ i j => parameter (old _ i j) j) x p a

theorem hod : HOD J₁ ⊆ HOD L₁ ∧ HOD L₁ ⊆ HOD D :=
  ⟨inner_hod (Berkeley.sub _) w.definable,w.prefixes.hod_down⟩

end Restores

namespace Linked
variable (c : Linked s₀ s₁ U D G P R H Q T)
include c

theorem verdicts (x : X ∈ D) (a : A ∈ D) :
    (∀ i, Wins L₁ X A i ↔ Wins L₂ X A i) ∧
      (WinnerIn L₁ X A ↔ WinnerIn L₂ X A) ∧
      (¬WinnerIn L₁ X A ↔ ¬WinnerIn L₂ X A) ∧
      ¬ (Wins L₁ X A .first ∧ Wins L₂ X A .second) := by
  have l := c.left.prefixes
  have r := c.right.prefixes
  have j (i) := (l.games x a i).trans (r.games x a i).symm
  have e := (l.winner x a).trans (r.winner x a).symm
  exact ⟨j,e,not_congr e,fun h => exclusive r.model.1 (r.sub x) ((j _).mp h.1) h.2⟩

theorem common (x : X ∈ L₁) (y : X ∈ L₂) (a : A ∈ L₁) (b : A ∈ L₂) :
    (∀ i, Wins L₁ X A i ↔ Wins L₂ X A i) ∧ (¬WinnerIn L₁ X A ↔ ¬WinnerIn L₂ X A) :=
  let h := c.verdicts (c.meet x y) (c.meet a b)
  ⟨h.1,h.2.2.1⟩

theorem canonical_games (x : X ∈ J₁) (n : X.Nonempty) (a : IsPayoff J₁ X A) :
    WinnerIn L₁ X A ∧ WinnerIn L₂ X A ∧ ∀ i, Wins L₁ X A i ↔ Wins L₂ X A i := by
  have p := c.verdicts (c.left.carrier x) (c.left.carrier a.1)
  have h := c.left.determined X x n A a
  exact ⟨h,p.2.1.mp h,p.1⟩

theorem psi (h : Psi D) : UniversalOD L₁ ∧ UniversalOD L₂ :=
  ⟨c.left.prefixes.sufficient h,c.right.prefixes.sufficient h⟩

theorem exact (h : Definition.Class L₂ ZFSet.IsOrdinal D) :
    (UniversalOD L₁ ∧ UniversalOD L₂ ↔ Psi D) ∧
      (UniversalOD L₂ ↔ Holds D psiFormula Empty.elim) ∧
      (UniversalOD L₂ ↔ Scheme D) ∧ (UniversalOD L₂ ↔ ODSystems D) :=
  ⟨⟨fun a => (c.right.prefixes.exact_test h).mp a.2,c.psi⟩,
    c.right.prefixes.sentence_test h,c.right.prefixes.scheme_test h,
    (c.right.prefixes.exact_test h).trans (systems_iff c.right.prefixes.ground)⟩

end Linked
end
end CanonicalContinuum.Long
