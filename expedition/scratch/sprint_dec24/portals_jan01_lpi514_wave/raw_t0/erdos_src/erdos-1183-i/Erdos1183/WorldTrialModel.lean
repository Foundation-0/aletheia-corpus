import Erdos1183.WorldTrialPins
import Erdos1183.WorldModel

/-! The post-round reference representation, with its unconditional
ordinary table law, is valid for every earlier cutoff. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
variable [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

def Presentation.sweep [Fintype α] (a : Presentation P S A B D J V R Ξ Y ι) (v : P.Batch J S L)
    (hb : B ≤ J) :
    Presentation P S A B D (nextEpoch J) V (P.ink J S L R)
      Ξ Y (ι ⊕ (P.task J S L R).Label) where
  source := (P.task J S L R).adjoin a.source
  pins := a.pins.install P S L J R
  frozen := a.frozen
  valid := a.valid.install
  reserved ξ := ⟨(a.reserved ξ).pos,(a.reserved ξ).precise,
    (a.reserved ξ).rich,(a.reserved ξ).floor⟩
  decoded := by
    intro ξ y
    let old := a.decoded ξ y
    let f := ((P.task J S L R).adjoin a.source).decode ξ y
    let q := (a.source.bank ξ y).join (P.task J S L R).coins
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro z
      exact (ink_prior (w := f z) hb).trans (old.earlier (Bank.left z))
    · exact fun z i hi ht x hx => old.sign (Bank.left z) _ hi ht _ hx
    · exact fun i hi ht x hx => old.fair _ hi ht _ hx
    · intro z u hu ht l hl x hx
      change (P.ink J S L R (f z)).trial u l x = _
      rcases lt_or_ge u J with hj|hj
      · rw [Pins.uninstalled hj,ink_before hj]
        exact old.trial (Bank.left z) _ hu hj _ hl _ hx
      have hm := table_entry (P := P) (S := S) R L hj ht hl
      rw [Pins.installed hm hx,ink_new hm (⟨x,hx⟩ : S)]
      simp only [unwrap,dite_eq_left hm]
      rfl
    · intro u hu ht l hl x hx
      rcases lt_or_ge u J with hj|hj
      · rw [Pins.uninstalled hj]
        exact old.rate _ hu hj _ hl _ hx
      rw [Pins.installed (table_entry R L hj ht hl) hx]
      exact table_rate v R hj ht _
    · intro z u hu ht x hx
      change (R (a.source.decode ξ y (Bank.left z))).super _ _ = _
      refine (old.cover (Bank.left z) _ hu ht _ hx).trans ?_
      simp only [Pins.admits,Pins.install,pass_L]
    intro u hu ht x hx
    change (∏ k ∈ (a.pins.bits u x).map (injL _), (q k).1) * a.pins.cost x u = _
    dsimp only [q]
    rw [price_L]
    exact old.price _ hu ht _ hx

end World
end
end Erdos1183

namespace Erdos1183.Near.Schedule.Round
open scoped Classical
noncomputable section
variable {ι α τ : Type*} {κ : ℕ → ℕ → Type*} [Fintype ι] [DecidableEq ι]
    [∀ u l, Fintype (κ u l)] (r : Round α τ κ)

def sumFin (ι : Type*) [Fintype ι] : Fintype (ι ⊕ r.Label) := inferInstance
def sumDec (ι : Type*) [DecidableEq ι] : DecidableEq (ι ⊕ r.Label) := inferInstance

end
end Erdos1183.Near.Schedule.Round

namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}

def Model.sweep {η : Law (P.task J S L R).Space}
    (m : P.Model S A B D J V R μ c) (v : P.Batch J S L) (hb : B ≤ J)
    (h : (P.task J S L R).done μ η) :
    P.Model S A B D (nextEpoch J) V (P.ink J S L R) η (c + toll J) where
  ext := m.ext
  old := m.old
  addr := m.addr ⊕ (P.task J S L R).Label
  addrFin := (P.task J S L R).sumFin m.addr
  addrEq := (P.task J S L R).sumDec m.addr
  display := m.display.sweep v hb
  against := by
    have h₀ := v.jump hb h m.against
    have h₁ := (P.task J S L R).adjoin_law m.display.source
    rw [← h₁] at h₀
    exact h₀

end World
end
end Erdos1183
