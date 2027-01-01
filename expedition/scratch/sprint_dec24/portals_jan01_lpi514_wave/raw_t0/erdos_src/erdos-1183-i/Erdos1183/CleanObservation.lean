import Erdos1183.CleanTranscript

/-!
A posterior query belongs to a fixed complete list. Each occurrence
only has to authenticate one failed gate on its own current copy.
The observed part of the seed and the list of columns can vary with
the complete list.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {ι α β τ M F γ Y Ξ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}

def Board.Accepts {s : ℕ} (a : Board s ι κ) (x : ι → Bool) :=
  ∃ (p : Epoch s κ) (z : Word s), a.Matches p z x ∧
    p.Failed a.J a.i (a.A a.i) z a.t a.h ∧
    (a.i < a.t → (p.origin a.J a.i (a.A a.i)).guarded z (group a.i+1))

namespace Machine

variable [Fintype α] [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
  [DecidableEq M] [DecidableEq F] [DecidableEq γ] [∀ u l, Fintype (κ u l)]
  {m : Machine α τ κ U} {D : Design τ κ M F γ}
  {ν : Law α} {μ : Law (Store α κ U)} {g : Slot} {k : κ g.1 g.2}
  {P : List Slot} {C : ℝ} {h : List τ}

structure Observation (m : Machine α τ κ U) (ν : Law α) (P : List Slot)
    (μ : Law (Store α κ U)) (g : Slot) (k : κ g.1 g.2) (C : ℝ)
    (D : Design τ κ M F γ) (h : List τ)
    (β Ξ Y ι : Type*) [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι] where
  source : Source α Ξ Y ι
  obs : α → β
  keys : Keys β κ
  count : Slot → ℕ
  seen : ∀ a ∈ P, ∀ x, (keys (obs x) a).card ≤ count a
  charge : ℝ
  cheap : charge + (P.map (m.payment count)).sum ≤ C
  prior : Dominates ν source.law Set.univ obs (Real.exp charge)
  register : Ξ → Register γ Y
  render : Ξ → Render D h Y (Full ι κ U g h.length)
  selected : ∀ ξ, Selected (source.old ξ) (priorScope D.sites h)
    (register ξ).fees.times (register ξ).hit (register ξ).mass
  sound : ∀ ξ, (render ξ).Sound (fun y => m.whole (source.bank ξ y) g h.length)
    (register ξ)
  literal : ∀ ξ y (x : Full ι κ U g h.length → Bool) w,
    0 < μ.mass w → project obs keys P w = project obs keys P (source.read ξ y x) →
    ∀ l j (ho : Occurs h l j),
      Full.copies x ho.place ∈ ((m.test g j w).atKey k).bad →
      ∃ hj : D.active j, ((render ξ).board y l j ho hj).Accepts x

def Observation.exposure (o : m.Observation ν P μ g k C D h β Ξ Y ι) :
    m.Exposure ν P μ g k C D.price h β γ Ξ Y ι where
  source := o.source
  obs := o.obs
  keys := o.keys
  count := o.count
  seen := o.seen
  charge := o.charge
  cheap := o.cheap
  prior := o.prior
  authenticate :=
    { sheets := fun ξ => (o.sound ξ).sheet (o.selected ξ)
      old := fun _ => rfl
      bank := fun _ _ => rfl
      cover := by
        intro ξ y x w hw he hf
        apply along_iff.mpr
        intro l j ho
        have hv : Full.copies x ho.place ∈ ((m.test g (h.get ho.place) w).atKey k).bad :=
          hf ho.place
        rw [ho.get] at hv
        obtain ⟨hj,p,z,hm,hf,hg⟩ := o.literal ξ y x w hw he l j ho hv
        change x ∈ (o.render ξ).events y l j
        rw [Render.events,dite_eq_left ⟨ho,hj⟩]
        exact hm.transfer hf hg }

end Machine
end
end Erdos1183.Near.Schedule
