import Erdos1183.CleanTraceDraws
import Erdos1183.CleanZeroMatch

/-!
A report records only prior information. Its ordinary observations,
activated failures, prefix guards and list charge are determined by
the actual round. One report is reused at every reached law.
-/
namespace Erdos1183.Near.Schedule.Round.Atlas
open Finset Law
open scoped Classical
noncomputable section

variable {α β τ M F γ ι Ξ Y : Type*} {κ : ℕ → ℕ → Type*}
  [Fintype α] [Fintype τ] [∀ u v, Fintype (κ u v)]
  [DecidableEq M] [DecidableEq F] [DecidableEq γ]
  [Fintype ι] [DecidableEq ι] [Fintype Ξ] [Fintype Y]
  {r : Round α τ κ} {P S : List Slot} {g : Slot} {ν : Law α}
  {a : Atlas r ν M F γ} {h : List τ} {k : κ g.1 g.2} {C : ℝ}
  {hf : r.fit} {hg : g ∈ r.slots} {μ : Law r.Space}

structure Report (a : Atlas r ν M F γ) (hf : r.fit) (hg : g ∈ r.slots)
    (k : κ g.1 g.2) (h : List τ) (β Ξ Y ι : Type*) [Fintype Ξ] [Fintype Y]
    [Fintype ι] [DecidableEq ι] where
  source : Source α Ξ Y ι
  obs : α → β
  charge : ℝ
  prior : Dominates ν source.law Set.univ obs (Real.exp charge)
  register : Ξ → Register γ Y
  render : Ξ → Render (a.design hf hg k) h Y (Full ι κ r.table g h.length)
  selected : ∀ ξ, Selected (source.old ξ) (priorScope (a.design hf hg k).sites h)
    (register ξ).fees.times (register ξ).hit (register ξ).mass
  sound : ∀ ξ, (render ξ).Sound (fun y => r.raw.whole (source.bank ξ y) g h.length)
    (register ξ)
  addresses : ∀ ξ y l j ho hj, ∃ f : ∀ u d, κ u d → ι, ∀ u d,
    ((render ξ).board y l j ho hj).pin u d = Full.entry f r.table g ho.place (u,d)
  displays : ∀ ξ y x z, 0 < ν.mass z → obs z = obs (source.decode ξ y (Full.seed x)) →
    ∀ l j ho hj, (r.row j).Displays r.start z ((render ξ).board y l j ho hj) x

def reads (t n : ℕ) : Slot → ℕ := fun _ => n*(4*2^t)

def cost (r : Round α τ κ) (P : List Slot) (t n : ℕ) :=
  (P.map (r.raw.payment (reads t n))).sum

def Report.observe (d : a.Report hf hg k h β Ξ Y ι)
    (he : r.slots = P ++ g::S) (hr : r.reached ν P μ)
    (ha : r.admitted ν) (hc : d.charge + cost r P g.1 h.length ≤ C) :
    (r.code ν).Observation ν P μ g k C (a.design hf hg k) h β Ξ Y ι where
  source := d.source
  obs := d.obs
  keys := (a.design hf hg k).queries h
  count := reads g.1 h.length
  seen _ _ _ := (a.design hf hg k).count (t := g.1) (fun _ _ => rfl) _ _ _
  charge := d.charge
  cheap := hc
  prior := d.prior
  register := d.register
  render := d.render
  selected := d.selected
  sound := d.sound
  literal := by
    intro ξ y x w hw hp l j ho hv
    have hj := a.eligible_of_failure hr he hw hf ha hv
    refine ⟨hj,?_⟩
    have hs := (d.render ξ).shape y l j ho hj
    have hm := (hr.tests (prefix_order he) hw).1
    obtain ⟨f,hf'⟩ := d.addresses ξ y l j ho hj
    have hd := draws ho hj he hm hp hs hf'
    have hq := d.displays ξ y x w.1 hm (congrArg Prod.fst hp) l j ho hj
    exact accepts hr he hw ha hv hs (Track.Displays.matches hq hd)

end
end Erdos1183.Near.Schedule.Round.Atlas
