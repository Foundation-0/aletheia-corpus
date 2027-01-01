import Erdos1183.CleanScheduleCost

/-!
An executable finite criterion without any hypotheses on reached
posterior laws. For each gate and key, give deterministic word
classes, seed observations and the scalar fee inequality.
-/
namespace Erdos1183.Near.Schedule.Round.Atlas
open Finset Law
open scoped Classical
noncomputable section

variable {α β τ M F γ ι Ξ Y δ B : Type*} {κ : ℕ → ℕ → Type*}
  [Fintype α] [Fintype τ] [∀ u v, Fintype (κ u v)]
  [DecidableEq M] [DecidableEq F] [DecidableEq γ]
  [Fintype ι] [DecidableEq ι] [Fintype Ξ] [Fintype Y]
  {r : Round α τ κ} {P S : List Slot} {g : Slot} {ν : Law α}
  {a : Atlas r ν M F γ} {k : κ g.1 g.2} {hf : r.fit} {hg : g ∈ r.slots}

structure Key (a : Atlas r ν M F γ) (hf : r.fit) (hg : g ∈ r.slots)
    (k : κ g.1 g.2) (β Ξ Y ι δ B : Type*) [Fintype Ξ] [Fintype Y]
    [Fintype ι] [DecidableEq ι] where
  order : ℕ
  net : ℝ
  seed : ℝ
  fees : Funding order net (seed + overhead g.1 order) (r.cost g/4) (r.fee g k)
  catalog : ∀ l : List τ, l.length < order →
    Nonempty (Catalog (a.design hf hg k) l order g.1 net δ B)
  reports : ∀ h : List τ, h.length = order →
    ∃ d : a.Report hf hg k h β Ξ Y ι, d.charge ≤ seed

def Key.check (v : a.Key hf hg k β Ξ Y ι δ B)
    (he : r.slots = P ++ g::S) (hl : r.limits) (hs : light r) (ha : r.admitted ν)
    {μ : Law r.Space} (hr : r.reached ν P μ) :
    (r.code ν).CheckKey ν P μ g k M F γ β Ξ Y ι δ B where
  design := a.design hf hg k
  order := v.order
  net := v.net
  exposure := v.seed + overhead g.1 v.order
  fees := v.fees
  catalog := v.catalog
  reports h hh := by
    obtain ⟨d,hc⟩ := v.reports h hh
    exact ⟨d.observe he hr ha (add_le_add hc (hh ▸ cost_le he hl hs h.length))⟩

theorem execute (a : Atlas r ν M F γ) (hf : r.fit) (hl : r.limits)
    (hs : light r) (ha : r.admitted ν)
    (hk : ∀ g, ∀ hg : g ∈ r.slots, ∀ k, Nonempty (a.Key hf hg k β Ξ Y ι δ B)) :
    ∃ μ, r.done ν μ := by
  apply Round.execute (M := M) (F := F) (γ := γ) (β := β) (Ξ := Ξ) (Y := Y)
    (ι := ι) (δ := δ) (B := B) hf hl ha
  intro P g S he μ hr k
  obtain ⟨v⟩ := hk g (by simp [he]) k
  exact ⟨v.check he hl hs ha hr⟩

end
end Erdos1183.Near.Schedule.Round.Atlas
