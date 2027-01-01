import Erdos1183.WorldLane

/-! Pin separations in the combined bank follow from a disjoint
sum and injectivity within each old slot. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}
variable [Fintype α] {ν : Law α} {K : P.KeysAt S g.1 g.2}
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
namespace Station
variable (v : Station P J S L R ν g K)
variable {h l₀ m₀ : List (P.Item S L)} {c : Circuit P S L J ι}
variable {w : Fin n} {hz : v.live z}

theorem pin_injective (hu : (v.plan.form z hz).listed u l) :
    Function.Injective ((v.lane c w hz).pin u l) := by
  by_cases he : (u,l) ∈ ports P J S L R
  · exact Full.one he
  intro k k' h₁
  change Full.entry _ _ _ _ (u,l) _ = Full.entry _ _ _ _ (u,l) _ at h₁
  rw [Full.outside he,Full.outside he] at h₁
  exact c.inj _ _ (v.imported hz hu he) (Sum.inl.inj h₁)

theorem separate (hu : (v.plan.form z hz).listed u l)
    (ht : (v.plan.form z hz).listed t m) (k : P.KeysAt S u l) (q : P.KeysAt S t m)
    (he : (v.lane c w hz).pin u l k = (v.lane c w hz).pin t m q) : u = t ∧ l = m := by
  change Full.entry _ _ _ _ (u,l) _ = Full.entry _ _ _ _ (t,m) _ at he
  rcases Full.origin_of_eq he with ⟨_,_,ha⟩|⟨ha,hb,hd⟩
  · exact Prod.mk.inj ha
  exact c.sep _ _ (v.imported hz hu ha) _ _ (v.imported hz ht hb) k q hd

theorem earlier (hu : (v.plan.form z hz).listed u l) (k : P.KeysAt S u l) :
    (v.lane c w hz).pin u l k ∉ (v.lane c w hz).earlier := by
  by_cases he : (u,l) ∈ ports P J S L R
  · exact Full.newer_set he _
  intro h₁
  change Full.entry _ _ _ _ (u,l) _ ∈ _ at h₁
  rw [Full.outside he] at h₁
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (Full.seed_mem.mp h₁)
  exact c.late _ z.member u l (v.imported hz hu he) hu.1 k _ (z.good.covers j) hj

theorem different (hu : (v.plan.form z hz).listed u l)
    (k : P.KeysAt S u l) (j : Fin z.val.1.n) :
    (v.lane c w hz).pin u l k ≠ (v.lane c w hz).sign j := by
  change Full.entry _ _ _ _ (u,l) _ ≠ Sum.inl _
  by_cases he : (u,l) ∈ ports P J S L R
  · exact Full.newer he _
  rw [Full.outside he]
  exact fun h => c.diff _ z.member u l (v.imported hz hu he) k _ (z.good.covers j) (Sum.inl.inj h)

theorem noPin (hu : (v.plan.form z hz).listed u l)
    (ht : P.Spans L J t) (k : P.KeysAt S u l) (q : P.KeysAt S t 0) :
    (v.lane c w hz).pin u l k ∉ (v.lane c w hz).openBits t q := by
  by_cases he : (u,l) ∈ ports P J S L R
  · exact Full.newer_set he _
  change Full.entry _ _ _ _ (u,l) _ ∉ _
  rw [Full.outside he]
  exact fun h => c.split _ _ (v.imported hz hu he) k t ht q (Full.seed_mem.mp h)

theorem pin_rate {p : Bank ι} {r : (ι → Bool) → Record} (hc : c.Realizes r p)
    (hu : (v.plan.form z hz).listed u l) (k : P.KeysAt S u l) :
    (((P.task J S L R).raw.whole p g n) ((v.lane c w hz).pin u l k)).1 =
    gate (epoch P.B u) u (budget u) l := by
  change (((P.task J S L R).raw.whole p g n) (Full.entry c.trial _ g w (u,l) k)).1 = _
  by_cases he : (u,l) ∈ ports P J S L R
  · rw [Full.rate he]
    exact v.rate hz hu he
  rw [Full.outside he]
  exact hc.rate _ _ (v.imported hz hu he) k
end Station
end World
end
end Erdos1183
