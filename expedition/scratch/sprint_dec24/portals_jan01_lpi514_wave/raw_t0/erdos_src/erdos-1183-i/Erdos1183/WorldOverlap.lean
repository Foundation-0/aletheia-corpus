import Erdos1183.WorldScope
import Erdos1183.WorldWired

/-! A masked trial present in an earlier occurrence always has a
site on the earlier physical row with exactly that name. -/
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
variable {hq : v.live q} {w' : Fin n}

theorem trial_used (hu : (v.plan.form z hz).listed u l)
    {k : P.KeysAt S u l} (he : (v.lane c w hz).pin u l k ∈ (v.lane c w' hq).scope) :
    ∃ j : Fin q.val.1.n, k.val = P.phase.name u l (q.val.1.point j) := by
  by_cases hm : (u,l) ∈ ports P J S L R
  · exact v.port_used hm he
  change Full.entry _ _ _ _ (u,l) _ ∈ _ at he
  rw [Full.outside hm] at he
  obtain ⟨j,hj⟩ := v.seed_used he
  exact ⟨j,c.trackTrial _ _ (v.imported hz hu hm) k _ (q.good.covers j) hj⟩

theorem reflects (hw : w ≠ w') :
    Reflects (v.lane c w hz) (v.plan.letters z) v.plan.palette q (v.lane c w' hq).scope := by
  let A := P.plot J S L R ν
  refine ⟨fun k => v.unique_copy hw k,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨d,hd⟩ := v.seed_used hj
    exact A.member_main (A.contains q d)
      (c.main _ z.member _ (z.good.covers j) _ (q.good.covers d) hd)
  · intro u l _ hu j hj
    obtain ⟨d,hd⟩ := v.trial_used hu hj
    exact A.member_main (A.contains q d)
      (P.phase.to_main z.val.1.i (x := z.val.1.point j) (u := u) (l := l) hd)
  · intro u hu ht j m hm h
    obtain ⟨a,ha,rfl⟩ := Full.seed_extract hm
    obtain ⟨d,hd⟩ := v.seed_used h
    have he := c.trackMask _ (v.reach hz (z.scale.epoch.trans hu) ht)
      (z.good.path.site j) _ (q.good.covers d) a ha hd
    exact A.member_main (A.contains q d) (slow_main he z.val.1.i)
  intro u l _ hu hl _ j hj
  obtain ⟨d,hd⟩ := v.trial_used hu hj
  exact A.member_label (A.contains q d) (P.phase.to_fast (u := u)
    (x := z.val.1.point j) ((group_pos z.val.1.i).trans_le hl) hd)

theorem pair (C : Y → Circuit P S L J ι) (y : Y)
    (ho : Occurs h l₀ z) (hk : Occurs l₀ m₀ q) :
    Reflects (v.lane (C y) ho.place hz) (v.plan.letters z) v.plan.palette q
      ((v.run C h).scope y m₀ q) := by
  rw [Render.scope]
  split
  · next hq' => exact v.reflects (hq := hq'.2) (ho.different hk)
  exact ⟨fun _ => notMem_empty _,fun _ h => False.elim (notMem_empty _ h),
    fun _ _ _ _ _ h => False.elim (notMem_empty _ h),
    fun _ _ _ _ _ _ h => False.elim (notMem_empty _ h),
    fun _ _ _ _ _ _ _ h => False.elim (notMem_empty _ h)⟩

end Station
end World
end
end Erdos1183
