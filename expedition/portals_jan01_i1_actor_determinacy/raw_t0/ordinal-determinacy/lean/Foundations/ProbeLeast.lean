import Foundations.ProbeRank

/-! Least functions of their rank at a fixed bound. -/
namespace UniversalDet.Foundations.GHCode
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Successor
variable {M B Y R : Z} {δ α : Ord} {f g : Probe M Y δ} {ι : Type}

def Least (M w Y B R E p : Z) :=
  ∃ a ∈ M, Arena.Minimal M B R E E p a ∧
    ∀ q ∈ B, Arena.Minimal M B R E E q a → Cmp false M w Y p q

set_option maxHeartbeats 1000000 in
theorem min_code (b r e p a : ι) :
    Expressible (fun M v => Arena.Minimal M (v b) (v r) (v e) (v e) (v p) (v a)) := by
  unfold Arena.Minimal Arena.Mark Arena.Valid OrdinalTest Arena.Step Arena.Lower
  firstOrder

theorem least_code (w y b r e p : ι) :
    Expressible (fun M v => Least M (v w) (v y) (v b) (v r) (v e) (v p)) := by
  unfold Least
  apply Expressible.bound
  apply Expressible.conj (min_code _ _ _ _ _)
  apply Expressible.boundedAll
  apply Expressible.impl (min_code _ _ _ _ _)
  apply cmp_code

variable (b : Board M Y δ M) (hb : B ∈ M) (space : Space M omegaZ (rankIn M δ) Y B)
  (hr : R ∈ M) (edges : Edges M omegaZ Y B R)
  (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
include b hb space hr edges hd reps

theorem minimal_iff (hf : f.Visible M) (ha : α.toZFSet ∈ M) :
    Arena.Minimal M B R ∅ ∅ (label f) α.toZFSet ↔
      (∃ k, b.score f k = α) ∧ ∀ l, α ≤ b.score f l := by
  constructor
  · intro h
    have bd : ∀ l, α ≤ b.score f l := by
      intro l
      exact le_of_not_gt (fun lt => h.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
        (upper b hb space hr edges l hf (b.score_old hf l) le_rfl))
    obtain ⟨k,le⟩ := lower b hb space edges hd reps hf ha h.1
    exact ⟨⟨k,le.antisymm (bd k)⟩,bd⟩
  rintro ⟨⟨k,h⟩,l⟩
  refine ⟨upper b hb space hr edges k hf ha h.le,?_⟩
  intro t ht v
  have tm := b.ground.trans _ ha ht
  have eq := ((isOrdinal_toZFSet _).mem ht).toZFSet_rank_eq
  rw [← eq] at ht tm v
  obtain ⟨j,u⟩ := lower b hb space edges hd reps hf tm v
  exact (not_lt_of_ge ((l j).trans u)) (Ordinal.toZFSet_mem_toZFSet_iff.mp ht)

theorem least_iff (hf : f.Visible M) :
    Least M omegaZ Y B R ∅ (label f) ↔ b.Constant f := by
  have eq := fun {g : Probe M Y δ} {α : Ord} (hg : g.Visible M) (ha : α.toZFSet ∈ M) =>
    minimal_iff b hb space hr edges hd reps hg ha
  obtain ⟨i⟩ := b.some_index
  constructor
  · rintro ⟨a,ha,v,w⟩
    have oa := v.1.ordinal (visible b.ground hb space hf) ha
    rw [← oa.toZFSet_rank_eq] at ha v w
    obtain ⟨_,l⟩ := (eq hf ha).mp v
    have bound : ∀ k, a.rank.toZFSet ∈ (b.tower.images k).map Y := by
      intro k
      rcases (l k).eq_or_lt with e|lt
      · rw [e]; exact b.score_lt hf k
      let j := b.tower.images k
      have o := Iteration.maps_ordinal j.elem b.ground.trans j.trans b.bound b.ordinal
      exact o.isTransitive _ (b.score_lt hf k) (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
    obtain ⟨g,hg,c⟩ := represent b hd reps ha bound
    have gm := (eq hg ha).mpr ⟨⟨i,c i⟩,fun k => (c k).ge⟩
    have gh := (cmp_iff false b.ground hf hg).mp (w _ (visible b.ground hb space hg) gm)
    have le : ∀ k, b.score f k ≤ b.score g k := (b.gh_iff false hf hg).mp gh
    exact ⟨_,fun k => ((le k).trans (c k).le).antisymm (l k)⟩
  rintro ⟨α,c⟩
  have ha : α.toZFSet ∈ M := (c i) ▸ b.score_old hf i
  refine ⟨_,ha,(eq hf ha).mpr ⟨⟨i,c i⟩,fun k => (c k).ge⟩,?_⟩
  intro p hp t
  obtain ⟨g,hg,rfl⟩ := (space.mem b.ground hb).mp hp
  exact (cmp_iff false b.ground hf hg).mpr ((b.gh_iff false hf hg).mpr
    (fun k => (c k).le.trans (((eq hg ha).mp t).2 k)))

end
end UniversalDet.Foundations.GHCode
