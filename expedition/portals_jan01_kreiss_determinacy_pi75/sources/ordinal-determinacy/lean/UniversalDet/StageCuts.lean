import UniversalDet.StageData

/-! Support is bounded only at direct cuts passing both strict
bounds in the iteration recipe. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing
variable {M H I p j J : Z} {S : Series} {i b h : Ord} {α : Type}

def Cut (M : Z) (S : Series) (h : Ord) :=
  Direct M h ∧ ∀ b < h, (S b).P.rank < h ∧ (S b).γ < h

def Fits (M : Z) (S : Series) (i : Ord) (p : Z) :=
  ∀ h ≤ i, Cut M S h → Supported h p

def Mark (M H J : Z) :=
  DirectTest M J ∧ ∀ b ∈ J, Over M H b fun P _ K _ _ => K ∈ J ∧ ∃ a ∈ J, RankIs M P a

def Bounded (M J p : Z) :=
  ∃ a ∈ J, ∀ b ∈ J, (∃ w ∈ M, pair b w ∈ p) → b ∈ a

def Limits (M H I p : Z) :=
  (Mark M H I → Bounded M I p) ∧ ∀ j ∈ I, Mark M H j → Bounded M j p

macro "openStage" : tactic =>
  `(tactic| (unfold Over
             apply Expressible.bound
             apply Expressible.bound
             apply Expressible.bound
             apply Expressible.bound
             apply Expressible.bound
             apply Expressible.conj
             · apply at_code))

theorem mark_code (h j : α) :
    Expressible (fun W v => Mark W (v h) (v j)) := by
  unfold Mark
  apply Expressible.conj
  · apply direct_code
  apply Expressible.boundedAll
  openStage
  apply Expressible.conj
  · apply Expressible.member
  apply Expressible.bounded
  apply rank_is

theorem bounded_code (j p : α) :
    Expressible (fun W v => Bounded W (v j) (v p)) := by
  unfold Bounded; firstOrder

theorem limits_code (h i p : α) :
    Expressible (fun W v => Limits W (v h) (v i) (v p)) := by
  unfold Limits
  repeat' first
    | apply mark_code
    | apply bounded_code
    | apply Expressible.conj
    | apply Expressible.impl
    | apply Expressible.boundedAll

theorem mark_iff (c : Background M S i) (t : Table M S i H) (le : h ≤ i) :
    Mark M H h.toZFSet ↔ Cut M S h := by
  rw [Mark,Cut,direct_iff c.model (c.ordinal le)]
  apply and_congr_right
  intro _
  constructor
  · intro k b hb
    have lt := hb.trans_le le
    obtain ⟨d,a,ha,r⟩ := (over_iff c t lt _).mp (k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb))
    have l := c.model.trans _ (c.ordinal le) ha
    obtain rfl := (rankIs_iff c.model (c.ctx b lt).base.order.conditions l).mp r
    exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp ha,Ordinal.toZFSet_mem_toZFSet_iff.mp d⟩
  · intro k x hx
    obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    have lt := hb.trans_le le
    have hp := (c.ctx _ lt).base.order.conditions
    obtain ⟨u,v⟩ := k b hb
    exact (over_iff c t lt _).mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr v,_,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr u,(rankIs_iff c.model hp (c.model.rankOrdinal hp)).mpr rfl⟩

theorem bounded_iff (m : ModelsZF M) (hp : p ∈ M) :
    Bounded M h.toZFSet p ↔ Supported h p := by
  constructor
  · rintro ⟨a,ha,k⟩
    obtain ⟨a,la,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    refine ⟨a,la,?_⟩
    rintro b hb ⟨w,e⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp (k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
      ⟨w,snd_in m.trans (m.trans _ hp e),e⟩)
  · rintro ⟨a,ha,k⟩
    refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,?_⟩
    rintro b hb ⟨w,_,e⟩
    obtain ⟨b,lb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (k _ lb ⟨w,e⟩)

theorem limits_iff (c : Background M S i) (t : Table M S i H) (hp : p ∈ M) :
    Limits M H i.toZFSet p ↔ Fits M S i p := by
  constructor
  · intro k h le d
    apply (bounded_iff c.model hp).mp
    have h' := (mark_iff c t le).mpr d
    rcases le.eq_or_lt with rfl|lt
    · exact k.1 h'
    · exact k.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) h'
  · intro k
    refine ⟨fun e => (bounded_iff c.model hp).mpr (k _ le_rfl ((mark_iff c t le_rfl).mp e)),?_⟩
    intro a ha e
    obtain ⟨h,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    exact (bounded_iff c.model hp).mpr (k _ l.le ((mark_iff c t l.le).mp e))

end
end UniversalDet.Stages
