import Erdos1183.CleanLidContinue

/-!
Ordinary bands remain present up to and including the last
pre-remote epoch. Earlier bands of a later batch were present
in the preceding one, and every newly filed band is present now.
-/
namespace Erdos1183.World.Lid
open Finset Filter Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n C A i : ℕ}

def bands (P : World) (J : ℕ) :=
  (range (nextEpoch J)).filter fun i =>
    P.B < i ∧ nextEpoch J ≤ begins P.B (root i)

theorem mem_bands : i ∈ bands P J ↔
    i < nextEpoch J ∧ P.B < i ∧ nextEpoch J ≤ begins P.B (root i) := by
  rw [bands,mem_filter,mem_range]

theorem root_band (ha : root A = A) (hl : A ≤ i) (hu : i < 2*A) : root i = A := by
  have hh : i < 2^(lg A+1) := by
    rw [pow_succ']
    exact hu.trans_eq (congrArg (2*·) ha.symm)
  exact (congrArg (fun n => (2:ℕ)^n) (le_antisymm (lg_le hh) (lg_mono hl))).trans ha

theorem Newly.member (h : Newly P C J A) (hi : P.B < i) (hl : A ≤ i) (hu : i < 2*A) :
    i ∈ bands P J := by
  refine mem_bands.mpr ⟨(h.early hu).trans_le (Nat.le_add_right J _),hi,?_⟩
  rw [root_band h.1.dyadic hl hu,begins,h.2]

theorem previous_band (h : i ∈ bands P (nextEpoch J)) (hi : i < nextEpoch J) :
    i ∈ bands P J :=
  mem_bands.mpr ⟨hi,(mem_bands.mp h).2.1,
    (Nat.le_add_right _ _).trans (mem_bands.mp h).2.2⟩

theorem enter_band (hi : P.B < i) (hl : J ≤ i) (hu : i < nextEpoch J) :
    i ∈ bands P J := by
  have hh := wide P (root i)
  have hg := root_high i
  exact mem_bands.mpr ⟨hu,hi,by unfold begins nextEpoch; omega⟩

structure Available (B C : ℕ) : Prop where
  calendar : Calendar B C
  late : Late B
  ready : ∀ J > B, Near.Opening.Ready J
  near : ∀ i > B, horizon i ≤ i^2

theorem available (C : ℕ) : ∀ᶠ B in atTop, Available B C := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (Near.Opening.ready.and (rank_tiny 1 30 1 (by decide)))
  filter_upwards [calendar C,late_all,eventually_ge_atTop k] with B hc hl hb
  refine ⟨hc,hl,fun J hj => (hk J (hb.trans hj.le)).1,?_⟩
  intro i hi
  have hh := (hk i (hb.trans hi.le)).2
  rw [one_mul,Nat.div_one] at hh
  rw [horizon,sq]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : rank i+1 ≤ rank i+3) 30).trans
    (hh.trans (lg_lo (Nat.zero_lt_of_lt hi))))

theorem batch (h : Available P.B C) (hj : epoch P.B J = J)
    (hr : P.phase.Region S (slab J)) :
    P.Batch J S (bands P J) := by
  have hp : P.B < J := hj ▸ epoch_gt P.B J
  have hh (i) (hi : i ∈ bands P J) : nextEpoch J ≤ horizon i :=
    (mem_bands.mp hi).2.2.trans (h.calendar.begins_safe (mem_bands.mp hi).2.1)
  exact ⟨h.late,room P hp,hp,hj,hr,fun _ hi => (mem_bands.mp hi).1,
    fun i hi => ((hh i hi).trans (h.near _ (mem_bands.mp hi).2.1)).trans (Nat.le_succ _),
    fun i hi => (hh i hi).trans (Nat.le_succ _)⟩

theorem Ongoing.finish_bands {Q : Record} (h : Ongoing P S C J Q)
    (hj : epoch P.B J = J)
    (ho : ∀ z : P.Item S (bands P J), Q.Holds P z.val (nextEpoch J))
    (hc : ∀ A, Newly P C J A → Counted P S A J Q) :
    Patrol P S C (nextEpoch J) Q := by
  refine h.close hj (fun A ha => file (hc A ha) ?_)
  intro r hr hi hu c hh
  exact ho ⟨(r,c),mem_closed.mpr ⟨ha.member hr.active hi hu,hr,hh⟩⟩

end
end Erdos1183.World.Lid
