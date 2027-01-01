import Erdos1183.CleanLidSave

/-!
An archived group consists of its count bound and the floor on
each literal discrepancy. Both persist under later assignments.
A single old W anchor forces an entire counted row into one old
assignment region, so combining regions costs no factor.
-/
namespace Erdos1183.World.Lid
open Finset Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S T : Finset ℕ} {R Q : Record} {r : Ray} {c : Cut}
    {A U D B x : ℕ}

structure Filed (P : World) (S : Finset ℕ) (A U : ℕ) (R : Record) : Prop where
  count : Counted P S A U R
  quoted : ∀ r : Ray, r.Full P S → A ≤ r.i → r.i < 2*A → ∀ c ∈ cuts r.n,
    0 < R.amount P r c (nextEpoch U) ∧
      budget r.i ≤ 1048576*r.i*R.amount P r c (nextEpoch U)

theorem file (h : Counted P S A U R)
    (ho : ∀ r : Ray, r.Full P S → A ≤ r.i → r.i < 2*A → ∀ c ∈ cuts r.n,
      R.Holds P (r,c) (nextEpoch U)) :
    Filed P S A U R :=
  ⟨h,fun r hr hl hu c hc => (ho r hr hl hu c hc).quoted hr⟩

theorem Filed.start (h : Filed P S A U R) (hr : r.Full P S)
    (hl : A ≤ r.i) (hu : r.i < 2*A) :
    R.Secured P r (nextEpoch U) (nextEpoch U) :=
  fun c hc => ⟨(h.quoted _ hr hl hu c hc).1,Erosion.empty le_rfl⟩

theorem Filed.subset (h : Filed P S A U R) (ht : T ⊆ S) : Filed P T A U R :=
  ⟨h.count.subset ht,fun r hr => h.quoted r ⟨hr.toFits.expand ht,hr.exactLen⟩⟩

theorem Filed.transfer (h : Filed P S A U R)
    (hu : 2*A ≤ U) (hd : assign U ≤ D) (hb : nextEpoch U ≤ B)
    (he : Record.view S (R.before D B) = Record.view S (Q.before D B)) :
    Filed P S A U Q := by
  refine ⟨h.count.transfer hu hd hb he,?_⟩
  intro r hr hl hi c hc
  have hv := (assign_mono ((epoch_le hr.active).trans (hi.le.trans hu))).trans hd
  rw [Record.earlier_amount (fun j => Record.view_iff.mp he.symm _ (hr.toFits.covers j)) hv hb]
  exact h.quoted r hr hl hi c hc

theorem Filed.same (h : Filed P S A U R) (hu : 2*A ≤ U)
    (he : ∀ x ∈ S, R.site x = Q.site x) : Filed P S A U Q :=
  h.transfer hu le_rfl le_rfl (Record.view_iff.mpr fun _ hx =>
    Record.Same.restrict_before (he _ hx) _ _)

theorem local_row (hr : r.Full P S) (hi : r.i ≤ U) {j : ℕ} (hj : j ≤ pad r.i)
    (he : P.zone (slab U) (r.point j) = P.zone (slab U) x)
    (_hx : x ∈ S) (ht : P.around S (slab U) {x} ⊆ T) : r.Full P T := by
  refine ⟨{hr.toFits with legal := ?_},hr.exactLen⟩
  exact fun k hk => ht (mem_filter.mpr ⟨hr.legal _ hk,x,mem_singleton_self x,
    (sites hr.toFits hi hk hj).trans he⟩)

theorem filed_merge (hu : 2*A ≤ U)
    (hh : ∀ x ∈ S, ∃ T, P.around S (slab U) {x} ⊆ T ∧ Filed P T A U R) :
    Filed P S A U R := by
  constructor
  · refine counted_local ?_
    intro i m h x hx
    obtain ⟨T,ht,ha⟩ := hh x hx
    refine (ha.count i m h x).restrict ?_
    intro r hr
    obtain ⟨hr,hq⟩ := mem_filter.mp hr
    obtain ⟨hi,hm,hf,hl,hb,hc⟩ := mem_stock.mp hr
    refine mem_filter.mpr ⟨mem_stock.mpr ⟨hi,hm,?_,hl,hb,hc⟩,hq⟩
    obtain ⟨j,hj,he⟩ := hq
    exact local_row hf (hi.le.trans (hb.le.trans hu)) ((hj.trans_eq hm.symm).le.trans hf.bound)
      (Layout.key_eq.mpr ((Layout.w_eq.mp he).mono (Nat.zero_le _) le_rfl (Nat.zero_le _))) hx ht
  intro r hr hl hi c hc
  have hx := hr.legal 0 (Nat.zero_le _)
  obtain ⟨T,ht,ha⟩ := hh _ hx
  exact ha.quoted _ (local_row hr (hi.le.trans hu) (Nat.zero_le _) rfl hx ht) hl hi c hc

end
end Erdos1183.World.Lid
