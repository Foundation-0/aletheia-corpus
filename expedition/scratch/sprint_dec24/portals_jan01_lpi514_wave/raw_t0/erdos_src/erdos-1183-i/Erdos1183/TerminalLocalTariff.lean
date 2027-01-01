import Erdos1183.TerminalTariffTrip
import Erdos1183.TerminalAnchorDefect

/-! Split the active starts according to whether their primary fair
row has any repetition. Charge all repeated starts together. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Growth Word Angle Conic
open scoped Classical
noncomputable section

variable {Ω β γ ι : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
variable {X Z : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ}
variable {v p u : RunRow} {A V : Finset ℕ} {D : Neighbourhood}
variable {M q g w s r b a t c h k J L F T B U d N : ℕ} {l : ℤ}

def strong (G : ℤ → β) (v : RunRow) (Z : Finset ℕ) :=
  Z.filter fun j => v.gaps+1 ≤ keyCount G (v.sites j)

def echoes (G : ℤ → β) (v : RunRow) (M : ℕ) (S : Finset ℕ) :=
  success S M [v] ∩ Anchor.repeated G v M

def strongCost (v : RunRow) (F : ℕ) := 2^(v.gaps+1)*F^20

theorem card_charge {Y Z V : Finset ℕ} (hs : Y ⊆ Z ∪ V) (p : ℕ) :
    Y.card*p ≤ Z.card*p + V.card*p := by
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le _ _))

structure LocalTariff (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (A : Finset ℕ)
    (G : ℤ → β) (W : ℤ → γ) (v : RunRow) (M J L q F T B U d : ℕ) : Prop
    extends Tariff μ E X A G W v M J L q F T B U d where
  wide : M+1 ≤ 2*B
  excluded : Costs μ E q (M+2) (fun ω => (echoes G v M (X ω)).card*strongCost v F ≤ B)

namespace LocalTariff
variable (H : LocalTariff μ E X A G W v M J L q F T B U d)
include H

theorem split (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v]) (ha : a ≤ strongCost v F)
    (hc : Costs μ E q (M+2) (fun ω => (strong G v (Z ω)).card*a ≤ b)) :
    Costs μ E q (2*(M+2)) (fun ω => (Z ω).card*a ≤ b+B) := by
  rw [two_mul]
  apply (hc.both H.excluded).imply
  intro ω hω he
  refine (card_charge ?_ a).trans (Nat.add_le_add he.1 ((Nat.mul_le_mul_left _ ha).trans he.2))
  intro j hj
  by_cases h : v.gaps+1 ≤ keyCount G (v.sites j)
  · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
  have hs := hz _ hω hj
  exact mem_union_right _ (mem_inter.mpr ⟨hs,mem_filter.mpr ⟨(mem_filter.mp hs).1,lt_of_not_ge h⟩⟩)

theorem primary :
    Costs μ E q (2*(M+2)) (fun ω => (success (X ω) M [v]).card*2^(v.gaps+1) ≤ 16*B+B) := by
  have hf : 0 < F := lt_of_lt_of_le (by decide) H.fund
  refine H.split (fun _ _ => Subset.refl _) (Nat.le_mul_of_pos_right _ (pow_pos hf _)) ?_
  refine H.toTariff.ordinary (V := range (M+1)) le_rfl le_rfl
    (fun _ _ _ hj => (mem_filter.mp hj).2) ?_ (by simpa using H.wide)
  exact fun _ _ => ⟨filter_subset ..,(filter_subset ..).trans (filter_subset ..)⟩

theorem sparse (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hv : F^24*V.card ≤ 2*B) :
    Costs μ E q (2*(M+2)) (fun ω => (Z ω).card*strongCost v F ≤ B+B) := by
  refine H.split (fun _ h => (hz _ h).1) le_rfl ?_
  exact H.toTariff.small le_rfl le_rfl (fun _ _ _ hj => (mem_filter.mp hj).2)
    (fun ω h => ⟨(filter_subset ..).trans (hz ω h).1,(filter_subset ..).trans (hz ω h).2⟩) hv

theorem joint (hd : Bits (jointOffsets v p u).card U) (hw : v.gaps+1+d ≤ w)
    (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v])
    (hm : ∀ ω ∈ E, ∀ j ∈ Z ω, p.sites j ⊆ X ω ∧ u.sites j ⊆ X ω ∧ Many W p u w j) :
    Costs μ E q (2*(M+2)) (fun ω => (Z ω).card*strongCost v F ≤ B+B) := by
  refine H.split hz le_rfl ?_
  refine H.toTariff.many (V := range (M+1)) le_rfl le_rfl hd hw
    (fun _ _ _ hj => (mem_filter.mp hj).2)
    (fun ω h j hj => hm ω h j (mem_filter.mp hj).1) ?_ (by simpa using H.wide)
  exact fun ω h => ⟨(filter_subset ..).trans (hz ω h),
    (filter_subset ..).trans ((hz ω h).trans (filter_subset ..))⟩

theorem rare [Fintype ι] (hc : Broad v.gaps N l) (frame : Frame ι l W)
    (hs : 2^64 ≤ v.gaps) (hm : M < v.step)
    (ho : Bits (tripOffsets v (choices D M a t)).card U) (hr : Bits (choices D M a t).card T)
    (hd : 5*d ≤ 2*(v.gaps+1)) :
    Costs μ E q (2*(M+2))
      (fun ω => (centerStarts D (X ω) M v a t).card*strongCost v F ≤ B+B) := by
  refine H.split (fun _ _ => filter_subset ..) le_rfl ?_
  refine H.toTariff.triple (V := range (M+1)) hc frame hs hm le_rfl le_rfl ho hr hd
    (fun _ _ _ hj => (mem_filter.mp hj).2) ?_ (by simpa using H.wide)
  exact fun _ _ => ⟨filter_subset ..,(filter_subset ..).trans
    ((filter_subset ..).trans (filter_subset ..))⟩

end LocalTariff
end
end Erdos1183.Terminal.Run
