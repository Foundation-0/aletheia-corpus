import Erdos1183.TerminalTariffTrip
import Erdos1183.TreeShortClaims

/-! A single quote controls all deficit thresholds for each prescribed
filter, retaining the greater rare-centre fee at full range. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Terminal Terminal.Run Terminal.Giant Incoming
open Erdos1183.Angle Terminal.Conic
open scoped Classical BigOperators
noncomputable section

variable {Ω β γ δ ι : Type*} [Fintype Ω] [DecidableEq δ] {μ : Law Ω} {E : Set Ω}
    {X : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ} {G' : ℕ → δ} {D : Neighbourhood}
    {S A Φ : Finset ℕ} {v : RunRow} {l : ℤ}
    {N M J L q F T B U d a t c h k j r C b : ℕ}

theorem accepted_min (S : Finset ℕ) (M : ℕ) (G' : ℕ → δ) (v : RunRow) (a : ℕ) :
    accepted S M G' v (min a (v.gaps+1)) = accepted S M G' v a := by
  ext j
  simp only [accepted,mem_filter,le_min_iff]
  have hh : deficit G' v j ≤ v.gaps+1 := Nat.sub_le ..
  simp only [hh,and_true]

theorem from_accepted (hf : ∀ x y : ℕ, G x = G y → G' x = G' y)
    (hj : j ∈ accepted S M G' v a) :
    v.gaps+1-a ≤ keyCount G (v.sites j) := by
  have ht := image_refined (W := fun x : ℕ => G x) hf (v.sites j)
  have hh : ((v.sites j).image G').card ≤ keyCount G (v.sites j) := by
    refine le_trans (le_of_eq (congrArg card ?_)) ht
    ext
    simp
  exact le_trans (by have := (mem_filter.mp hj).2; unfold deficit at this; omega) hh

def marks (S : Finset ℕ) (M : ℕ) (G' : ℕ → δ) (v : RunRow) (C F r b : ℕ)
    (Z Φ : Finset ℕ) (a : ℕ) :=
  let Y := Φ ∩ accepted S M G' v a
  Y.card*2^(v.gaps+1) ≤ C*b*2^a ∧
    (Z ∩ Y).card*F*2^(v.gaps+1+r) ≤ C*b*2^a

theorem marks.reduce (h : ∀ a ∈ range (v.gaps+2), marks S M G' v C F r b A Φ a) :
    ∀ a, marks S M G' v C F r b A Φ a := by
  intro a
  let a' := min a (v.gaps+1)
  have ha : a' < v.gaps+2 := Nat.lt_succ_of_le (min_le_right _ _)
  have hs := h a' (mem_range.mpr ha)
  unfold marks a' at hs
  rw [accepted_min] at hs
  have hu := Nat.mul_le_mul_left (C*b) (Nat.pow_le_pow_right
    (by decide : 0 < (2:ℕ)) (min_le_left a (v.gaps+1)))
  exact ⟨hs.1.trans hu, hs.2.trans hu⟩


theorem price_at (ha : a ≤ v.gaps+1) (hc : 16 ≤ C) (hr : 2^r ≤ F^19)
    (hm : S.card*2^(v.gaps+1-a) ≤ 16*b)
    (ht : A.card*(2^(v.gaps+1-a)*F^20) ≤ b) :
    S.card*2^(v.gaps+1) ≤ C*b*2^a ∧ A.card*F*2^(v.gaps+1+r) ≤ C*b*2^a := by
  have he : 2^(v.gaps+1) = (2:ℕ)^(v.gaps+1-a)*2^a := by
    rw [← pow_add,Nat.sub_add_cancel ha]
  constructor
  · rw [he,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hm.trans (Nat.mul_le_mul_right _ hc))
  rw [pow_add,he]
  calc
    _ ≤ A.card*F*(2^(v.gaps+1-a)*2^a*F^19) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
    _ = A.card*(2^(v.gaps+1-a)*F^20)*2^a := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (ht.trans (Nat.le_mul_of_pos_left b (by omega)))

theorem marks_price [Fintype ι]
    (h : Tariff μ E X A G W v M J L q F T B U d)
    (hf : ∀ x y : ℕ, G x = G y → G' x = G' y)
    (hc : 16 ≤ C) (hr : 2^r ≤ F^19)
    (he : Broad v.gaps N l) (frame : Erdos1183.Angle.Frame ι l W)
    (hs : 2^64 ≤ v.gaps) (hm : M < v.step)
    (ho : Bits (tripOffsets v (choices D M k t)).card U)
    (hx : Bits (choices D M k t).card T) (hd : 5*d ≤ 2*(v.gaps+1))
    (hb : B ≤ b) (hv : Φ.card ≤ 2*b) :
    Costs μ E q ((v.gaps+2)*(2*(M+2))) (fun ω =>
      ∀ a, marks (X ω) M G' v C F r b (centerStarts D (X ω) M v k t) Φ a) := by
  let Y := fun ω a => Φ ∩ accepted (X ω) M G' v a
  let Z := fun ω a => centerStarts D (X ω) M v k t ∩ Y ω a
  let P := fun a ω => marks (X ω) M G' v C F r b (centerStarts D (X ω) M v k t) Φ a
  rw [← card_range (v.gaps+2)]
  refine (Costs.all (range (v.gaps+2)) P ?_).imply fun _ _ hp => marks.reduce hp
  intro a ha
  have ha' : a ≤ v.gaps+1 := Nat.le_of_lt_succ (mem_range.mp ha)
  have hg (ω : Ω) (j : ℕ) (hj : j ∈ Y ω a) :
      v.gaps+1-a ≤ keyCount G (v.sites j) := from_accepted hf (mem_inter.mp hj).2
  have h₁ := h.ordinary (Z := fun ω => Y ω a) (Nat.sub_le _ a) hb
    (fun ω _ => hg ω)
    (fun _ _ => ⟨inter_subset_right.trans (filter_subset ..),inter_subset_left⟩) hv
  have h₂ := h.triple (Z := fun ω => Z ω a) he frame hs hm (Nat.sub_le _ a) hb ho hx hd
    (fun ω _ j hj => hg ω j (mem_inter.mp hj).2)
    (fun _ _ => ⟨inter_subset_left,inter_subset_right.trans inter_subset_left⟩) hv
  rw [two_mul]
  exact (h₁.both h₂).imply fun _ _ h' => price_at ha' hc hr h'.1 h'.2


theorem ordinary_price [Fintype ι]
    (h : Tariff μ E X A G W v M J L q F T B U d)
    (hf : ∀ x y : ℕ, G x = G y → G' x = G' y)
    (hc : 16 ≤ C) (hr : 2^r ≤ F^19)
    (he : Broad v.gaps N l) (frame : Erdos1183.Angle.Frame ι l W)
    (hs : 2^64 ≤ v.gaps) (hm : M < v.step)
    (ho : Bits (tripOffsets v (choices D M k t)).card U)
    (hx : Bits (choices D M k t).card T) (hd : 5*d ≤ 2*(v.gaps+1))
    (hb : B ≤ M+1) :
    Costs μ E q ((v.gaps+2)*(2*(M+2))) (fun ω =>
      Ordinary (X ω) M G' v C r (centerStarts D (X ω) M v k t) F) := by
  refine (marks_price (Φ := range (M+1))
    h hf hc hr he frame hs hm ho hx hd hb (by rw [card_range]; omega)).imply ?_
  intro ω _ hω
  have hh (a : ℕ) :
      range (M+1) ∩ accepted (X ω) M G' v a = accepted (X ω) M G' v a :=
    inter_eq_right.mpr ((filter_subset ..).trans (filter_subset ..))
  simp only [marks,hh] at hω
  exact ⟨fun a => (hω a).1,fun a => (hω a).2⟩

theorem prescribed_price [Fintype ι]
    (h : Tariff μ E X A G W v M J L q F T B U d)
    (hf : ∀ x y : ℕ, G x = G y → G' x = G' y)
    (hc : 16 ≤ C)
    (he : Broad v.gaps N l) (frame : Erdos1183.Angle.Frame ι l W)
    (hs : 2^64 ≤ v.gaps) (hm : M < v.step)
    (ho : Bits (tripOffsets v (choices D M k t)).card U)
    (hx : Bits (choices D M k t).card T) (hd : 5*d ≤ 2*(v.gaps+1))
    (hb : B ≤ Nat.sqrt (M+1)) (Φ : Finset ℕ) :
    Costs μ E q ((v.gaps+2)*(2*(M+2))) (fun ω =>
      Prescribed (X ω) M G' v C (centerStarts D (X ω) M v k t) F Φ) := by
  have hr : 2^0 ≤ F^19 := by
    have := h.fund
    exact Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hb' : B ≤ Incoming.allowance Φ (M+1) := by unfold Incoming.allowance; omega
  refine (marks_price (Φ := Φ) h hf hc hr he frame hs hm ho hx hd hb'
    (by unfold Incoming.allowance; omega)).imply ?_
  intro ω _ hω
  exact ⟨fun a => (hω a).1,fun a => (hω a).2⟩

end
end Erdos1183.Tree.Remote
