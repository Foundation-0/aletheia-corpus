import Cutoffs.Range

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

theorem range_code (m : ModelsZF D) (hb : B ∈ D) (o : B.IsOrdinal)
    (c : UncountableCofinality D B) (h : NoSmallWords D B)
    (hl : L ∈ D) (ol : L.IsOrdinal) (hf : F ∈ D) (f : IsFunc (sequences D B) L F) :
    Emb D (values D F B) (prod B B) := by
  have w := m.omega_mem
  have hg : pickGraph D L ∈ D := (pick m hl ol (A := L) (fun _ b => b)).member
  let a := firstAlphabet D B F
  have ha : Fn D a := by
    unfold a firstAlphabet firstIn values sequences
    uniform
  let r (y : Z) := values D F (a y)
  have hr : Fn D r := by
    unfold r values sequences
    uniform
  let t (y : Z) := position D B (pickGraph D L) (r y) y
  have code : Fn D (fun y => pair (a y) (t y)) := by
    unfold t position Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  have va (y : Z) (b : y ∈ values D F B) : a y ∈ B ∧ y ∈ r y :=
    ⟨(first_alphabet o c b).1,(first_alphabet o c b).2.1⟩
  have sh (y : Z) (b : y ∈ values D F B) : t y ∈ B ∧ At D L (r y) (t y) y := by
    have z := va _ b
    exact short_fiber m (values_mem m hf (m.trans _ hb z.1)) (pick m hl ol (values_sub o f z.1))
      o (no_large_range m hb ⟨_,z.1⟩ h hf z.1) z.2
  apply emb_of_fn m (values_mem m hf hb) code
    (fun _ b => pair_mem_prod.mpr ⟨(va _ b).1,(sh _ b).1⟩)
  intro x b y d eq
  obtain ⟨e,k⟩ := pair_inj.mp eq
  have v : r x = r y := by unfold r; rw [e]
  have z := (sh _ b).2
  rw [v,k] at z
  exact Listing.value_unique (pick m hl ol (values_sub o f (va _ d).1)) z (sh _ d).2

theorem range_injection (m : ModelsZF D) (hb : β.toZFSet ∈ D) (big : Ordinal.omega0 ≤ β)
    (c : UncountableCofinality D β.toZFSet) (h : NoSmallWords D β.toZFSet)
    (hl : L ∈ D) (ol : L.IsOrdinal) (hf : F ∈ D) (f : IsFunc (sequences D β.toZFSet) L F) :
    Emb D (values D F β.toZFSet) β.toZFSet := by
  have r := range_code m hb (isOrdinal_toZFSet _) c h hl ol hf f
  have v := values_mem m hf hb
  have t := m.product hb hb
  exact invert m hb (isOrdinal_toZFSet _) v
    ((Limit.Packing.square m hb big).chain (r.lists m v t) m hb t v)

theorem no_next_image (m : ModelsZF D) (hb : β.toZFSet ∈ D) (big : Ordinal.omega0 ≤ β)
    (c : UncountableCofinality D β.toZFSet) (h : NoSmallWords D β.toZFSet)
    (n : Next D β ν) : ¬ ImageOf D (sequences D β.toZFSet) ν.toZFSet := by
  rintro ⟨F,hf,f,t⟩
  have r := range_injection m hb big c h n.mem (isOrdinal_toZFSet _) hf f
  exact n.large ((r.down (fun y a => im_iff.mpr (t y a))).lists m n.mem hb)

end
end UniversalDet.Cutoffs
