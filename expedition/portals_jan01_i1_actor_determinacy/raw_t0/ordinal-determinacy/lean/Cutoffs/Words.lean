import Cutoffs.WordCount
import Cutoffs.Measurable

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

theorem both_images (m : ModelsZF D) (dc : DC D)
    (hl : ν.toZFSet ∈ D) (lo : 2 ≤ γ) (le : γ ≤ ν)
    (h : ImageOf D (sequences D γ.toZFSet) ν.toZFSet) :
    ImageOf D (sequences D γ.toZFSet) (sequences D ν.toZFSet) ∧
    ImageOf D (sequences D ν.toZFSet) (sequences D γ.toZFSet) := by
  have hg : γ.toZFSet ∈ D := le.eq_or_lt.elim (fun e => e.symm ▸ hl) (low m hl)
  have hx := sequences_in m hg
  exact ⟨ImageOf.comp m hx (arrays m hg) (lift_words m dc hx h),
    lift_words m dc hl (lower m hl hg (ordinal_two lo).ne (sub le))⟩

theorem words (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hl : ν.toZFSet ∈ D) (lo : 2 ≤ γ) (le : γ ≤ ν) :
    Compares D (sequences D γ.toZFSet) (sequences D ν.toZFSet) ↔
      ImageOf D (sequences D γ.toZFSet) ν.toZFSet := by
  have hg : γ.toZFSet ∈ D := le.eq_or_lt.elim (fun e => e.symm ▸ hl) (low m hl)
  have hx := sequences_in m hg
  have hy := sequences_in m hl
  have u := quasi_ultra m dc ta hx
  have v := quasi_ultra m dc ta hy
  rw [Compares,Intrinsic.twohit m dc ta hx hy]
  constructor
  · rintro ⟨r,_⟩
    obtain ⟨K,k,_⟩ := cutoff_exists m hx
    obtain ⟨F,hf,f⟩ := image_onto.mp (letters m hl)
    have s := r.image m u.measure hy hl hf f
    have o := isOrdinal_toZFSet ν
    have ne := (ordinal_two (lo.trans le)).ne
    exact (k.image m hx o ne).mpr ((wordcount m hx u (two_words m hg (ordinal_two lo))
      (arrays m hg) k hl o ne).mp s)
  intro a
  obtain ⟨l,r⟩ := both_images m dc hl lo le a
  exact ⟨hit_image m hx u hy l,hit_image m hy v hx r⟩

theorem real_words (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hl : ν.toZFSet ∈ D) (lo : 2 ≤ ν) (h : Theta D K) :
    Compares D (sequences D (2 : Ord).toZFSet) (sequences D ν.toZFSet) ↔ ν.toZFSet ∈ K :=
  (words m dc ta hl le_rfl lo).trans
    ((binary_cutoff m h).image m (sequences_in m (two_mem m))
      (isOrdinal_toZFSet _) (ordinal_two lo).ne)

end
end UniversalDet.Cutoffs
