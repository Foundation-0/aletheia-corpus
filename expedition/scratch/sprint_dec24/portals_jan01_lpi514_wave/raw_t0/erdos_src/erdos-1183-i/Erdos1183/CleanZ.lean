import Erdos1183.CleanSparse
import Erdos1183.CleanFreshCharge

/-!
Uniform replacement of a current Z demand. The real slab law may
depend on the prior word. The synthetic mask is independent of that
history and may be inserted into its product comparison.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s b L : ℕ} {K ι : Type*} [Fintype K] [DecidableEq K]
    {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
    {p : ∀ i, Law (κ i)} {z : ℝ} {key : Fin s → K} {q : K → Finset ι}
    {M : (∀ i, κ i) → Sites s} {B : Set (∀ i, κ i)}
    {w target : Word s}

def coarse (key : Fin s → K) (w target : Word s) (b L : ℕ) :=
  {x : K → Bool | x ∈ sparse K b ∧ (errors w target \ draw key x).card ≤ L}

omit [Fintype ι] [DecidableEq ι] [DecidableEq K] [∀ i, Fintype (κ i)] in
theorem coarse_sub : coarse key w target b L ⊆ sparse K b := fun _ hx => hx.1

theorem supermask (hr : z/2 ∈ Set.Icc (0:ℝ) 1) (hk : Function.Surjective key)
    (hm : Double key) (hread : ∀ i, Reads (q (key i)) (fun x => i ∈ M x))
    (hd : Separate univ q)
    (hl : ∀ i, z/2 ≤ (product p).P {x | i ∈ M x})
    (hu : ∀ i, (product p).P {x | i ∈ M x} ≤ 2*z)
    (bad : ∀ x ∈ B, (M x).card < b ∧ (errors w target \ M x).card ≤ L) :
    (product p).P B ≤ 8^b * (toss K hr).P (coarse key w target b L) := by
  refine sparse_compare hr hk hm hread hd hl hu coarse_sub ?_
  intro x hx
  obtain ⟨hb,he⟩ := bad x hx
  refine ⟨occupy_short hb,le_trans (card_le_card ?_) he⟩
  intro i hi
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2
    (occupy_covers key (M x) h)⟩

theorem supermask_repeated (hr : z/2 ∈ Set.Icc (0:ℝ) 1) (hk : Function.Surjective key)
    (hm : Double key) (hread : ∀ i, Reads (q (key i)) (fun x => i ∈ M x))
    (hd : Separate univ q)
    (hl : ∀ i, z/2 ≤ (product p).P {x | i ∈ M x})
    (hu : ∀ i, (product p).P {x | i ∈ M x} ≤ 2*z)
    (bad : ∀ x ∈ B, (M x).card < b) (hb : 80*(b:ℝ) ≤ z*s) :
    (product p).P B ≤ Real.exp (-z*s/32) := by
  refine (sparse_compare (b := b) (C := sparse K b) hr hk hm hread hd hl hu (fun _ h => h)
    (fun x hx => occupy_short (bad x hx))).trans ?_
  refine le_trans ?_ (compressed_price hb)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sparse_sites hm hr b).trans ?_
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

end
end Erdos1183.Near
