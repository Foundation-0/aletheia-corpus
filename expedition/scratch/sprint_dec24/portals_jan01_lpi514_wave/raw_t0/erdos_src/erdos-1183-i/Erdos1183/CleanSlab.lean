import Erdos1183.CleanReplica
import Erdos1183.CleanBuckets

/-!
Supermask shortcut. A coarse independent part has at most two sites.
Record only whether it hit at least one. Marginal bounds on single
sites are sufficient, even if the two hits are perfectly correlated.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s b : ℕ} {K Ω : Type*} [DecidableEq K] [Fintype K] {key : Fin s → K}

/-- The set of occupied coarse parts. -/
def occupied (key : Fin s → K) (M : Sites s) (k : K) : Bool :=
  decide (k ∈ M.image key)

def yes (x : K → Bool) := univ.filter (fun k => x k = true)

omit [DecidableEq K] in
@[simp] theorem yes_mem {x : K → Bool} {k : K} : k ∈ yes x ↔ x k = true := by simp [yes]

theorem occupied_image (key : Fin s → K) (M : Sites s) :
    yes (occupied key M) = M.image key := by
  ext k
  simp [occupied]

def sparse (K : Type*) [Fintype K] (b : ℕ) := {x : K → Bool | (yes x).card ≤ b}

theorem occupy_short {M : Sites s} (h : M.card < b) :
    occupied key M ∈ sparse K b := by
  change (yes _).card ≤ b
  rw [occupied_image]
  exact card_image_le.trans h.le

omit [Fintype K] in
theorem occupy_covers (key : Fin s → K) (M : Sites s) :
    M ⊆ draw key (occupied key M) := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,decide_eq_true (mem_image_of_mem _ hi)⟩

theorem Double.draw_size (hd : Double key) {x : K → Bool} (he : x ∈ sparse K b) :
    (draw key x).card ≤ b*2 := by
  refine (hd.image _).trans (Nat.mul_le_mul_right _ ?_)
  refine le_trans (card_le_card ?_) (show (yes x).card ≤ b from he)
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  exact yes_mem.mpr (mem_filter.mp hi).2

variable [Fintype Ω] {M : Ω → Sites s} {μ : Law Ω} {z : ℝ}

def atPart (key : Fin s → K) (M : Ω → Sites s) (k : K) :=
  {x | occupied key (M x) k = true}

omit [Fintype Ω] [Fintype K] in
theorem atPart_iff {x : Ω} {k : K} :
    x ∈ atPart key M k ↔ ∃ i ∈ bucket univ key k, i ∈ M x := by
  simp [atPart,occupied,bucket,mem_image,and_comm]

omit [Fintype K] in
theorem part_lower (hk : Function.Surjective key) (k : K)
    (hl : ∀ i, z/2 ≤ μ.P {x | i ∈ M x}) :
    z/2 ≤ μ.P (atPart key M k) := by
  obtain ⟨i,rfl⟩ := hk k
  refine (hl i).trans (μ.P_mono ?_)
  intro x hx
  exact atPart_iff.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩

omit [Fintype K] in
theorem part_upper (hk : Double key) (k : K) (hz : 0 ≤ z)
    (hu : ∀ i, μ.P {x | i ∈ M x} ≤ 2*z) :
    μ.P (atPart key M k) ≤ 4*z := by
  have he : atPart key M k = someHit (bucket univ key k) (fun i => {x | i ∈ M x}) := by
    ext x
    exact atPart_iff
  rw [he]
  refine (hit_price μ (fun i _ => hu i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((bucket univ key k).card:ℝ) ≤ 2 := by exact_mod_cast hk k
  linarith only [mul_le_mul_of_nonneg_right hc hz]

omit [Fintype Ω] [Fintype K] in
theorem part_reads {ι : Type*} {κ : ι → Type*} {M : (∀ i, κ i) → Sites s}
    {q : K → Finset ι} (hr : ∀ i, Reads (q (key i)) (fun x => i ∈ M x)) (k : K) :
    Reads (q k) (fun x => x ∈ atPart key M k) := by
  intro x y he
  have h : ∀ i ∈ bucket univ key k, (i ∈ M x) = (i ∈ M y) := by
    intro i hi
    exact hr i x y (by rw [(mem_filter.mp hi).2]; exact he)
  change (x ∈ atPart key M k) = (y ∈ atPart key M k)
  rw [atPart_iff,atPart_iff]
  exact propext ⟨fun ⟨i,hi,hx⟩ => ⟨i,hi,(h i hi).mp hx⟩,
    fun ⟨i,hi,hy⟩ => ⟨i,hi,(h i hi).mpr hy⟩⟩



omit [Fintype Ω] [Fintype K] in
theorem part_value {ι : Type*} {κ : ι → Type*} {M : (∀ i, κ i) → Sites s}
    {q : K → Finset ι} (hr : ∀ i, Reads (q (key i)) (fun x => i ∈ M x)) (k : K) :
    Reads (q k) (fun x => occupied key (M x) k) := by
  intro x y he
  have h : (occupied key (M x) k = true) = (occupied key (M y) k = true) :=
    part_reads hr k x y he
  change occupied key (M x) k = occupied key (M y) k
  cases hx : occupied key (M x) k <;> cases hy : occupied key (M y) k <;>
    simp [hx,hy] at *

end
end Erdos1183.Near
