import Erdos1183.LineCount
import Erdos1183.Few

/-! Signed moment codes for a translated box of polynomial coefficients.
Only variations between individuals in one box matter. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : κ → ι → ℤ} {u f : α → ι → ℤ}


theorem few_int {g : α → ℤ} (h : ∀ x ∈ s, ∀ y ∈ s, g x - g y ≤ k) :
    Few s g (k+1) := by
  apply few_iff.mpr
  have ht : ((s.image g).card : ℤ)*1 ≤ (k:ℤ)+1 := by
    apply width_count zero_le_one (Int.natCast_nonneg k)
    intro v hv z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [one_mul]
    exact h _ hx _ hy
  omega

def momentVec (w : κ → ι → ℤ) (g : ι → ℤ) (j : κ) := ∑ i, w j i * g i

def Varies (s : Finset α) (w : κ → ι → ℤ) (u : α → ι → ℤ) :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ a : κ → ℤ, ∀ i, u x i - u y i = ∑ j, w j i * a j

theorem Varies.cancel (h : Varies s w u) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    {g g' : ι → ℤ} (hh : momentVec w g = momentVec w g') :
    ∑ i, (u x i - u y i)*(g i - g' i) = 0 := by
  obtain ⟨a,ha⟩ := h x hx y hy
  simp only [ha,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  calc
    _ = (momentVec w g j - momentVec w g' j)*a j := by
      unfold momentVec
      rw [← sum_sub_distrib,sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = 0 := by rw [hh,sub_self,zero_mul]

theorem Varies.determine (h : Varies s w u) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    {χ : ι → ℤ → ℤ} (hc : ∀ i, Monotone (χ i))
    (hh : momentVec w (fun i => χ i (u x i)) = momentVec w (fun i => χ i (u y i))) :
    (fun i => χ i (u x i)) = fun i => χ i (u y i) := by
  have hp (i : ι) (_ : i ∈ (univ : Finset ι)) :
      0 ≤ (u x i-u y i)*(χ i (u x i) - χ i (u y i)) := by
    rcases le_total (u x i) (u y i) with h'|h'
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (sub_nonpos.mpr (hc i h'))
    · exact mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (hc i h'))
  funext i
  rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hp).mp (h.cancel hx hy hh) i (mem_univ i))
    with h'|h'
  · exact congrArg (χ i) (sub_eq_zero.mp h')
  · exact sub_eq_zero.mp h'


def momentCost (n c d b : ℕ) := (n*(c*d)+1)^b

theorem few_moments {c d : ℕ} (hw : ∀ j i, |w j i| ≤ (c:ℤ))
    (hf : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |f x i-f y i| ≤ (d:ℤ)) :
    Few s (fun x => momentVec w (f x))
      (momentCost (Fintype.card ι) c d (Fintype.card κ)) := by
  let H := fun j x => momentVec w (f x) j
  let v := Fintype.card ι*(c*d)
  have hh : ∀ j, Few s (H j) (v+1) := by
    intro j
    apply few_int
    intro x hx y hy
    unfold H momentVec
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _i : ι, (c:ℤ)*d := by
        apply sum_le_sum
        intro i _
        rw [← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (hw j i) (hf x hx y hy i) (abs_nonneg _) (by positivity)
      _ = _ := by simp [v]
  simpa only [prod_const,card_univ,H,v,momentCost] using few_pi H (fun _ => v+1) hh

theorem Varies.rounded (h : Varies s w u)
    {χ : ι → ℤ → ℤ} (hc : ∀ i, Monotone (χ i))
    {c d : ℕ} (hw : ∀ j i, |w j i| ≤ (c:ℤ))
    (hf : ∀ x ∈ s, ∀ y ∈ s, ∀ i, χ i (u x i)-χ i (u y i) ≤ (d:ℤ)) :
    Few s (fun x i => χ i (u x i))
      (momentCost (Fintype.card ι) c d (Fintype.card κ)) := by
  have ht : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |χ i (u x i)-χ i (u y i)| ≤ (d:ℤ) := by
    intro x hx y hy i
    rw [abs_le]
    exact ⟨by have := hf y hy x hx i; omega,hf x hx y hy i⟩
  exact (few_moments (f := fun x i => χ i (u x i)) hw ht).of_fibers
    (fun _ hx _ hy h' => h.determine hx hy hc h')


def binCost (n c b : ℕ) := momentCost n c (2*(b*c)+2) b

theorem Varies.binned (h : Varies s w u)
    {P W : ℤ} (hw : 0 < W) (hl : W ≤ P)
    {c d : ℕ} (hwt : ∀ j i, |w j i| ≤ (c:ℤ))
    (hf : ∀ x ∈ s, ∀ y ∈ s, ∀ i, u x i - u y i ≤ (d:ℤ)*W) :
    Few s (fun x i => modBin P W (u x i))
      (momentCost (Fintype.card ι) c (2*d+2) (Fintype.card κ)) := by
  have hp := hw.trans_le hl
  refine (h.rounded (χ := fun _ => counter P W) (fun _ => counter_mono hp hw)
    (d := 2*d+2) hwt ?_).of_fibers ?_
  · exact fun _ hx _ hy i => counter_range hp hw hl (hf _ hx _ hy i)
  · intro x _ y _ he
    exact funext (fun i => bin_of_counter hp hw (congrFun he i))

end
end Erdos1183.Row
