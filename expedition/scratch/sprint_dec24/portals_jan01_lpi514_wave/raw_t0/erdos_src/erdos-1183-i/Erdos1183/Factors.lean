import Erdos1183.Tensor

/-! Exact products and exponential moments on pairwise disjoint table scopes. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]


variable {a : Type*} {s : Finset a} {q : a → Finset ι} {f : a → (∀ i, κ i) → ℝ}

omit [Fintype ι] [∀ i, Fintype (κ i)] in
theorem reads_prod (hr : ∀ j ∈ s, Reads (q j) (f j)) :
    Reads (s.biUnion q) (fun x => ∏ j ∈ s, f j x) := by
  intro x y he
  exact prod_congr rfl fun j hj => hr j hj x y
    (fun i hi => he i (mem_biUnion.mpr ⟨j,hj,hi⟩))

omit [Fintype ι] [∀ i, Fintype (κ i)] in
theorem reads_sum (hr : ∀ j ∈ s, Reads (q j) (f j)) :
    Reads (s.biUnion q) (fun x => ∑ j ∈ s, f j x) := by
  intro x y he
  exact sum_congr rfl fun j hj => hr j hj x y
    (fun i hi => he i (mem_biUnion.mpr ⟨j,hj,hi⟩))

def Separate (s : Finset a) (q : a → Finset ι) : Prop :=
  ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (q j) (q k)

omit [Fintype ι] [DecidableEq ι] in
theorem Separate.mono {t : Finset a} (h : Separate s q) (ht : t ⊆ s) :
    Separate t q := fun j hj k hk => h j (ht hj) k (ht hk)

theorem factors (p : ∀ i, Law (κ i))
    (hr : ∀ j ∈ s, Reads (q j) (f j)) (hd : Separate s q) :
    (product p).E (fun x => ∏ j ∈ s, f j x) = ∏ j ∈ s, (product p).E (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hs := subset_insert j s
    have ht : ∀ k ∈ s, Reads (q k) (f k) := fun k hk => hr k (hs hk)
    have h : Disjoint (q j) (s.biUnion q) := by
      rw [disjoint_left]
      intro i hi hu
      obtain ⟨k,hk,hik⟩ := mem_biUnion.mp hu
      exact disjoint_left.mp (hd j (mem_insert_self _ _) k (hs hk)
        (fun e => hj (e.symm ▸ hk))) hi hik
    simp only [prod_insert hj]
    rw [factor p (hr j (mem_insert_self _ _)) (reads_prod ht) h, ih ht (hd.mono hs)]

theorem E_prod (p : ∀ i, Law (κ i)) (t : Finset ι) (g : ∀ i, κ i → ℝ) :
    (product p).E (fun x => ∏ i ∈ t, g i (x i)) =
      ∏ i ∈ t, (p i).E (g i) := by
  rw [factors p (q := fun i => {i}) (f := fun i x => g i (x i))
     (s := t) (fun i _ => (reads_i i).comp (g i))]
  · exact prod_congr rfl fun i _ => E_eval p i (g i)
  · intro i _ j _ he
    simp [he]

/-- If on an event a nonnegative query is at least a positive threshold,
its integral gives a tail bound. -/
theorem markov (μ : Law Ω) {B : Set Ω} {g : Ω → ℝ} {t : ℝ}
    (hn : ∀ x, 0 ≤ g x) (he : ∀ x ∈ B, t ≤ g x) : t * μ.P B ≤ μ.E g := by
  rw [P,← E_mul]
  apply μ.E_mono
  intro x
  by_cases h : x ∈ B
  · rw [ind_of_mem h,mul_one]; exact he x h
  · rw [ind_of_notMem h,mul_zero]; exact hn x

theorem exp_tail (p : ∀ i, Law (κ i)) {B : Set (∀ i, κ i)} {slope t : ℝ} {u : a → ℝ}
    (hr : ∀ j ∈ s, Reads (q j) (f j)) (hd : Separate s q)
    (he : ∀ x ∈ B, t ≤ slope * ∑ j ∈ s, f j x)
    (hm : ∀ j ∈ s, (product p).E (fun x => Real.exp (slope * f j x)) ≤ Real.exp (u j)) :
    (product p).P B ≤ Real.exp ((∑ j ∈ s, u j) - t) := by
  let g := fun j x => Real.exp (slope * f j x)
  have hg : ∀ j ∈ s, Reads (q j) (g j) :=
    fun j hj => (hr j hj).comp (fun b => Real.exp (slope * b))
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _),mul_comm]
  calc
    _ ≤ (product p).E (fun x => ∏ j ∈ s, g j x) := by
      apply markov _ (fun _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
      intro x hx
      simpa only [mul_sum,Real.exp_sum,g] using Real.exp_le_exp.mpr (he x hx)
    _ ≤ _ := by
      rw [factors p hg hd, Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => (product p).E_nn
        (fun x => (Real.exp_pos _).le)) hm

end
end Erdos1183.Law
