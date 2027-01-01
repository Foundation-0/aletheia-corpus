import Erdos1183.Greedy

/-! Successive draws with discarded histories and restricted queries.
The reference kernel may retain its dependence on observed old data. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]


variable {Ξ : Type*} [Fintype Ξ] {α β : Type*}

def step (μ : Law Ω) (K : Ω → Law Ξ) : Law (Ω × Ξ) where
  mass z := μ.mass z.1 * (K z.1).mass z.2
  nonneg z := mul_nonneg (μ.nonneg _) ((K _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum,Law.total]

theorem E_step (μ : Law Ω) (K : Ω → Law Ξ) (f : Ω × Ξ → ℝ) :
    (μ.step K).E f = μ.E (fun x => (K x).E (fun y => f (x,y))) := by
  rw [E,Fintype.sum_prod_type,E]
  simp only [step,E,mul_sum,mul_assoc]

theorem cut_step (μ : Law Ω) (K : Ω → Law Ξ) (A : Set Ω) (B : Ω → Set Ξ) (f : Ω × Ξ → ℝ) :
    (μ.step K).E (cut {z | z.1 ∈ A ∧ z.2 ∈ B z.1} f) =
      μ.E (cut A fun x => (K x).E (cut (B x) fun y => f (x,y))) := by
  rw [E_step]
  apply μ.E_congr
  intro x
  by_cases hx : x ∈ A <;> simp [cut,hx]
  rfl

theorem P_step (μ : Law Ω) (K : Ω → Law Ξ) (A : Set Ω) (B : Ω → Set Ξ) :
    (μ.step K).P {z | z.1 ∈ A ∧ z.2 ∈ B z.1} =
      μ.E (cut A fun x => (K x).P (B x)) := μ.cut_step K A B _

def Sees (π : Ω → α) (f : Ω → ℝ) : Prop := ∀ x y, π x = π y → f x = f y

def Dominates (μ ρ : Law Ω) (A : Set Ω) (π : Ω → α) (c : ℝ) : Prop :=
  ∀ f, Sees π f → (∀ x, 0 ≤ f x) → μ.E (cut A f) ≤ c * ρ.E f

def Stable (K : Ω → Law Ξ) (π : Ω → α) (q : Ξ → β) : Prop :=
  ∀ x y, π x = π y → ∀ f, Sees q f → (K x).E f = (K y).E f

variable {μ ρ : Law Ω} {K T : Ω → Law Ξ} {π : Ω → α} {q : Ξ → β} {c d : ℝ}
    {A : Set Ω} {B : Ω → Set Ξ}

omit [Fintype Ω] in
theorem Stable.fixed (t : Law Ξ) (π : Ω → α) (q : Ξ → β) :
    Stable (fun _ => t) π q := fun _ _ _ _ _ => rfl

theorem dominates_refl (μ : Law Ω) (A : Set Ω) (π : Ω → α) : Dominates μ μ A π 1 := by
  intro f _ hf
  rw [one_mul]
  apply μ.E_mono
  intro x
  by_cases hx : x ∈ A <;> simp [cut,hx,hf x]

/-- The backward closure requirement is localized in the stability assumption.
Unreached histories need no inequality for the actual draw. -/
theorem Dominates.step (h : Dominates μ ρ A π c) (hd : 0 ≤ d)
    (ht : Stable T π q) (hnew : ∀ x ∈ A, Dominates (K x) (T x) (B x) q d) :
    Dominates (μ.step K) (ρ.step T) {z | z.1 ∈ A ∧ z.2 ∈ B z.1}
      (fun z => (π z.1, q z.2)) (c*d) := by
  intro f hr hf
  have read : ∀ x, Sees q (fun y => f (x,y)) :=
    fun x _ _ he => hr _ _ (Prod.ext rfl he)
  let g (x : Ω) := (T x).E (fun y => f (x,y))
  have hsee : Sees π g := by
    intro x y hx
    change (T x).E _ = (T y).E _
    rw [ht x y hx _ (read x)]
    exact (T y).E_congr fun z => hr _ _ (Prod.ext hx rfl)
  have hgn : ∀ x, 0 ≤ g x := fun x => (T x).E_nn fun y => hf (x,y)
  rw [cut_step,E_step]
  calc
    _ ≤ μ.E (cut A (fun x => d * g x)) := by
      apply μ.E_mono
      intro x
      by_cases hx : x ∈ A
      · simp only [cut,hx,ite_true]
        exact hnew x hx _ (read x) (fun y => hf (x,y))
      · simp [cut,hx]
    _ ≤ c * ρ.E (fun x => d * g x) := by
      exact h _ (fun x y he => congrArg (d * ·) (hsee x y he))
          (fun x => mul_nonneg hd (hgn x))
    _ = _ := by rw [ρ.E_mul,mul_assoc]

theorem Dominates.shrink {A' : Set Ω} (h : Dominates μ ρ A π c) (ha : A' ⊆ A) :
    Dominates μ ρ A' π c := by
  intro f hr hf
  exact (μ.cut_mono ha hf).trans (h f hr hf)

omit [Fintype Ω] in
@[simp] theorem cut_univ (f : Ω → ℝ) : cut Set.univ f = f := by
  funext
  simp [cut]

theorem Dominates.compose {ν : Law Ω} (h : Dominates μ ρ A π c)
    (h' : Dominates ρ ν Set.univ π d) (hc : 0 ≤ c) :
    Dominates μ ν A π (c*d) := by
  intro f hr hf
  refine (h f hr hf).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  simpa only [cut_univ] using h' f hr hf

/-- Reweight only the histories in the current assignment slab. The denominator
is the incoming marginal in the slab, even when this moves probability between
earlier histories. No conditioning on each earlier observation is assumed. -/
theorem Dominates.renew (h : Dominates μ ρ Set.univ π c) (hd : 0 ≤ d)
    (ha : 0 < μ.P A) (ht : Stable T π q)
    (hnew : ∀ x ∈ A, Dominates (K x) (T x) Set.univ q d) :
    Dominates ((μ.cond ha).step K) (ρ.step T) Set.univ
      (fun z => (π z.1, q z.2)) (c*d/μ.P A) := by
  intro f hr hf
  have hstep := (h.shrink (Set.subset_univ A)).step (K := K) (B := fun _ => Set.univ)
    hd ht hnew f hr hf
  rw [μ.cut_step K A (fun _ => Set.univ) f] at hstep
  simp only [cut_univ] at hstep ⊢
  rw [E_step,E_cond,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hstep ha.le

theorem Dominates.bound (h : Dominates μ ρ A π c) (he : c ≤ d) :
    Dominates μ ρ A π d := by
  intro f hr hf
  exact (h f hr hf).trans (mul_le_mul_of_nonneg_right he (ρ.E_nn hf))

/-- Flattening a positive step never adds histories outside either support. -/
theorem step_support {x : Ω} {y : Ξ} (h : 0 < (μ.step K).mass (x,y)) :
    0 < μ.mass x ∧ 0 < (K x).mass y := by
  change 0 < μ.mass x * (K x).mass y at h
  exact ⟨pos_of_mul_pos_left h ((K x).nonneg y),pos_of_mul_pos_right h (μ.nonneg x)⟩

end
end Erdos1183.Law
