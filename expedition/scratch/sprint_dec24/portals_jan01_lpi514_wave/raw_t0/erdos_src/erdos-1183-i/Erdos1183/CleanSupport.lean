import Erdos1183.CleanBank
import Erdos1183.CleanOldCost

/-!
Distinct U entries remain independent under an arbitrary request
computed outside those entries in the comparison product law.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {ι α Ω : Type*} [Fintype ι] [DecidableEq ι]

theorem distinct_exact (p : Bank ι) (X : Finset α) (key : α → ι)
    (hi : Set.InjOn key ↑X) (hp : ∀ i ∈ X, (p (key i)).1 = 1/2) (b : α → Bool) :
    p.law.P {x | ∀ i ∈ X, x (key i) = b i} = (1/2:ℝ)^X.card := by
  let A := fun i => ask (key i) (b i)
  have hd : Separate X (fun i => ({key i}:Finset ι)) := by
    intro i h₁ j h₂ hn
    have hneq : key i ≠ key j := fun he => hn (hi h₁ h₂ he)
    simp [hneq]
  change p.law.P {x | ∀ i ∈ X, x ∈ A i} = _
  rw [P, ← funext (ind_all X A), Bank.law,
    factors p.trial (f := fun i => ind (A i)) (fun i _ => ask_read _ _) hd]
  rw [← prod_const]
  apply prod_congr rfl
  intro i h
  change p.law.P (ask (key i) (b i)) = _
  rw [p.asks,hp i h]
  split <;> norm_num

theorem distinct_support (p : Bank ι) (X : Finset α) (key : α → ι)
    (hi : Set.InjOn key ↑X) (hp : ∀ i ∈ X, (p (key i)).1 = 1/2)
    {ext : Finset ι} (request : (ι → Bool) → α → Bool)
    (hr : Reads (κ := fun _ : ι => Bool) ext request)
    (hd : Disjoint ext (X.image key)) {B : Set (ι → Bool)}
    (hb : ∀ x ∈ B, ∀ i ∈ X, x (key i) = request x i) :
    p.law.P B ≤ (1/2:ℝ)^X.card := by
  have hs : ∀ x, 0 < (1:ℝ) →
      p.law.P (sectionAt B (X.image key) x) ≤ (1/2:ℝ)^X.card := by
    intro x _
    rw [← distinct_exact p X key hi hp (request x)]
    apply p.law.P_mono
    intro y hy i h
    have he := hb _ hy i h
    rw [renew_inside (mem_image_of_mem key h),fixed hr hd] at he
    exact he
  have hh := slice_flat p.trial (B := B) (f := fun _ => 1)
    (fun _ _ _ => rfl) hd (fun _ => zero_le_one) hs
  simpa only [Bank.law,P,one_mul,Law.E_const,mul_one] using hh

omit [Fintype ι] [DecidableEq ι] in
theorem distinct_thirds [Fintype Ω] {μ : Law Ω} {B : Set Ω} {n d : ℕ} {q : ℝ}
    (hb : μ.P B ≤ q^n * (1/2:ℝ)^n) (hn : 0 ≤ q) (hq : q^3 ≤ 4) (hd : 3*d ≤ n) :
    μ.P B * 2^d ≤ 1 := by
  have h : q ≤ 2 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.le 3
    linarith only [hh,hq]
  rw [← mul_pow] at hb
  have h₁ : q * (1/2:ℝ) ≤ 1 := by linarith only [h]
  have h₂ : (q * (1/2:ℝ))^3 * 2 ≤ 1 := by nlinarith only [hq]
  refine (mul_le_mul_of_nonneg_right
    (hb.trans (pow_le_pow_of_le_one (by positivity) h₁ hd)) (by positivity)).trans ?_
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) h₂

end
end Erdos1183.Near
