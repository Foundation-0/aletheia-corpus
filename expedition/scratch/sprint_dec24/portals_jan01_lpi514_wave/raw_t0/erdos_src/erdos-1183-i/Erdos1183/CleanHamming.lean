import Erdos1183.CleanBank
import Erdos1183.CleanSurvive

/-!
Exact finite fair-sign price including zero errors. A generating function
parameter is used to avoid choosing the positions of the errors.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s m : ℕ} {Ω : Type*} {ι : Type*} {κ : ι → Type*} {t : ℝ}

def tilt (t : ℝ) (A : Set Ω) (x : Ω) : ℝ := if x ∈ A then t else 1

theorem tilt_E [Fintype Ω] (μ : Law Ω) (A : Set Ω) (t : ℝ) (h : μ.P A = 1/2) :
    μ.E (tilt t A) = (1+t)/2 := by
  have he : tilt t A = fun x => 1 + (t-1) * ind A x := by
    ext x
    by_cases hx : x ∈ A <;> simp [tilt,hx]
  rw [he,Law.E_add,Law.E_const,Law.E_mul,← P,h]
  ring

theorem tilt_read {A : Set (∀ i, κ i)} {r : Finset ι}
    (h : Reads r (fun x => x ∈ A)) (t : ℝ) : Reads r (tilt t A) := by
  intro x y he
  have hc : (x ∈ A) = (y ∈ A) := h x y he
  simp only [tilt,hc]

theorem tilt_prod (t : ℝ) (I : Sites s) (A : Fin s → Set Ω) (x : Ω) :
    (∏ i ∈ I, tilt t (A i) x) = t ^ (select I A x).card := by
  unfold tilt select
  rw [← prod_filter (fun i => x ∈ A i) (fun _ => t),prod_const]

variable [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
  {I : Sites s} {q : Fin s → Finset ι} {A : Fin s → Set (∀ i, κ i)}
  {B : Set (∀ i, κ i)}

theorem hamming_tilt (p : ∀ i, Law (κ i)) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i ∈ I, Reads (q i) (fun x => x ∈ A i)) (hd : Separate I q)
    (hp : ∀ i ∈ I, (product p).P (A i) = 1/2)
    (bad : ∀ x ∈ B, (select I A x).card ≤ m) :
    t^m * (product p).P B ≤ ((1+t)/2)^I.card := by
  let f := fun i => tilt t (A i)
  calc
    _ ≤ (product p).E (fun x => ∏ i ∈ I, f i x) := by
      apply markov
      · intro x
        exact (tilt_prod t I A x).symm ▸ pow_nonneg ht.1 _
      · intro x hx
        dsimp only [f]
        rw [tilt_prod]
        exact pow_le_pow_of_le_one ht.1 ht.2 (bad x hx)
    _ = ∏ i ∈ I, (1+t)/2 := by
      rw [factors p (f := f) (fun i hi => tilt_read (hr i hi) t) hd]
      exact prod_congr rfl fun i hi => tilt_E _ _ _ (hp i hi)
    _ = _ := prod_const _

theorem hamming_zero (p : ∀ i, Law (κ i))
    (hr : ∀ i ∈ I, Reads (q i) (fun x => x ∈ A i)) (hd : Separate I q)
    (hp : ∀ i ∈ I, (product p).P (A i) = 1/2)
    (bad : ∀ x ∈ B, (select I A x).card ≤ 0) :
    (product p).P B ≤ (1/2:ℝ)^I.card := by
  simpa using hamming_tilt p (t := 0) ⟨le_rfl,zero_le_one⟩ hr hd hp bad

theorem hamming (p : ∀ i, Law (κ i)) {n : ℝ} (hn : 1 ≤ n) (hc : (I.card:ℝ) ≤ n)
    (hr : ∀ i ∈ I, Reads (q i) (fun x => x ∈ A i)) (hd : Separate I q)
    (hp : ∀ i ∈ I, (product p).P (A i) = 1/2)
    (bad : ∀ x ∈ B, (select I A x).card ≤ m) :
    (product p).P B ≤ n^m * Real.exp 1 * (1/2:ℝ)^I.card := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have ht : 1/n ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hn').mpr hn⟩
  have haux : (1+1/n)^I.card ≤ Real.exp 1 := by
    have h₀ : 1+1/n ≤ Real.exp (1/n) := by rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h₀ I.card).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,mul_one]
    exact (div_le_one hn').mpr hc
  have hh := hamming_tilt p ht hr hd hp bad
  rw [one_div,inv_pow,inv_mul_le_iff₀ (pow_pos hn' _)] at hh
  rw [one_div] at haux
  refine hh.trans ?_
  rw [mul_assoc,div_pow,one_div,inv_pow,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haux (by positivity))
    (by positivity)

end
end Erdos1183.Near
