import Erdos1183.PlaneUses

/-! Compare only the probed entries of the heterogeneous product.
Charges are summed over vector components even when the probes
share the same first-conditioned slab. -/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n : ℕ}
  [Fintype G] [Fintype W] [DecidableEq W] {p : Plane W G Λ D J n}
variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]
variable {T : Finset W} {F : Draws W Λ → ℝ} {s : Finset G}
  {Ω' : Type*} {r : p.Kernel Ω} {x : Ω} {r' : p.Kernel Ω'} {x' : Ω'}

def SameOn (r : p.Kernel Ω) (x : Ω) (r' : p.Kernel Ω') (x' : Ω') (s : Finset G)
    (T : Finset W) :=
  ∀ w ∈ T, ∀ g ∉ s, r.first x (p.loc w g) = r'.first x' (p.loc w g)

theorem SameOn.slab (he : SameOn r x r' x' s T) {z : Sigma Λ}
    (hz : Sum.inr z ∈ p.watch T) (hg : z.1 ∉ s) :
    r.first x z = r'.first x' z := by
  obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hz
  obtain ⟨j,_,hj⟩ := mem_image.mp hw'
  cases j with
  | none => cases hj
  | some g =>
    have he' : p.loc w g = z := Sum.inr.inj hj
    subst z
    exact he _ hw _ hg

theorem Kernel.new {z : Sigma Λ} (r : p.Kernel Ω) (x : Ω) (hz : z.1 ∈ s) :
    r.hybridLaw x s (.inr z) = toss W (valid (rate_nn J)) :=
  ite_eq_left hz

theorem Kernel.old {z : Sigma Λ} (r : p.Kernel Ω) (x : Ω) (hz : z.1 ∉ s) :
    r.hybridLaw x s (.inr z) = r.first x z :=
  ite_eq_right hz

theorem SameOn.upper (he : SameOn r x r' x' s T) (hf : p.Uses T F) :
    (product (r.hybridLaw x s)).E F ≤ (product (r'.hybridLaw x' s)).E F := by
  have hq : ∀ i ∈ p.watch T, r.hybridLaw x s i = r'.hybridLaw x' s i := by
    rintro (w|z) hi
    · rfl
    by_cases hz : z.1 ∈ s
    · exact (r.new x hz).trans (r'.new x' hz).symm
    exact (r.old x hz).trans ((he.slab hi hz).trans (r'.old x' hz).symm)
  simpa only [prod_const_one,one_mul] using
    (coordinate_query (r.hybridLaw x s) (r'.hybridLaw x' s) hf.read (fun _ => 1)
      (fun _ _ => zero_le_one) (fun i hi y => by rw [hq i hi,one_mul]))

theorem SameOn.stable (he : SameOn r x r' x' s T) (hf : p.Uses T F) :
    (product (r.hybridLaw x s)).E F = (product (r'.hybridLaw x' s)).E F :=
  le_antisymm (he.upper hf)
    (SameOn.upper (s := s) (fun _ hw _ hg => (he _ hw _ hg).symm) hf)

theorem SameOn.compare (he : SameOn r x r' x' s T) (hf : p.Uses T F)
    (hn : ∀ y, 0 ≤ F y) {δ : ℝ} (hd : 0 ≤ δ) (hm : ∀ g ∈ s, charge (p.band g) J ≤ δ) :
    (product (r.law x)).E F ≤ Real.exp (δ * ((T.card * (Fintype.card G+1) : ℕ) : ℝ)) *
      (product (r'.hybridLaw x' s)).E F := by
  rw [← he.stable hf]
  let c := fun i => Real.exp (δ * (p.slice T i).card)
  have hp : (∏ i, c i) = Real.exp (δ * ((T.card * (Fintype.card G+1) : ℕ) : ℝ)) := by
    simp only [c,← Real.exp_sum,← mul_sum,← Nat.cast_sum,total_width]
  rw [← hp]
  apply coordinate_compare _ _ _ _ (fun _ => (Real.exp_pos _).le)
  intro i y
  have hh : 1 ≤ c i :=
    Real.one_le_exp_iff.mpr (mul_nonneg hd (Nat.cast_nonneg _))
  have hl := le_mul_of_one_le_left ((r.hybridLaw x s i).E_nn
    (fun a => hn (Function.update y i a))) hh
  cases i with
  | inl w => exact hl
  | inr z =>
    by_cases hz : z.1 ∈ s
    · have h₁ := r.cost x z _ _ (hf.letter z y) (fun _ => hn _)
      rw [r.new x hz]
      refine h₁.trans ?_
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hm _ hz) (Nat.cast_nonneg _)))
        (E_nn _ (fun _ => hn _))
    have he' : r.law x (.inr z) = r.hybridLaw x s (.inr z) := (r.old x hz).symm
    rw [he']
    exact hl

end
end Erdos1183.Near.Remote.Plane
