import Erdos1183.CleanSlab

/-!
The first-conditioned supermask is compared on sparse events with
artificial independent part bits of rate z/2. The comparison loss is
at most eight per hit. This comparison is uniform in the earlier history.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

theorem part_complement {Ω : Type*} [Fintype Ω] (μ : Law Ω) (f : Ω → Bool) :
    μ.P {x | f x = false} + μ.P {x | f x = true} = 1 := by
  rw [P,P,← Law.E_add]
  refine Eq.trans ?_ (μ.E_const 1)
  apply μ.E_congr
  intro x
  cases he : f x <;> simp [ind,cut,he]

theorem projection_le {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (μ : Law Ω) (ν : Law Ψ) (π : Ω → Ψ) {B : Set Ω} {C : Set Ψ} {u : ℝ}
    (h : ∀ y ∈ C, μ.P {x | π x = y} ≤ u * ν.mass y)
    (he : ∀ x ∈ B, π x ∈ C) :
    μ.P B ≤ u * ν.P C := by
  let A := fun y => {x | π x = y}
  let I := univ.filter (fun y => y ∈ C)
  have hsub : B ⊆ someHit I A := fun x hx =>
    ⟨π x,mem_filter.mpr ⟨mem_univ _,he x hx⟩,rfl⟩
  refine (μ.P_mono hsub).trans ((hit_price μ (fun y hy => h y (mem_filter.mp hy).2)).trans ?_)
  rw [← mul_sum,P,E]
  apply le_of_eq
  congr 1
  rw [sum_filter]
  exact sum_congr rfl fun y _ => by by_cases hy : y ∈ C <;> simp [hy]

variable {s b : ℕ} {K ι : Type*} {κ : ι → Type*} [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
    {p : ∀ i, Law (κ i)} {r : ℝ} {key : Fin s → K} {q : K → Finset ι}
    {M : (∀ i, κ i) → Sites s}

theorem sparse_point {F : (∀ i, κ i) → K → Bool} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hread : ∀ k, Reads (q k) (fun x => F x k)) (hd : Separate univ q)
    (hl : ∀ k, r ≤ (product p).P {x | F x k = true})
    (hu : ∀ k, (product p).P {x | F x k = true} ≤ 8*r)
    (y : K → Bool) (hy : y ∈ sparse K b) :
    (product p).P {x | F x = y} ≤ 8^b * (toss K hr).mass y := by
  let A := fun k => {x | F x k = y k}
  let w := fun k => if y k then (8:ℝ) else 1
  have hw : (∏ k, w k) ≤ 8^b := by
    unfold w
    rw [← prod_filter (fun k => y k = true) (fun _ => (8:ℝ)),prod_const]
    exact pow_le_pow_right₀ (by norm_num) hy
  have h₁ : ∀ k ∈ univ, Reads (q k) (ind (A k)) := by
    intro k _
    apply readInd
    intro x v he
    exact congrArg (fun t => t = y k) (hread k x v he)
  have h₂ : ∀ k ∈ univ, (product p).E (ind (A k)) ≤ w k * (coin r hr).mass (y k) := by
    intro k _
    change (product p).P {x | F x k = y k} ≤ _
    unfold w
    cases he : y k with
    | true => exact hu k
    | false =>
      change (product p).P {x | F x k = false} ≤ 1 * (1-r)
      linarith only [hl k,part_complement (product p) (fun x => F x k)]
  have he : {x | F x = y} = {x | ∀ k ∈ univ, x ∈ A k} := by
    ext x
    simp [A,funext_iff]
  rw [he,P,← funext (ind_all univ A),factors p h₁ hd]
  refine (prod_le_prod₀ (fun k _ => (product p).P_nn (A k)) h₂).trans ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right hw ((toss K hr).nonneg y)

theorem sparse_compare {z : ℝ} {B : Set (∀ i, κ i)} {C : Set (K → Bool)}
    (hr : z/2 ∈ Set.Icc (0:ℝ) 1) (hk : Function.Surjective key) (hm : Double key)
    (hread : ∀ i, Reads (q (key i)) (fun x => i ∈ M x)) (hd : Separate univ q)
    (hl : ∀ i, z/2 ≤ (product p).P {x | i ∈ M x})
    (hu : ∀ i, (product p).P {x | i ∈ M x} ≤ 2*z)
    (hc : C ⊆ sparse K b) (he : ∀ x ∈ B, occupied key (M x) ∈ C) :
    (product p).P B ≤ 8^b * (toss K hr).P C := by
  refine projection_le (product p) (toss K hr) (fun x => occupied key (M x)) ?_ he
  intro y hy
  refine sparse_point (F := fun x => occupied key (M x)) hr (part_value hread)
    hd ?_ ?_ y (hc hy)
  · intro k
    exact part_lower hk k hl
  · intro k
    refine le_trans (part_upper hm k (show 0 ≤ z by linarith only [hr.1]) hu) ?_
    linarith

end
end Erdos1183.Near
