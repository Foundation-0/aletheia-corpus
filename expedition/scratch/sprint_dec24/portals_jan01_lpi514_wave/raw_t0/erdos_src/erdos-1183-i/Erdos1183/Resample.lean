import Erdos1183.ProductLaw

/-! Resampling one table entry and multiplying separate query costs. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]

open Function

theorem replace_mass (p : ∀ i, Law (κ i)) (i : ι) (r : Law (κ i))
    (x : ∀ i, κ i) (a : κ i) :
    (product p).mass x * r.mass a =
      (product (update p i r)).mass (update x i a) * (p i).mass (x i) := by
  dsimp only [product]
  rw [← prod_erase_mul _ (fun j => (p j).mass (x j)) (mem_univ i)]
  rw [← prod_erase_mul _ (fun j => ((update p i r) j).mass ((update x i a) j)) (mem_univ i)]
  simp only [update_self]
  rw [mul_right_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1,
    update_of_ne (mem_erase.mp hj).1]

theorem E_replace (p : ∀ i, Law (κ i)) (i : ι) (r : Law (κ i))
    (f : (∀ i, κ i) → ℝ) :
    (product (update p i r)).E f =
      (product p).E (fun x => r.E (fun a => f (update x i a))) := by
  let τ := fun z : (∀ i, κ i) × κ i => (update z.1 i z.2, z.1 i)
  have hτ : Involutive τ := by
    rintro ⟨x,a⟩
    simp [τ]
  let e : (∀ i, κ i) × κ i ≃ (∀ i, κ i) × κ i := ⟨τ,τ,hτ,hτ⟩
  let A (z : (∀ i, κ i) × κ i) := (product p).mass z.1 *
    (r.mass z.2 * f (update z.1 i z.2))
  let B (z : (∀ i, κ i) × κ i) := (product (update p i r)).mass z.1 *
    ((p i).mass z.2 * f z.1)
  have h : ∑ z, A z = ∑ z, B z := by
    apply Fintype.sum_equiv e
    rintro ⟨x,a⟩
    change A (x,a) = B (τ (x,a))
    dsimp only [A,B,τ]
    rw [← mul_assoc,replace_mass,mul_assoc]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply sum_congr rfl
    intro x _
    dsimp only [B]
    rw [← mul_sum,← sum_mul,(p i).total,one_mul]
  · simp only [A,E,mul_sum]

theorem E_eval (p : ∀ i, Law (κ i)) (i : ι) (f : κ i → ℝ) :
    (product p).E (fun x => f (x i)) = (p i).E f := by
  simpa only [update_self,update_eq_self,E_const] using
    E_replace p i (p i) (fun x => f (x i))

def hybrid (p r : ∀ i, Law (κ i)) (s : Finset ι) (i : ι) : Law (κ i) :=
  if i ∈ s then p i else r i

omit [Fintype ι] in
theorem hybrid_insert (p r : ∀ i, Law (κ i)) (s : Finset ι) (i : ι) :
    hybrid p r (insert i s) = update (hybrid p r s) i (p i) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [hybrid]
  · simp [hybrid,e]

theorem hybrid_compare (p r : ∀ i, Law (κ i)) (s : Finset ι) (f : (∀ i, κ i) → ℝ)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i ∈ s, ∀ x, (p i).E (fun a => f (update x i a)) ≤
      c i * (r i).E (fun a => f (update x i a))) :
    (product (hybrid p r s)).E f ≤ (∏ i ∈ s, c i) * (product r).E f := by
  induction s using Finset.induction_on with
  | empty =>
    simp [show hybrid p r ∅ = r by funext; simp [hybrid]]
  | @insert i s hi ih =>
    rw [hybrid_insert, E_replace, prod_insert hi,mul_assoc]
    let g := hybrid p r s
    have hu : update g i (r i) = g := by
      have he : g i = r i := by simp [g,hybrid,hi]
      rw [← he,update_eq_self]
    calc
      _ ≤ (product g).E (fun x => c i * (r i).E (fun a => f (update x i a))) :=
        (product g).E_mono (h i (mem_insert_self _ _))
      _ = c i * (product g).E f := by
        rw [E_mul,← E_replace,hu]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih (fun j hj => h j (mem_insert_of_mem hj))) (hc i)

theorem coordinate_compare (p r : ∀ i, Law (κ i)) (f : (∀ i, κ i) → ℝ)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i x, (p i).E (fun a => f (update x i a)) ≤
      c i * (r i).E (fun a => f (update x i a))) :
    (product p).E f ≤ (∏ i, c i) * (product r).E f := by
  have he : hybrid p r univ = p := by funext; simp [hybrid]
  simpa only [he] using hybrid_compare p r univ f c hc (fun i _ => h i)

theorem coordinate_query (p r : ∀ i, Law (κ i)) {s : Finset ι} {f : (∀ i, κ i) → ℝ}
    (hr : Reads s f) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (h : ∀ i ∈ s, ∀ x, (p i).E (fun a => f (update x i a)) ≤
      c i * (r i).E (fun a => f (update x i a))) :
    (product p).E f ≤ (∏ i ∈ s, c i) * (product r).E f := by
  let c' (i : ι) := if i ∈ s then c i else 1
  have cn : ∀ i, 0 ≤ c' i := by
    intro i
    by_cases hi : i ∈ s <;> simp [c',hi,hc]
  have he : ∏ i, c' i = ∏ i ∈ s, c i := by
    rw [← prod_subset (subset_univ s) (fun j _ hn => show c' j = 1 by simp [c',hn])]
    exact prod_congr rfl fun j hj => by simp [c',hj]
  rw [← he]
  apply coordinate_compare _ _ _ _ cn
  intro i x
  by_cases hi : i ∈ s
  · simpa [c',hi] using h i hi x
  · have eq : (fun a => f (update x i a)) = (fun _ : κ i => f x) := by
      funext a
      exact hr _ _ fun j hj => update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
    rw [eq,E_const,E_const]
    simp [c',hi]

end
end Erdos1183.Law
