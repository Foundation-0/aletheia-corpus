module

public import AbcConjecture.Foundations.Heights.AddedLabels.ThreeNodeFiber

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

variable {A : Arith} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev ft (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := rc ρ (fl A.toLeveledPartitionPartyModel l q l₁ l₂ v)

theorem dist_roundedFormLabel_le (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (ft A l q l₁ l₂ ρ v) (fl A.toLeveledPartitionPartyModel l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  dist_roundClip_formLabel_le _ hq h hρ v

theorem dist_threeNodeFiber_pairLabel {d : Degree A} {C : ℝ} (hA : d.HeightLaws C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (threeNodeFiber A (ft A l q l₁ l₂ ρ)) (pairLabel A.toLeveledPartitionPartyModel l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, hv⟩ := norm_sq_and_inner_node_labels A.toLeveledPartitionPartyModel l (by omega : 2 ≤ q) h
  set u := pairLabel A.toLeveledPartitionPartyModel l q l₁ l₂
  have up : HCone.nrm (threeNodeFiber A (ft A l q l₁ l₂ ρ)) ≤ HCone.nrm u + 3 * δ := by
    have := end_two hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (nrm_nonneg u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - HCone.nrm u * δ ≤ HCone.ip (ft A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := product_sub_product_le u (fl A.toLeveledPartitionPartyModel l q l₁ l₂ v) (ft A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((dist_roundedFormLabel_le (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (nrm_nonneg u)
    rw [HCone.coneInner_comm u, HCone.coneInner_comm u, (hv v).2, dist_comm] at h₁
    linarith
  have low := sum_inner_le_inner_threeNodeFiber (f := ft A l q l₁ l₂ ρ) (fun v => intLab_rc ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (nrm_nonneg u), dist_sq_eq]
  have := pow_le_pow_left₀ (nrm_nonneg _) up 2
  nlinarith [one 0, one 1, one 2]

theorem three_chain (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : threeNodeFiber A (fun v => y v ⊞₂ f v) = threeNodeFiber A y ⊞₂ threeNodeFiber A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v)) ≤ 1)
    (h₂ : dist (A.reduceFiltration P (threeNodeFiber A fun v => y v ⊞₂ f v)) (triP A P fun v => A.reduceFiltration P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.reduceFiltration P (threeNodeFiber A y ⊞₂ threeNodeFiber A f)) (A.reduceFiltration P (threeNodeFiber A y) ⊞₂ A.reduceFiltration P (threeNodeFiber A f)) ≤ 1)
    (h₄ : dist (A.reduceFiltration P (threeNodeFiber A y)) (triP A P fun v => A.reduceFiltration P (y v)) ≤ 1) :
    dist (triP A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (triP A P w ⊞₂ A.reduceFiltration P u) ≤
      2 * ∑ v, dist (A.reduceFiltration P (y v)) (w v) + (6 + 3 * δ + dist (threeNodeFiber A f) u) := by
  have red : ∀ x x', dist (A.reduceFiltration P x) (A.reduceFiltration P x') ≤ dist x x' := fun x x' => by
    simpa using (Arith.lipschitz_reduceFil P).dist_le_mul x x'
  have lip : ∀ z z', dist (triP A P z) (triP A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (hS_lip (A.res P).mass P N3_injective z z' _).1
  have lab : ∀ v, dist (A.reduceFiltration P (y v ⊞₂ f v)) (w v ⊞₂ A.reduceFiltration P (f' v)) ≤
      dist (A.reduceFiltration P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v)) (w v ⊞₂ A.reduceFiltration P (f' v))
    linarith [dist_box (A.reduceFiltration P (y v)) (A.reduceFiltration P (f v)) (w v) (A.reduceFiltration P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := lip (fun v => A.reduceFiltration P (y v ⊞₂ f v)) fun v => w v ⊞₂ A.reduceFiltration P (f' v)
  have s₂ := lip (fun v => A.reduceFiltration P (y v)) w
  have s₃ := dist_box (A.reduceFiltration P (threeNodeFiber A y)) (A.reduceFiltration P (threeNodeFiber A f)) (triP A P w) (A.reduceFiltration P u)
  have s₄ := dist_triangle (A.reduceFiltration P (threeNodeFiber A y)) (triP A P fun v => A.reduceFiltration P (y v)) (triP A P w)
  have s₅ := dist_triangle4 (triP A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (threeNodeFiber A y ⊞₂ threeNodeFiber A f))
    (A.reduceFiltration P (threeNodeFiber A y) ⊞₂ A.reduceFiltration P (threeNodeFiber A f)) (triP A P w ⊞₂ A.reduceFiltration P u)
  have s₆ := dist_triangle_left (triP A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (threeNodeFiber A y ⊞₂ threeNodeFiber A f))
    (triP A P fun v => A.reduceFiltration P (y v ⊞₂ f v))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [lab 0, lab 1, lab 2, red (threeNodeFiber A f) u]

end AbcFoundations.Heights
