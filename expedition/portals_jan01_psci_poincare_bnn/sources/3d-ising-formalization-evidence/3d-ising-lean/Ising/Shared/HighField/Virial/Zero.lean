import Ising.Shared.HighField.Virial.Local

/-!
# The scalar block equation at zero coupling (control of stage K7)

At `K = 0` one has `β = 1`, so the Mayer bond is `-1` on coincidences and `0` otherwise: a
connected labelled graph has nonzero weight only if all positions coincide with the root, and
the rooted block sums no longer depend on the host graph.  Hence `I_0 ≡ 0`; moreover
`D_0 = 1`, `A_0 = 1 - ρ`, `g_0 = log(1 - ρ)`, and the scalar equation reads `ρ = z (1 - ρ)`,
solved by `ρ = z/(1 + z)` (so `F_0 = log(1 + z)`, the library's `hfScalar_zero_coupling`).
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- At `β = 1` the Mayer bond is `-1` on coincidences and `0` otherwise, whatever the host
graph. -/
theorem blockEq_zero_mayerF_one {V : Type*} (G : SimpleGraph V) (x y : V) :
    blockRed_mayerF G 1 x y = if x = y then -1 else 0 := by
  unfold blockRed_mayerF
  simp only [sub_self, ite_self]

/-- At `β = 1`, positions of nonzero weight coincide along every walk of the labelled graph. -/
theorem blockEq_zero_walk {V : Type*} (G : SimpleGraph V) {n : ℕ} {H : SimpleGraph (Fin n)}
    {x : Fin n → V} (hw : blockRed_weight G 1 H x ≠ 0) {i j : Fin n} (p : H.Walk i j) :
    x i = x j := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    have h1 := blockEq_local_mayerF_ne_zero G 1 hw h
    rw [blockEq_zero_mayerF_one] at h1
    have h2 : x u = x v := by
      by_contra hc
      exact h1 (by simp only [hc, ↓reduceIte])
    exact h2.trans ih

/-- At `β = 1` the weight of coincident positions is `(-1)^{|E(H)|}`, written as the product
over the pairs `i < j`; it does not involve the host graph. -/
theorem blockEq_zero_weight_const {V : Type*} (G : SimpleGraph V) (o : V) {n : ℕ}
    (H : SimpleGraph (Fin n)) :
    blockRed_weight G 1 H (fun _ ↦ o) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j ∧ H.Adj i j then (-1 : ℝ) else 1 := by
  unfold blockRed_weight
  simp only [blockEq_zero_mayerF_one, ↓reduceIte]

/-- A rooted position vector all of whose entries equal the root is constant. -/
theorem blockEq_zero_cons_const {V : Type*} (o : V) (m : ℕ) :
    (Fin.cons o (fun _ : Fin m ↦ o) : Fin (m + 1) → V) = fun _ ↦ o := by
  funext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp
  · simp

/-- At `β = 1` the rooted block sum reduces to the single term with all positions at the root:
`S_{m+1,G} = Σ_{H ∈ D_{m+1}} (-1)^{|E(H)|}`, a number that does not involve the host graph. -/
theorem blockEq_zero_blockSum_eq {V : Type*} (G : SimpleGraph V) (o : V) (m : ℕ) :
    blockRed_blockSum G o 1 m = ∑ H ∈ blockRed_blocks (m + 1),
      ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), if i < j ∧ H.Adj i j then (-1 : ℝ) else 1 := by
  unfold blockRed_blockSum
  rw [tsum_eq_single (fun _ : Fin m ↦ o)]
  · refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [blockEq_zero_cons_const]
    exact blockEq_zero_weight_const G o H
  · intro y hy
    refine Finset.sum_eq_zero fun H hH ↦ ?_
    by_contra hw
    apply hy
    funext i
    obtain ⟨p⟩ := (Finset.mem_filter.1 hH).2.1 i.succ 0
    have h := blockEq_zero_walk G hw p
    simpa only [Fin.cons_succ, Fin.cons_zero] using h

/-- At `β = 1` the rooted block sums do not depend on the host graph. -/
theorem blockEq_blockSum_beta_one {V V' : Type*} (G : SimpleGraph V) (o : V)
    (G' : SimpleGraph V') (o' : V') (m : ℕ) :
    blockRed_blockSum G o 1 m = blockRed_blockSum G' o' 1 m := by
  rw [blockEq_zero_blockSum_eq, blockEq_zero_blockSum_eq]

/-- **Claim 4 (`K = 0`).** `I_0 ≡ 0`, `g_0 = log(1 - ρ)`, and `ρ = z/(1+z)` solves the equation
(so `F_0 = log(1 + z)`, the library's `hfScalar_zero_coupling`). -/
theorem blockRed_zero_coupling :
    (∀ m, blockRed_kernelCoeff 0 m = 0) ∧
      (∀ ρ : ℂ, ‖ρ‖ < 1 / 32 → blockRed_g 0 ρ = Complex.log (1 - ρ)) ∧
      ∀ z : ℂ, ‖z‖ < 1 / 64 → blockRed_DensityEq 0 z (z / (1 + z)) := by
  have hβ : blockRed_beta 0 = 1 := by simp [blockRed_beta]
  have hact : blockRed_act 0 = 1 := by simp [blockRed_act]
  have hk : ∀ m, blockRed_kernelCoeff 0 m = 0 := by
    intro m
    unfold blockRed_kernelCoeff blockRed_SZ blockRed_ST
    rw [hβ, blockEq_blockSum_beta_one blockRed_cubicGraph 0 blockRed_treeGraph 1 m, sub_self,
      zero_div]
  have hD : ∀ ρ : ℂ, blockRed_D 0 ρ = 1 := by
    intro ρ
    unfold blockRed_D
    rw [hβ]
    simp
  have hA : ∀ ρ : ℂ, blockRed_A 0 ρ = 1 - ρ := by
    intro ρ
    unfold blockRed_A
    rw [hD]
    ring
  refine ⟨hk, fun ρ _ ↦ ?_, fun z hz ↦ ?_⟩
  · unfold blockRed_g
    rw [hA]
    ring
  · have hker : blockRed_kernel 0 (z / (1 + z)) = 0 := by
      unfold blockRed_kernel
      simp [hk]
    have hz1 : (1 : ℂ) + z ≠ 0 := by
      intro h
      have hz' : z = -1 := by linear_combination h
      rw [hz'] at hz
      norm_num at hz
    have h1 : (1 : ℂ) - z / (1 + z) = 1 / (1 + z) := by
      field_simp
      ring
    unfold blockRed_DensityEq
    rw [hker, hA, hact, Complex.exp_zero, h1, Complex.ofReal_one]
    field_simp

end

end Ising3D
