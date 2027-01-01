import Ising.Shared.Criticality.InfraredBounds.Bound

/-!
# Infrared bound, stage IR-H: from the flow bound to block averages on the torus

`infra_block_avg_le`: if a flow `g` on the torus `(ℤ/L)³` has divergence `1_B/|B| - 1/L³` and
the susceptibility of the torus is at most `K`, then the average over `B × B` of the torus
two-point function is at most `E(g)/β + 2K/L³`.

Also: linearity and positivity of a graph Gibbs state in the observable
(`infra_graphGibbs_add`, `infra_graphGibbs_const_mul`, `infra_graphGibbs_sum`,
`infra_graphGibbs_nonneg`, `infra_graphGibbs_sum_mul_sum`).
-/

namespace Ising3D

noncomputable section

section Linear

variable {V : Type*} [DecidableEq V]

/-- A graph Gibbs state is additive in the observable. -/
theorem infra_graphGibbs_add (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (A B : Finset V → ℝ) :
    graphGibbs Vs E J (fun S ↦ A S + B S) = graphGibbs Vs E J A + graphGibbs Vs E J B := by
  unfold graphGibbs
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ add_mul _ _ _

/-- A graph Gibbs state is homogeneous in the observable. -/
theorem infra_graphGibbs_const_mul (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (c : ℝ) (A : Finset V → ℝ) :
    graphGibbs Vs E J (fun S ↦ c * A S) = c * graphGibbs Vs E J A := by
  unfold graphGibbs
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ mul_assoc _ _ _

/-- A graph Gibbs state commutes with finite sums of observables. -/
theorem infra_graphGibbs_sum {ι : Type*} (s : Finset ι) (Vs : Finset V) (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (A : ι → Finset V → ℝ) :
    graphGibbs Vs E J (fun S ↦ ∑ i ∈ s, A i S) = ∑ i ∈ s, graphGibbs Vs E J (A i) := by
  unfold graphGibbs
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_mul _ _ _

/-- A graph Gibbs state is nonnegative on nonnegative observables. -/
theorem infra_graphGibbs_nonneg (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (A : Finset V → ℝ) (hA : ∀ S, 0 ≤ A S) : 0 ≤ graphGibbs Vs E J A :=
  div_nonneg (Finset.sum_nonneg fun S _ ↦ mul_nonneg (hA S) (Real.exp_pos _).le)
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- The expectation of a product of two sums of spins is the double sum of the two-point
functions. -/
theorem infra_graphGibbs_sum_mul_sum (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (s t : Finset V) :
    graphGibbs Vs E J (fun S ↦ (∑ x ∈ s, spin S x) * ∑ y ∈ t, spin S y) =
      ∑ x ∈ s, ∑ y ∈ t, graphGibbs Vs E J (fun S ↦ spin S x * spin S y) := by
  have h : (fun S : Finset V ↦ (∑ x ∈ s, spin S x) * ∑ y ∈ t, spin S y) =
      fun S ↦ ∑ x ∈ s, ∑ y ∈ t, spin S x * spin S y := by
    funext S
    rw [Finset.sum_mul_sum]
  rw [h, infra_graphGibbs_sum s Vs E J fun x S ↦ ∑ y ∈ t, spin S x * spin S y]
  exact Finset.sum_congr rfl fun x _ ↦
    infra_graphGibbs_sum t Vs E J fun y S ↦ spin S x * spin S y

end Linear

/-- **Block averages on the torus** (IR-H). Let `L` be even, `L ≥ 3`, `β > 0`, `B` a nonempty
set of sites of the torus `(ℤ/L)³` and `g` a flow with `div g = 1_B/|B| - 1/L³`. If
`Σ_z ⟨σ_y σ_z⟩ ≤ K` for every `y`, then
`|B|⁻² Σ_{p,q ∈ B} ⟨σ_p σ_q⟩ ≤ E(g)/β + 2K/L³`.

Proof: with `w = div g`, `M_B = Σ_{x ∈ B} σ_x`, `M = Σ_x σ_x`,
`⟨(Σ_x σ_x w_x)²⟩ = |B|⁻² ⟨M_B²⟩ - 2 |B|⁻¹ L⁻³ ⟨M_B M⟩ + L⁻⁶ ⟨M²⟩ ≥ |B|⁻² ⟨M_B²⟩ - 2K/L³`,
and the left side is at most `E(g)/β` by `infra_flow_bound`. -/
theorem infra_block_avg_le (L : ℕ) [NeZero L] (hL : 2 ∣ L) (h3 : 3 ≤ L) {β : ℝ} (hβ : 0 < β)
    (B : Finset (InfraSite L)) (hB : B.Nonempty) (g : InfraSite L → Fin 3 → ℝ)
    (hg : ∀ x, infraDiv g x = (if x ∈ B then 1 / (B.card : ℝ) else 0) - 1 / (L : ℝ) ^ 3)
    (K : ℝ) (hK : ∀ y, ∑ z, infraGibbs L β (fun S ↦ spin S y * spin S z) ≤ K) :
    (∑ p ∈ B, ∑ q ∈ B, infraGibbs L β (fun S ↦ spin S p * spin S q)) / (B.card : ℝ) ^ 2 ≤
      infraEnergy g / β + 2 * K / (L : ℝ) ^ 3 := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.2 hB.card_pos
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have := NeZero.pos L
    positivity
  -- the two magnetisations
  set MB : Finset (InfraSite L) → ℝ := fun S ↦ ∑ x ∈ B, spin S x with hMB
  set M : Finset (InfraSite L) → ℝ := fun S ↦ ∑ x, spin S x with hM
  have hlin : ∀ S : Finset (InfraSite L), ∑ x, spin S x * infraDiv g x =
      1 / (B.card : ℝ) * MB S - 1 / (L : ℝ) ^ 3 * M S := by
    intro S
    have h1 : ∀ x : InfraSite L, spin S x * infraDiv g x =
        (if x ∈ B then 1 / (B.card : ℝ) * spin S x else 0) - 1 / (L : ℝ) ^ 3 * spin S x := by
      intro x
      rw [hg x]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, ← Finset.mul_sum, ← Finset.mul_sum]
  -- the flow bound, expanded
  have hfb := infra_flow_bound L hL h3 hβ g
  have hobs : (fun S : Finset (InfraSite L) ↦ (∑ x, spin S x * infraDiv g x) ^ 2) =
      fun S ↦ (1 / (B.card : ℝ)) ^ 2 * (MB S * MB S) +
        -(2 * (1 / (B.card : ℝ)) * (1 / (L : ℝ) ^ 3)) * (MB S * M S) +
        (1 / (L : ℝ) ^ 3) ^ 2 * (M S * M S) := by
    funext S
    rw [hlin S]
    ring
  rw [hobs, infraGibbs,
    infra_graphGibbs_add _ _ _ (fun S ↦ (1 / (B.card : ℝ)) ^ 2 * (MB S * MB S) +
      -(2 * (1 / (B.card : ℝ)) * (1 / (L : ℝ) ^ 3)) * (MB S * M S))
      (fun S ↦ (1 / (L : ℝ) ^ 3) ^ 2 * (M S * M S)),
    infra_graphGibbs_add _ _ _ (fun S ↦ (1 / (B.card : ℝ)) ^ 2 * (MB S * MB S))
      (fun S ↦ -(2 * (1 / (B.card : ℝ)) * (1 / (L : ℝ) ^ 3)) * (MB S * M S)),
    infra_graphGibbs_const_mul, infra_graphGibbs_const_mul, infra_graphGibbs_const_mul] at hfb
  -- the three expectations
  have hP : graphGibbs Finset.univ (infraEdges L) (fun _ ↦ β) (fun S ↦ MB S * MB S) =
      ∑ p ∈ B, ∑ q ∈ B, infraGibbs L β (fun S ↦ spin S p * spin S q) :=
    infra_graphGibbs_sum_mul_sum _ _ _ B B
  have hQ : graphGibbs Finset.univ (infraEdges L) (fun _ ↦ β) (fun S ↦ MB S * M S) ≤
      (B.card : ℝ) * K := by
    have h : graphGibbs Finset.univ (infraEdges L) (fun _ ↦ β) (fun S ↦ MB S * M S) =
        ∑ p ∈ B, ∑ q, infraGibbs L β (fun S ↦ spin S p * spin S q) :=
      infra_graphGibbs_sum_mul_sum _ _ _ B Finset.univ
    rw [h]
    calc ∑ p ∈ B, ∑ q, infraGibbs L β (fun S ↦ spin S p * spin S q)
        ≤ ∑ _p ∈ B, K := Finset.sum_le_sum fun p _ ↦ hK p
      _ = (B.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
  have hR : 0 ≤ graphGibbs Finset.univ (infraEdges L) (fun _ ↦ β) (fun S ↦ M S * M S) :=
    infra_graphGibbs_nonneg _ _ _ _ fun S ↦ mul_self_nonneg _
  rw [hP] at hfb
  set P : ℝ := ∑ p ∈ B, ∑ q ∈ B, infraGibbs L β (fun S ↦ spin S p * spin S q) with hPdef
  set Qm : ℝ := graphGibbs Finset.univ (infraEdges L) (fun _ ↦ β) (fun S ↦ MB S * M S)
  set R : ℝ := graphGibbs Finset.univ (infraEdges L) (fun _ ↦ β) (fun S ↦ M S * M S)
  -- arithmetic
  have h1 : (1 / (B.card : ℝ)) ^ 2 * P +
      -(2 * (1 / (B.card : ℝ)) * (1 / (L : ℝ) ^ 3)) * Qm + (1 / (L : ℝ) ^ 3) ^ 2 * R ≤
      infraEnergy g / β := by
    rw [le_div_iff₀' hβ]
    exact hfb
  have h2 : 2 * (1 / (B.card : ℝ)) * (1 / (L : ℝ) ^ 3) * Qm ≤
      2 * (1 / (B.card : ℝ)) * (1 / (L : ℝ) ^ 3) * ((B.card : ℝ) * K) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have h3' : 2 * (1 / (B.card : ℝ)) * (1 / (L : ℝ) ^ 3) * ((B.card : ℝ) * K) =
      2 * K / (L : ℝ) ^ 3 := by
    field_simp
  have h4 : 0 ≤ (1 / (L : ℝ) ^ 3) ^ 2 * R := mul_nonneg (sq_nonneg _) hR
  have h5 : P / (B.card : ℝ) ^ 2 = (1 / (B.card : ℝ)) ^ 2 * P := by
    field_simp
  rw [h5]
  linarith

end

end Ising3D
