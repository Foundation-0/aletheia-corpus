import Ising.Shared.Analyticity.Polymers.EncDefs
import Ising.Shared.Analyticity.Pressure.LimitPressure

/-!
# Stage G of the Ott route: block energies, local factors and polymer activities (definitions)

On the cube `Λ_N = ottBox_region L N`, the bond `{x, x + e_d}` is assigned to the coarse block
containing `x`.

* `ottExp_energy L N j σ`: the block energy `H_j(σ)`, the sum of `σ_x σ_{x + e_d}` over the bonds
  of `Λ_N` assigned to the block `j`. It depends on the spins of `B_{L+1}(v_j) ∩ Λ_N` only and
  `|H_j| ≤ 3 (2 L + 1)³`.
* `ottExp_factor L N z j σ = exp (z H_j(σ)) - 1`: the local factor `f_j`, so that
  `Z_Λ(β + z) / Z_Λ(β) = ⟨∏_j (1 + f_j)⟩_β`.
* `ottExp_activity β l S L K N M z γ`: the polymer activity
  `w_z(γ) = Σ_{A ⊆ γ} E[∏_{v ∈ A} f_v(s_T) · 1{C_A = γ}]`, the expectation being over the
  dynamics on `Λ_N` up to time `T = M K`. (The term `A = ∅` vanishes for `γ ≠ ∅`, because
  `C_∅ = ∅`.)
-/

namespace Ising3D

/-- The block energy `H_j(σ) = Σ σ_x σ_{x + e_d}` over the bonds `(x, d)` of `Λ_N` whose first
endpoint `x` lies in the coarse block `j`. -/
noncomputable def ottExp_energy (L N : ℕ) (j : Site) (σ : Finset Site) : ℝ :=
  ∑ b ∈ (bonds (ottBox_region L N)).filter (fun b ↦ ottBox_index L b.1 = j),
    spin σ b.1 * spin σ (b.1 + unitVec b.2)

/-- The local factor `f_j(σ) = exp (z H_j(σ)) - 1`. -/
noncomputable def ottExp_factor (L N : ℕ) (z : ℂ) (j : Site) (σ : Finset Site) : ℂ :=
  Complex.exp (z * (ottExp_energy L N j σ : ℂ)) - 1

/-- The polymer activity `w_z(γ) = Σ_{A ⊆ γ} E[∏_{v ∈ A} f_v(s_T) · 1{C_A = γ}]`. -/
noncomputable def ottExp_activity (β : ℝ) (l S L K N M : ℕ) (z : ℂ) (γ : Finset Site) : ℂ :=
  ∑ A ∈ γ.powerset, ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) fun ω ↦
    (∏ v ∈ A, ottExp_factor L N z v (ottEnc_final l S L K N M ω)) *
      if ottEnc_clusterAt l S L K N M ω A = γ then 1 else 0

end Ising3D
