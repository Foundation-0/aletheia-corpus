import Ising.Shared.Pressure.ZeroField.Endpoint

/-!
# The finite structural pressure selector: definitions (claim FINITE-STRUCTURAL-SELECTOR-v1)

Definitions of the module `fss_` (prefix of every declaration of the module). For `R ≥ 1` let
`Λ_R = [-(R-1), R-1]³` (`cube (R - 1)`), `Ω_R` its union with the nearest-neighbour collar
(`fss_omega`), and `E_R` the bonds with at least one end in `Λ_R` (`fss_bonds`). A feasible
witness at coupling `K` (`fss_feasible`) is a probability vector on the configurations of `Ω_R`
(minus sets `S ⊆ Ω_R`) with the local Ising balance at every interior site and equal bond means
along each coordinate direction. `L_R(K)` (`fss_L`) and `U_R(K)` (`fss_U`) are the infimum and
supremum of the energy `Σ_d E_P[σ₀ σ_{e_d}]` (`fss_obj`) over witnesses, and
`A_R(T) = log 2 + ∫₀ᵀ L_R` (`fss_A`), `B_R(T) = log 2 + ∫₀ᵀ U_R` (`fss_B`) are the envelopes.
`fss_freeMarginal` is the marginal on `Ω_R` of the free infinite-volume state, the physical
witness.

Repair relative to the upstream proof: the physical witness is the marginal of the free
infinite-volume state (translation invariant, `gibbsInf_image_add`), not a torus marginal; its
energy is `U(K) = zeroField_U K` at EVERY `K ≥ 0`, so `L_R ≤ U ≤ U_R` holds everywhere and the
envelope follows from the library's `ψ(T) = log 2 + ∫₀ᵀ U` without differentiability points.
Witnesses are required to vanish off the configurations of `Ω_R` (a canonical representative).
-/

open Filter Topology MeasureTheory

namespace Ising3D

noncomputable section

/-- The collared region `Ω_R = Λ_R ∪ (Λ_R ± e_d)`, `Λ_R = cube (R - 1)`. -/
def fss_omega (R : ℕ) : Finset Site :=
  cube (R - 1) ∪ Finset.univ.biUnion fun d : Fin 3 ↦
    (cube (R - 1)).image (· + unitVec d) ∪ (cube (R - 1)).image (· - unitVec d)

/-- The bonds `E_R`: bonds of `Ω_R` with at least one end in `Λ_R`. -/
def fss_bonds (R : ℕ) : Finset Bond :=
  (bonds (fss_omega R)).filter fun b ↦ b.1 ∈ cube (R - 1) ∨ b.1 + unitVec b.2 ∈ cube (R - 1)

/-- The bond mean `E_P[σ_x σ_{x + e_d}]` of a vector `P` on the configurations of `Ω_R`. -/
def fss_mean (R : ℕ) (P : Finset Site → ℝ) (b : Bond) : ℝ :=
  ∑ S ∈ (fss_omega R).powerset, P S * bondSpin b S

/-- The energy objective `e(P) = Σ_d E_P[σ₀ σ_{e_d}]`. -/
def fss_obj (R : ℕ) (P : Finset Site → ℝ) : ℝ := ∑ d : Fin 3, fss_mean R P (0, d)

/-- The feasible set `𝓕_R(K)`: probability vectors supported on the configurations of `Ω_R`,
with the local Ising balance at every interior site and homogeneous bond means. -/
def fss_feasible (R : ℕ) (K : ℝ) : Set (Finset Site → ℝ) :=
  {P | (∀ S, S ∉ (fss_omega R).powerset → P S = 0) ∧
    (∀ S ∈ (fss_omega R).powerset, 0 ≤ P S) ∧
    (∑ S ∈ (fss_omega R).powerset, P S = 1) ∧
    (∀ x ∈ cube (R - 1), ∀ S ∈ (fss_omega R).powerset,
      P (symmDiff S {x}) =
        Real.exp (-2 * K * spin S x *
          ∑ d : Fin 3, (spin S (x + unitVec d) + spin S (x - unitVec d))) * P S) ∧
    (∀ b ∈ fss_bonds R, fss_mean R P b = fss_mean R P (0, b.2))}

/-- `L_R(K)`, the minimal energy over feasible witnesses. -/
def fss_L (R : ℕ) (K : ℝ) : ℝ := sInf (fss_obj R '' fss_feasible R K)

/-- `U_R(K)`, the maximal energy over feasible witnesses. -/
def fss_U (R : ℕ) (K : ℝ) : ℝ := sSup (fss_obj R '' fss_feasible R K)

/-- The lower envelope `A_R(T) = log 2 + ∫₀ᵀ L_R`. -/
def fss_A (R : ℕ) (T : ℝ) : ℝ := Real.log 2 + ∫ K in (0 : ℝ)..T, fss_L R K

/-- The upper envelope `B_R(T) = log 2 + ∫₀ᵀ U_R`. -/
def fss_B (R : ℕ) (T : ℝ) : ℝ := Real.log 2 + ∫ K in (0 : ℝ)..T, fss_U R K

/-- The marginal on `Ω_R` of the free infinite-volume state: the limit over centred cubes of the
probability that the minus set meets `Ω_R` in `S`. -/
def fss_freeMarginal (R : ℕ) (K : ℝ) (S : Finset Site) : ℝ :=
  if S ⊆ fss_omega R then
    limUnder atTop fun n : ℕ ↦
      gibbs (cube n) (fun _ ↦ K) 0 (fun S' ↦ if S' ∩ fss_omega R = S then 1 else 0)
  else 0

/-- The collar Hamiltonian `H_R(S) = Σ_{b ∈ E_R} σ_b(S)`, the sum of the bond variables over
`E_R`. -/
def fss_ham (R : ℕ) (S : Finset Site) : ℝ := ∑ b ∈ fss_bonds R, bondSpin b S

end

end Ising3D
