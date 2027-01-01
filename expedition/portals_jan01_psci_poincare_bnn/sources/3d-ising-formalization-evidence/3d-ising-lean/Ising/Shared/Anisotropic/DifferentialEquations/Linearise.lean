import Ising.Shared.Anisotropic.DifferentialEquations.Layers
import Ising.Shared.Anisotropic.DifferentialEquations.Taylor
import Ising.Shared.Anisotropic.DifferentialEquations.RegSeries

/-!
# Linearisation of an algebraic differential equation along the `u`-layers

Let `G(q, u) = Σ_n G_n(q) uⁿ` satisfy `P(jet G) = 0`, where `jet G = (δ^a ∂_q^b G)_{a,b}` and
`P` is a polynomial in the jet variables `y_{ab}` with coefficients in a ring `K` of two-variable
series (for C23: `K = ℂ[q, u]`). Write `D_i = (∂P/∂y_i)(jet G)` for the *separant series*
(`i = (a, b)`), and suppose that all layers of all `D_i` below `Λ` vanish; put `d_i = (D_i)_Λ`.
Then for every `n > Λ`, comparing the coefficients of `u^{n+Λ}` in the first-order Taylor
expansion of `P` around the jet of the truncation `G_{<n}`:

`Σ_{i=(a,b)} d_i * n^a * G_n^{(b)} = - (P(jet G_{<n}))_{n+Λ}`      (`linearised_relation`).

The right-hand side only involves the layers `G_m`, `m < n`, and the layers of the coefficients:
it lies in every differential subring of `ℂ⟦q⟧` containing them (`linearised_relation_mem`, by
`uLayer_aeval_jetFamily_mem`).

Part of the scaffold for statement C23 of `Challenge_full.lean`; see `ADETransverse.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The family of jets `(a, b) ↦ δ^a ∂_q^b G` of a two-variable series. -/
def jetFamily (G : MvPowerSeries (Fin 2) ℂ) (ab : ℕ × ℕ) : MvPowerSeries (Fin 2) ℂ :=
  mixedJet G ab.1 ab.2

/-- `SatisfiesADE₂` in terms of `jetFamily`. -/
theorem satisfiesADE₂_iff_jetFamily (G : MvPowerSeries (Fin 2) ℂ) :
    SatisfiesADE₂ G ↔ ∃ P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧
      MvPolynomial.aeval (jetFamily G) P = 0 :=
  Iff.rfl

/-- The layers of a polynomial in `q, u` lie in every differential subring of `ℂ⟦q⟧`. -/
theorem uLayer_algebraMap_mem {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮)
    (c : MvPolynomial (Fin 2) ℂ) (m : ℕ) :
    uLayer m (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ) c) ∈ 𝒮 := by
  obtain ⟨p, hp⟩ := uLayer_algebraMap_polynomial m c
  rw [hp]
  exact h𝒮.1 p

/-- A differential subring of `ℂ⟦q⟧` is closed under the iterated derivatives `S ↦ S^{(b)}`. -/
theorem iterDeriv_mem_isDiffSubring {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮) (b : ℕ)
    {S : ℂ⟦X⟧} (hS : S ∈ 𝒮) : iterDeriv b S ∈ 𝒮 := by
  induction b with
  | zero => exact hS
  | succ b ih =>
    rw [iterDeriv, Function.iterate_succ_apply']
    exact h𝒮.2 _ ih

variable {K : Type*} [CommRing K] [Algebra K (MvPowerSeries (Fin 2) ℂ)]

/-- The separant series `D_i = (∂P/∂y_i)(jet G)` of a differential polynomial `P` at `G`. -/
def separantSeries (P : MvPolynomial (ℕ × ℕ) K) (G : MvPowerSeries (Fin 2) ℂ) (i : ℕ × ℕ) :
    MvPowerSeries (Fin 2) ℂ :=
  MvPolynomial.aeval (jetFamily G) (MvPolynomial.pderiv i P)

/-- The separant series of a variable that does not occur in `P` is `0`. -/
theorem separantSeries_eq_zero_of_notMem_vars {P : MvPolynomial (ℕ × ℕ) K}
    (G : MvPowerSeries (Fin 2) ℂ) {i : ℕ × ℕ} (hi : i ∉ P.vars) : separantSeries P G i = 0 := by
  rw [separantSeries, MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero]

/-- **Differential polynomials preserve the layer filtration.** Let `𝒮` be a differential
subring of `ℂ⟦q⟧` and `K` a coefficient ring all of whose elements have their layers of index
`≤ N` in `𝒮`. If the layers `G_m`, `m ≤ N`, of `G` lie in `𝒮`, then so do the layers of index
`≤ N` of `Q(jet G)`, for every polynomial `Q` in the jet variables with coefficients in `K`: the
`k`-th layer of `Q(jet G)` is a polynomial in the `G_m^{(b)}`, `m ≤ k`, and the layers of index
`≤ k` of the coefficients. -/
theorem uLayer_aeval_jetFamily_mem {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮) (N : ℕ)
    (hK : ∀ c : K, ∀ m ≤ N, uLayer m (algebraMap K (MvPowerSeries (Fin 2) ℂ) c) ∈ 𝒮)
    (G : MvPowerSeries (Fin 2) ℂ) (hG : ∀ m ≤ N, uLayer m G ∈ 𝒮)
    (Q : MvPolynomial (ℕ × ℕ) K) (k : ℕ) (hk : k ≤ N) :
    uLayer k (MvPolynomial.aeval (jetFamily G) Q) ∈ 𝒮 := by
  revert k
  induction Q using MvPolynomial.induction_on with
  | C c =>
    intro k hk
    rw [MvPolynomial.aeval_C]
    exact hK c k hk
  | add p q hp hq =>
    intro k hk
    rw [map_add, map_add]
    exact 𝒮.add_mem (hp k hk) (hq k hk)
  | mul_X p i hp =>
    intro k hk
    rw [map_mul, MvPolynomial.aeval_X, uLayer_mul]
    refine 𝒮.sum_mem fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine 𝒮.mul_mem (hp x.1 (by omega)) ?_
    rw [jetFamily, uLayer_mixedJet]
    exact 𝒮.mul_mem (𝒮.pow_mem (natCast_mem 𝒮 _) _)
      (iterDeriv_mem_isDiffSubring h𝒮 i.2 (hG x.2 (by omega)))

/-- **The linearised relation.** Let `P(jet G) = 0` and suppose that all layers below `Λ` of all
separant series `D_i = (∂P/∂y_i)(jet G)` vanish. Then for every `n > Λ`

`Σ_{i = (a, b)} (D_i)_Λ * (n^a * G_n^{(b)}) = - (P(jet G_{<n}))_{n + Λ}`,

where `G_{<n} = uTrunc n G`. (First-order Taylor expansion of `P` at the jet of `G_{<n}`, with
increment the jet of `G - G_{<n} ∈ (uⁿ)`; the second-order terms lie in `(u^{2n})` and
`2n > n + Λ`; `(∂P/∂y_i)(jet G_{<n}) ≡ D_i` modulo `uⁿ` and `Λ < n`.) -/
theorem linearised_relation (P : MvPolynomial (ℕ × ℕ) K) (G : MvPowerSeries (Fin 2) ℂ)
    (hP : MvPolynomial.aeval (jetFamily G) P = 0) (Λ n : ℕ) (hΛn : Λ < n)
    (hΛ : ∀ i, ∀ k < Λ, uLayer k (separantSeries P G i) = 0) :
    ∑ i ∈ P.vars, uLayer Λ (separantSeries P G i) *
        ((n : ℂ⟦X⟧) ^ i.1 * iterDeriv i.2 (uLayer n G)) =
      -uLayer (n + Λ) (MvPolynomial.aeval (jetFamily (uTrunc n G)) P) := by
  have hYZ : jetFamily G = jetFamily (uTrunc n G) + jetFamily (G - uTrunc n G) := by
    funext i
    rw [Pi.add_apply, jetFamily, jetFamily, jetFamily, ← mixedJet_add, add_sub_cancel]
  have hZ : ∀ i, jetFamily (G - uTrunc n G) i ∈ uIdeal n := fun i ↦
    mixedJet_sub_uTrunc_mem_uIdeal G n i.1 i.2
  have hcongr : ∀ i, ∀ k < n,
      uLayer k (MvPolynomial.aeval (jetFamily (uTrunc n G)) (MvPolynomial.pderiv i P)) =
        uLayer k (separantSeries P G i) := by
    intro i k hk
    have h := mvPolynomial_aeval_add_sub_aeval_mem (uIdeal n : Ideal (MvPowerSeries (Fin 2) ℂ))
      (jetFamily (uTrunc n G)) (jetFamily (G - uTrunc n G)) hZ (MvPolynomial.pderiv i P)
    rw [← hYZ, mem_uIdeal_iff] at h
    have h' := h k hk
    rw [map_sub, sub_eq_zero] at h'
    exact h'.symm
  have hterm : ∀ i ∈ P.vars,
      uLayer (n + Λ) (MvPolynomial.aeval (jetFamily (uTrunc n G)) (MvPolynomial.pderiv i P) *
        jetFamily (G - uTrunc n G) i) =
      uLayer Λ (separantSeries P G i) * ((n : ℂ⟦X⟧) ^ i.1 * iterDeriv i.2 (uLayer n G)) := by
    intro i _
    rw [uLayer_mul_of_mem_uIdeal (hZ i) fun k hk ↦ by
      rw [hcongr i k (hk.trans hΛn)]
      exact hΛ i k hk, hcongr i Λ hΛn, jetFamily, uLayer_mixedJet_sub_uTrunc]
  have hT := mvPolynomial_aeval_add_sub_linear_mem_sq (uIdeal n : Ideal (MvPowerSeries (Fin 2) ℂ))
    (jetFamily (uTrunc n G)) (jetFamily (G - uTrunc n G)) hZ P P.vars subset_rfl
  rw [← hYZ, hP, uIdeal_sq, mem_uIdeal_iff] at hT
  have hT' := hT (n + Λ) (by omega)
  rw [map_sub, map_sub, map_zero, map_sum, Finset.sum_congr rfl hterm] at hT'
  linear_combination -hT'

/-- The left-hand side of the linearised relation lies in every differential subring of `ℂ⟦q⟧`
that contains the layers `G_m`, `m < n`, and the layers of the coefficients. -/
theorem linearised_relation_mem {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮)
    (hK : ∀ (c : K) (m : ℕ), uLayer m (algebraMap K (MvPowerSeries (Fin 2) ℂ) c) ∈ 𝒮)
    (P : MvPolynomial (ℕ × ℕ) K) (G : MvPowerSeries (Fin 2) ℂ)
    (hP : MvPolynomial.aeval (jetFamily G) P = 0) (Λ n : ℕ) (hΛn : Λ < n)
    (hΛ : ∀ i, ∀ k < Λ, uLayer k (separantSeries P G i) = 0)
    (hG : ∀ m < n, uLayer m G ∈ 𝒮) :
    ∑ i ∈ P.vars, uLayer Λ (separantSeries P G i) *
        ((n : ℂ⟦X⟧) ^ i.1 * iterDeriv i.2 (uLayer n G)) ∈ 𝒮 := by
  rw [linearised_relation P G hP Λ n hΛn hΛ]
  refine Subring.neg_mem _ (uLayer_aeval_jetFamily_mem h𝒮 (n + Λ) (fun c m _ ↦ hK c m) _
    (fun m _ ↦ ?_) P _ le_rfl)
  rw [uLayer_uTrunc]
  split_ifs with hm
  · exact hG m hm
  · exact Subring.zero_mem _

end

end Ising3D
