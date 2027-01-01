import Ising.Shared.Theta.Series.Definitions

/-!
# Definitions for the quantitative auxiliary clauses of the combined manuscript

Objects for the clauses of Lemmas `lem:extract`, `lem:gauge` and `lem:diff` of
`ising_obstructions_combined.tex` left open by `CombIsoAux*.lean`.

**Universal inverse substitution** (proof of `lem:extract`). For a sequence `b` in a commutative
ring `K` put `R(v) = 1 + Σ_{j ≥ 1} b_j v^j = 1 + v R̃(v)` (`combI2_R`, `combI2_Rt`; `b_0` is not
used), `Q(v) = 1 + v⁷ (1 + v) R̃(v)⁸` (`combI2_Q`) and `T(v) = v Q(v)` (`combI2_T`); in
characteristic two `T = (1 + v) R⁸ - 1`, the normalised increment of `q₀ = x ψ⁸`. The
coefficients of the series `C` with `C(T(v)) R(v) = 1` are given by the triangular recursion
`C_n = [vⁿ] R⁻¹ - Σ_{k < n} C_k [v^{n-k}] Q^k` (`combI2_Cg`); with `b_j = B_j` the variables of
`F₂[B_1, B_2, …]` (`B_j` of weight `j`) this defines the universal polynomials `combI2_P n`.

**The coordinate `x`** (the manuscript's base coordinate of the theta tower). In
`Ω = F₂((x))` over `F₂(x)`: `Δ(q) = q Θ(q)⁸` (`combI2_Delta`, `= Σ_{n odd} q^{n²}` modulo two),
its compositional inverse `q₀ = combI2_q0`, `ψ = Θ(q₀)⁻¹ = E(q₀)⁻³` (`combI2_psi`), the
coordinate `x ∈ Ω` (`combI2_x`) and the cleared jets `B_j = x^j D^{[j]}ψ/ψ` (`combI2_B`). The theta
field of `lem:extract` is `K_d = thetaTowerField combI2_q0 n` (`d = 2ⁿ`).

**Integrality away from `x = 0`**: the ring `combI2_Rx` of Laurent series `f` with `x^k f`
integral over `F₂[x]` for some `k` (the integral closure of `F₂[x, x⁻¹]` in `Ω`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

section Universal

variable {K : Type*} [CommRing K]

/-- The tail `R̃(v) = Σ_{m ≥ 0} b_{m+1} v^m` of `R(v) = 1 + v R̃(v)`. -/
noncomputable def combI2_Rt (b : ℕ → K) : PowerSeries K := PowerSeries.mk fun m ↦ b (m + 1)

/-- `R(v) = 1 + Σ_{j ≥ 1} b_j v^j` (the value `b 0` is not used). -/
noncomputable def combI2_R (b : ℕ → K) : PowerSeries K := 1 + X * combI2_Rt b

/-- `Q(v) = 1 + v⁷ (1 + v) R̃(v)⁸`; in characteristic two `v Q(v) = (1 + v) R(v)⁸ - 1`. -/
noncomputable def combI2_Q (b : ℕ → K) : PowerSeries K :=
  1 + X ^ 7 * (1 + X) * combI2_Rt b ^ 8

/-- `T(v) = v Q(v)`, in characteristic two the normalised increment `(1 + v) R(v)⁸ - 1`. -/
noncomputable def combI2_T (b : ℕ → K) : PowerSeries K := X * combI2_Q b

/-- The coefficients of the series `C` with `C(T(v)) R(v) = 1`, by the triangular recursion
`C_n = [vⁿ] R⁻¹ - Σ_{k < n} C_k [v^{n-k}] Q^k` (`[vⁿ] T^k = [v^{n-k}] Q^k`, `[vⁿ] Tⁿ = 1`). -/
noncomputable def combI2_Cg (b : ℕ → K) (n : ℕ) : K :=
  coeff n (invOfUnit (combI2_R b) 1) -
    ∑ k : Fin n, combI2_Cg b k * coeff (n - k) (combI2_Q b ^ (k : ℕ))
termination_by n
decreasing_by exact k.2

end Universal

/-- The universal polynomials `C_n ∈ F₂[B_1, B_2, …]` of `lem:extract` (`MvPolynomial.X j` is
`B_j`, of weight `j`). -/
noncomputable def combI2_P (n : ℕ) : MvPolynomial ℕ (ZMod 2) :=
  combI2_Cg (fun j ↦ MvPolynomial.X j) n

/-- `Δ(q) = q Θ(q)⁸ = Σ_{n > 0 odd} q^{n²}` modulo two. -/
noncomputable def combI2_Delta : (ZMod 2)⟦X⟧ := X * thetaTowerJacobi ^ 8

/-- `q₀(x)`, the compositional inverse of `x = Δ(q)` (Mathlib's `substInvOfIsUnit`; the
alternative `X` is never used since `Δ'(0) = 1`). -/
noncomputable def combI2_q0 : (ZMod 2)⟦X⟧ :=
  if h : IsUnit (coeff 1 combI2_Delta) then combI2_Delta.substInvOfIsUnit h else X

/-- `ψ(x) = E(q₀(x))⁻³`, which is `Θ(q₀(x))⁻¹` modulo two. -/
noncomputable def combI2_psi : (ZMod 2)⟦X⟧ := (modTwoComp thetaTowerJacobi combI2_q0)⁻¹

/-- The coordinate `x` as a Laurent series (the image of the polynomial `X`). -/
noncomputable def combI2_x : Ω := algebraMap 𝔸 Ω Polynomial.X

/-- The cleared jets `B_j = x^j D^{[j]} ψ / ψ` of `lem:extract`. -/
noncomputable def combI2_B (j : ℕ) : Ω := combI2_x ^ j * modTwoJet combI2_psi j

/-- The ring of Laurent series `f` with `x^k f` integral over `F₂[x]` for some `k`: the integral
closure of `F₂[x, x⁻¹]` in `F₂((x))`. Membership of `f` and `f⁻¹` says that `f` has neither zeros
nor poles at the finite places away from `x = 0`. -/
noncomputable def combI2_Rx : Subring Ω where
  carrier := {f | ∃ k : ℕ, IsIntegral 𝔸 (combI2_x ^ k * f)}
  mul_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have e : combI2_x ^ (k + l) * (f * g) = (combI2_x ^ k * f) * (combI2_x ^ l * g) := by ring
    rw [e]
    exact hk.mul hl
  one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact isIntegral_one⟩
  add_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have hx : IsIntegral 𝔸 combI2_x := isIntegral_algebraMap
    have e : combI2_x ^ (k + l) * (f + g) =
        combI2_x ^ l * (combI2_x ^ k * f) + combI2_x ^ k * (combI2_x ^ l * g) := by ring
    rw [e]
    exact ((hx.pow l).mul hk).add ((hx.pow k).mul hl)
  zero_mem' := ⟨0, by rw [mul_zero]; exact isIntegral_zero⟩
  neg_mem' := by
    rintro f ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [mul_neg]
    exact hk.neg

end Ising3D
