import Ising.Shared.Isotropic.Extraction.Extract
import Ising.Shared.Isotropic.Extraction.Step

/-!
# Quantitative clauses of `lem:extract`, `lem:gauge` and `lem:diff` (locked statements)

Clauses of Lemmas `lem:extract`, `lem:gauge` and `lem:diff` of `ising_obstructions_combined.tex`
not covered by `CombIsoAux*.lean`. Objects: `CombIsoAux2Defs.lean`.

**`lem:extract`** (coordinate `x`, `K_d = thetaTowerField combI2_q0 n`, `d = 2ⁿ`):
* `combI2_C_universal`, `combI2_C_zero`, `combI2_C_weight`, `combI2_C_triangular`: the universal
  coefficients `C_j ∈ F₂[B_1, B_2, …]` of the inverse substitution (`C(T(v)) R(v) = 1`,
  `T = (1 + v) R⁸ - 1`) have weight `≤ 8j/7` and `C_j = B_j + (polynomial in B_1, …, B_{j-1})`;
* `combI2_extract_C`: the Lucas coefficients `C_j = ((q^j D^{[j]} Θ) ∘ q₀)/(Θ ∘ q₀)` of the theta
  tower are `C_j(B_1, …, B_j)` for the cleared jets `B_j = x^j D^{[j]} ψ / ψ`;
* `combI2_extract_theta`: every `u_{m,r}` is a polynomial in `B_1, …, B_{d-1}` of weight
  `≤ 8(d - 1)/7`;
* `combI2_extract_field`: `K_d = F₂(x)(A_0, …, A_{d-1})`, `A_j = D^{[j]} ψ / ψ` (`eq:extract`);
* `combI2_extract_integral`: every `B_j` is integral over `F₂[x]`.

**`lem:gauge`** (coordinate `x`): `combI2_gauge_identity` (`eq:Dgauge` with
`ψ^{λ_d} = E(q₀)^{μ_d}`), `combI2_theta_integral` (`u_{m,r}` integral over `F₂[x]`, `u_{m,r}⁻¹`
over `F₂[x, x⁻¹]`), `combI2_gauge_divisor` (`V_d ∈ K_d`, `V_d(0) = 1` and `V_d^{±1}` integral
over `F₂[x, x⁻¹]`: the divisor of `V_d` is supported above `x = 0, ∞`), and its base change to
`y` (`combI2_gauge_y`: `V_d(b)^{±1}`, `V_d(a)^{±1}` integral over `F₂[y, 1/(y(1+y))]`, the fibres
of `x = 0, ∞`).

**`lem:diff`** (coordinate `y`, `L_d = artTower_Ly n`): `combI2_diff_infty` (one place above
`y = ∞`, totally ramified), `combI2_diff_AS_y` (each step `L_{2d}/L_d` is Artin–Schreier with
parameter integral over `F₂[y, 1/(y(1+y))]`: no ramification at the finite places of `L_d` away from
`y = 0, 1`), `combI2_diff_split_zero`, `combI2_diff_split_one` (`d` distinct embeddings of `L_d`
into the completions `F₂((y))` at `y = 0` and at `y = 1`: complete splitting there), and in the
coordinate `x` the quadratic steps with unit derivative `combI2_diff_AS_x`.

Added after the locked list: `combI2_psi_spec` (`ψ = E(q₀)⁻³`), `combI2_diff_AS_x_step`
(`K_{2d} = K_d(w)` with `w² + w = a`, `a` integral over `F₂[x, x⁻¹]`, from the adjacent-index
identity), `combI2_diff_w_int` (the Artin–Schreier generator of `L_{2d}/L_d` is integral over
`F₂[y, 1/(y(1+y))]`) and `combI2_diff_int_basis` (the integral closure of `F₂[y, 1/(y(1+y))]` in
`L_{2d}` is `O_d ⊕ O_d w_n`: relative discriminant `1`, the algebraic form of "unramified").

Not formalised (no objects): the different exponent `δ_d ≤ (d² + d - 2)/2` of `K_d/F₂(x)` at
`x = ∞` and the place at infinity of `K_d` (the library's valuation and Hasse-offset machinery
`artTowerC3_*` exists only for the tower `L_d` in `y`, where `combI_level_sharp` gives the sharper
offset used downstream); the complete splitting of `x = 0` in `K_d` (needs `Gal(K_d/F₂(x))`, built
in the library only after base change); and the passage "Artin–Schreier parameter integral at a
place ⇒ the place is unramified" (Hasse's criterion), which needs places of function fields.

Proofs: `CombIsoAux2Weight.lean` (universal part), `CombIsoAux2Point.lean` (coordinate `x`,
integrality, gauge), `CombIsoAux2Extract.lean` (actual objects), `CombIsoAux2Diff.lean`,
`CombIsoAux2Step.lean` (finite places).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-! ## `lem:extract` -/

/-- **The universal inverse substitution.** With `R(v) = 1 + Σ_{j ≥ 1} B_j v^j` over
`F₂[B_1, B_2, …]`, the series `C = Σ_j C_j t^j` of the universal polynomials satisfies
`C(T(v)) R(v) = 1`, where `T(v) = (1 + v) R(v)⁸ - 1`. -/
theorem combI2_C_universal :
    (PowerSeries.mk combI2_P).subst (combI2_T fun j ↦ (MvPolynomial.X j :
        MvPolynomial ℕ (ZMod 2))) * combI2_R (fun j ↦ MvPolynomial.X j) = 1 ∧
      combI2_T (fun j ↦ (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) =
        (1 + X) * combI2_R (fun j ↦ MvPolynomial.X j) ^ 8 - 1 :=
  ⟨combI2_Cg_spec _, combI2_T_eq _ combI2_two_eq_zero⟩

/-- `C_0 = 1`. -/
theorem combI2_C_zero : combI2_P 0 = 1 := combI2_P_zero

/-- **Weight bound `wt(C_j) ≤ 8j/7`** (`eq:Cweight`), with `B_i` of weight `i`. -/
theorem combI2_C_weight (j : ℕ) :
    7 * (combI2_P j).weightedTotalDegree (fun i : ℕ ↦ i) ≤ 8 * j :=
  combI2_P_weight j

/-- **Triangularity** (`eq:Cweight`): `C_j = B_j + (a polynomial in B_1, …, B_{j-1})`. -/
theorem combI2_C_triangular (j : ℕ) (hj : 1 ≤ j) :
    combI2_P j - MvPolynomial.X j ∈ MvPolynomial.supported (ZMod 2) (Set.Ico 1 j) :=
  combI2_P_triangular hj

/-- The point `q₀`: `q₀(0) = 0` and `Δ(q₀(x)) = x`. -/
theorem combI2_q0_spec : constantCoeff combI2_q0 = 0 ∧ modTwoComp combI2_Delta combI2_q0 = X :=
  ⟨combI2_q0_spec_aux.1, combI2_q0_spec_aux.2.1⟩

/-- The function `ψ = Θ(q₀)⁻¹` of the definitions is the manuscript's `ψ = E(q₀)⁻³` (added). -/
theorem combI2_psi_spec : combI2_psi = (modTwoComp modTwoEta combI2_q0)⁻¹ ^ 3 := combI2_psi_eq

/-- **The Lucas coefficients are the universal polynomials in the cleared jets**:
`C_j = ((q^j D^{[j]} Θ) ∘ q₀)/(Θ ∘ q₀) = C_j(B_1, …, B_j)`. -/
theorem combI2_extract_C (j : ℕ) :
    modTwoJetsC thetaTowerJacobi combI2_q0 j = MvPolynomial.aeval combI2_B (combI2_P j) :=
  combI2_extract_C_aux j

/-- **`lem:extract`, weight clause.** Every theta element `u_{m,r}` of level `d = 2ⁿ` is a
polynomial in `B_1, …, B_{d-1}` of weight at most `8(d - 1)/7`. -/
theorem combI2_extract_theta (n r : ℕ) (hr : r ∈ thetaTowerOdd n) :
    ∃ P : MvPolynomial ℕ (ZMod 2), P ∈ MvPolynomial.supported (ZMod 2) (Set.Ico 1 (2 ^ n)) ∧
      7 * P.weightedTotalDegree (fun i : ℕ ↦ i) ≤ 8 * (2 ^ n - 1) ∧
      thetaTowerU combI2_q0 n (r : ℤ) = MvPolynomial.aeval combI2_B P :=
  combI2_extract_theta_aux n r hr

/-- **`eq:extract`**: `K_d = F₂(x)(A_0, …, A_{d-1})` with `A_j = D^{[j]} ψ / ψ`, `d = 2ⁿ`. -/
theorem combI2_extract_field (n : ℕ) :
    thetaTowerField combI2_q0 n =
      IntermediateField.adjoin 𝔽 (modTwoJet combI2_psi '' Set.Iio (2 ^ n)) :=
  combI2_extract_field_aux n

/-- **`lem:extract`, integrality clause**: every `B_j` is integral over `F₂[x]`. -/
theorem combI2_extract_integral (j : ℕ) : IsIntegral 𝔸 (combI2_B j) :=
  combI2_extract_integral_aux j

/-! ## `lem:gauge` -/

/-- **`eq:Dgauge` in the coordinate `x`**: `D(q₀)⁷ = E(q₀)^{μ_d} V_d W_d^{8d}` with the formal
unit `W_d = T_d(q₀)⁻¹`; here `E(q₀)^{μ_d} = ψ^{λ_d}` since `ψ = E(q₀)⁻³` and `μ_d = -3λ_d`. -/
theorem combI2_gauge_identity (n : ℕ) :
    modTwoComp modTwoD combI2_q0 ^ 7 =
      modTwoComp modTwoEta combI2_q0 ^ thetaTowerMu n * modTwoComp (thetaTowerV n) combI2_q0 *
        (modTwoComp (thetaTowerT n) combI2_q0)⁻¹ ^ (8 * 2 ^ n) :=
  combI2_gauge_identity_aux n

/-- **Integrality of the theta elements** (`prop:theta`, coordinate `x`): `u_{l,r}` is integral
over `F₂[x]`, and `u_{l,r}⁻¹` is integral over `F₂[x, x⁻¹]`. -/
theorem combI2_theta_integral (l : ℕ) {r : ℤ} (hr : Odd r) :
    IsIntegral 𝔸 (thetaTowerU combI2_q0 l r) ∧
      ∃ k : ℕ, IsIntegral 𝔸 (combI2_x ^ k * (thetaTowerU combI2_q0 l r)⁻¹) :=
  ⟨(combI2_U_int l hr).1, (combI2_U_int l hr).2.2⟩

/-- **`lem:gauge`, divisor clause** (coordinate `x`, `d = 2ⁿ`): `V_d = V_d(q₀) ∈ K_d`,
`V_d ∈ 1 + x F₂[[x]]`, and `V_d^{±1}` is integral over `F₂[x, x⁻¹]`: `V_d` has neither zeros nor
poles at the finite places away from `x = 0`. -/
theorem combI2_gauge_divisor (n : ℕ) :
    ((modTwoComp (thetaTowerV n) combI2_q0 : (ZMod 2)⟦X⟧) : Ω) ∈ thetaTowerField combI2_q0 n ∧
      constantCoeff (modTwoComp (thetaTowerV n) combI2_q0) = 1 ∧
      ∃ k : ℕ, IsIntegral 𝔸 (combI2_x ^ k * ((modTwoComp (thetaTowerV n) combI2_q0 :
          (ZMod 2)⟦X⟧) : Ω)) ∧
        IsIntegral 𝔸 (combI2_x ^ k * ((modTwoComp (thetaTowerV n) combI2_q0 :
          (ZMod 2)⟦X⟧) : Ω)⁻¹) := by
  refine ⟨combI2_V_mem n, ?_, combI2_Rx_common (combI2_V_Rx n).1 (combI2_V_Rx n).2⟩
  rw [modTwoGauge_comp_constantCoeff _ _ combI2_q0_spec_aux.1, modTwoGauge_V_constantCoeff]

/-- **`lem:gauge`, divisor clause after base change to `y`** (`x = b(y) = y(1+y)³` and
`x = a(y) = y³(1+y)`): `V_d(b)^{±1}` and `V_d(a)^{±1}` are integral over `F₂[y, 1/(y(1+y))]`
(`artTowerC4I_Good`), i.e. their divisors are supported above `y = 0, 1, ∞`. -/
theorem combI2_gauge_y (n : ℕ) :
    artTowerC4I_Good (((modTwoComp (thetaTowerV n) artTowerC4_s : (ZMod 2)⟦X⟧) : Ω)) ∧
      artTowerC4I_Good (((modTwoComp (thetaTowerV n) (artTowerC4_s ^ 3) : (ZMod 2)⟦X⟧) : Ω)) :=
  combI2_gauge_y_aux n

/-! ## `lem:diff` -/

/-- **The place at infinity of `L_d/F₂(y)`** (`d = 2ⁿ`): `V = -deg N_{L_d/F₂(y)}` is an
ultrametric valuation on `L_d` with value group `ℤ` and residue field `F₂`, and `V(y) = -d`; so
`y = ∞` has a unique place above it, totally ramified (`e = d`, `f = 1`). -/
theorem combI2_diff_infty (n : ℕ) :
    artTowerC3_Ultra (artTower_Ly n) ∧
      (∀ k : ℤ, ∃ c ∈ artTower_Ly n, c ≠ 0 ∧ artTowerC3_V (artTower_Ly n) c = k) ∧
      (∀ u ∈ artTower_Ly n, u ≠ 0 → artTowerC3_V (artTower_Ly n) u = 0 →
        u + 1 = 0 ∨ 0 < artTowerC3_V (artTower_Ly n) (u + 1)) ∧
      artTowerC3_V (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X) = -2 ^ n :=
  combI2_diff_infty_aux n

/-- **Unramified away from `y = 0, 1, ∞`, Artin–Schreier form.** `L_{2d} = L_d ⊕ L_d w` with
`w ∉ L_d` and `w² + w = A`, where `A` is integral over `F₂[y, 1/(y(1+y))]`; so (Hasse) every place
of `L_d` not above `y = 0, 1, ∞` is unramified in `L_{2d}`. -/
theorem combI2_diff_AS_y (n : ℕ) :
    artTowerC4I_w n ∈ artTower_Ly (n + 1) ∧ artTowerC4I_w n ∉ artTower_Ly n ∧
      (∀ x ∈ artTower_Ly (n + 1), ∃ a ∈ artTower_Ly n, ∃ b ∈ artTower_Ly n,
        x = a + b * artTowerC4I_w n) ∧
      artTowerC4I_w n ^ 2 + artTowerC4I_w n = artTowerC4I_A n ∧
      artTowerC4I_A n ∈ artTowerC4I_R :=
  combI2_diff_AS_y_aux n

/-- **Complete splitting at `y = 0`**: `L_d` has exactly `d = [L_d : F₂(y)]` embeddings over
`F₂(y)` into the completion `F₂((y))` at `y = 0`. -/
theorem combI2_diff_split_zero (n : ℕ) : Nat.card (artTower_Ly n →ₐ[𝔽] Ω) = 2 ^ n :=
  combI2_diff_split_zero_aux n

/-- **Complete splitting at `y = 1`**: there are `d` distinct ring homomorphisms from `L_d` to
`F₂((t))` extending `y ↦ 1 + t` on `F₂(y)` (`artTowerC4I_alpha`), indexed by the Galois group. -/
theorem combI2_diff_split_one (n : ℕ) :
    Nat.card (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) = 2 ^ n ∧
      ∃ f : (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) → (artTower_Ly n →+* Ω), Function.Injective f ∧
        ∀ σ (r : 𝔽), f σ (algebraMap 𝔽 (artTower_Ly n) r) = algebraMap 𝔽 Ω (artTowerC4I_alpha r) :=
  combI2_diff_split_one_aux n

/-- **The quadratic steps in the coordinate `x`** (`lem:diff`, finite places): `u_{n+1,1}` is a
root of `T² + u_{n,1} T + x^{4ⁿ} u_{n,2^{n+1}-1}²`, whose coefficients are integral over `F₂[x]`
and whose derivative `u_{n,1}` is a unit of the integral closure of `F₂[x, x⁻¹]`. -/
theorem combI2_diff_AS_x (n : ℕ) :
    thetaTowerU combI2_q0 (n + 1) 1 ^ 2 +
        thetaTowerU combI2_q0 n 1 * thetaTowerU combI2_q0 (n + 1) 1 +
        combI2_x ^ 4 ^ n * thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) ^ 2 = 0 ∧
      IsIntegral 𝔸 (thetaTowerU combI2_q0 n 1) ∧
      IsIntegral 𝔸 (thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1)) ∧
      (thetaTowerU combI2_q0 n 1)⁻¹ ∈ combI2_Rx :=
  combI2_diff_AS_x_aux n

/-- **The quadratic steps in `x`, Artin–Schreier form** (added): `K_{2d} = K_d(w)`,
`w = u_{n+1,1}/u_{n,1}`, `w² + w = a = x^{4ⁿ} (u_{n,2^{n+1}-1}/u_{n,1})² ∈ K_d`, and `a` is integral
over `F₂[x, x⁻¹]`; by Hasse's criterion no place of `K_d` away from `x = 0, ∞` ramifies in
`K_{2d}`. -/
theorem combI2_diff_AS_x_step (n : ℕ) :
    thetaTowerField combI2_q0 (n + 1) = IntermediateField.adjoin 𝔽
      (insert (thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1)
        (thetaTowerField combI2_q0 n : Set Ω)) ∧
      (thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1) ^ 2 +
          thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1 =
        combI2_x ^ 4 ^ n * (thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) /
          thetaTowerU combI2_q0 n 1) ^ 2 ∧
      combI2_x ^ 4 ^ n * (thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) /
          thetaTowerU combI2_q0 n 1) ^ 2 ∈ thetaTowerField combI2_q0 n ∧
      combI2_x ^ 4 ^ n * (thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) /
          thetaTowerU combI2_q0 n 1) ^ 2 ∈ combI2_Rx :=
  combI2_AS_x n

/-- **The Artin–Schreier generator `w_n` of `L_{2d}/L_d` is integral over
`F₂[y, 1/(y(1+y))]`** (added). -/
theorem combI2_diff_w_int (n : ℕ) : artTowerC4I_w n ∈ artTowerC4I_R := combI2_w_mem_R n

/-- **Unramified away from `y = 0, 1, ∞`, integral-basis form** (added): the integral closure
`O_{2d}` of `F₂[y, 1/(y(1+y))]` in `L_{2d}` is `O_d ⊕ O_d w_n` with `w_n² + w_n = A_n ∈ O_d`. The
relative discriminant of the basis `1, w_n` (that of `T² + T + A_n`) is `1`, so no prime of `O_d`
ramifies in `O_{2d}`. -/
theorem combI2_diff_int_basis (n : ℕ) :
    (∀ x ∈ artTower_Ly (n + 1), x ∈ artTowerC4I_R ↔
      ∃ a ∈ artTower_Ly n, a ∈ artTowerC4I_R ∧ ∃ b ∈ artTower_Ly n, b ∈ artTowerC4I_R ∧
        x = a + b * artTowerC4I_w n) ∧
      artTowerC4I_w n ^ 2 + artTowerC4I_w n = artTowerC4I_A n ∧
      artTowerC4I_A n ∈ artTower_Ly n ∧ artTowerC4I_A n ∈ artTowerC4I_R := by
  refine ⟨fun x hx ↦ ⟨combI2_R_decomp n hx, ?_⟩, artTowerC4I_w_sq n, artTowerC4I_A_mem n,
    (combI2_diff_AS_y_aux n).2.2.2.2⟩
  rintro ⟨a, -, ha, b, -, hb, rfl⟩
  exact add_mem ha (mul_mem hb (combI2_w_mem_R n))

end Ising3D
