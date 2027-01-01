import Ising.PaperI.Isotropic.ThetaFields.Units
import Ising.PaperI.Isotropic.ThetaFields.Misc
import Ising.PaperI.Isotropic.ThetaFields.Igusa
import Ising.PaperI.Isotropic.ThetaFields.Val

/-!
# The theta tower over `𝔽₂(x)` itself

Clauses of `manuscript/ising_obstructions_combined.tex` (Proposition `prop:theta`, Lemma `lem:diff`,
the base-change remark at l.1727-1741 and Appendix D) for the theta fields
`K_d = thetaTowerField combI2_q0 n` (`d = 2ⁿ`, coordinate `x`, `CombIsoAux2Defs.lean`) over
`F₂(x)`, together with the companion statements in the coordinates `z` and `y`:

* `combR_Kx_finrank`: `[K_d : F₂(x)] = d`;
* `combR_Kx_galois`: `K_d/F₂(x)` is Galois, with cyclic Galois group of order `d`;
* `combR_Kx_units_iso`: `Gal(K_d/F₂(x)) ≅ (ℤ/4dℤ)^×/{±1}`, the class of `c` acting on the theta
  elements of all levels by `u_{l,r} ↦ u_{l,cr}`;
* `combR_Kx_theta_basis`, `combR_Kz_theta_basis`: the theta elements `u_{n,r}`,
  `r = 1, 3, …, 2d - 1`, form a basis of `K_d` over `F₂(x)`, and (at the point `s(z)`) of
  `L_n^{(z)}` over `F₂(z)`;
* `combR_Kx_split_zero`: `x = 0` splits completely in `K_d` (`d` embeddings into `F₂((x))`);
* `combR_Kx_infty`: the norm valuation `V = -deg N_{K_d/F₂(x)}` is ultrametric with value group
  `ℤ`, residue field `F₂` and `V(x) = -d` (one totally ramified place above `x = ∞`);
* `combR_Kx_theta_pole`: `6 V(u_{n,r}) = (d² - 1) V(x)`;
* `combR_Kx_int_basis`: the integral closure of `F₂[x, x⁻¹]` in `K_{2d}` is `O_d ⊕ O_d w`,
  `w = u_{n+1,1}/u_{n,1}`;
* `combR_Kd_inter_y`: `K_d ∩ F₂(y) = F₂(x)` for the embedding `x = b(y) = y(1+y)³`;
* `combR_Ly_cyclic`: `Gal(L_d/F₂(y))` is cyclic of order `d`;
* `combR_igusa_identification_x`: Igusa's Kummer tower `Y² + XY = X³ + x` over `F₂(x)` realises
  the theta elements `X_m` as Kummer coordinates, and `F₂(x)(X_m) = K_{2^{m-2}}`.

The degree comes from the Artin–Schreier tower lemma with parameter `x ∉ ℘(F₂(x))`
(`CombRThetaXDeg.lean`). Automorphisms are transferred from the library's tower in `z` through
the injective substitution `Ψ : f(x) ↦ f(β(z))`, `Ψ(u_{l,r}(q₀)) = u_{l,r}(s)`
(`CombRThetaXSubst.lean`, `CombRThetaXGal.lean`, `CombRThetaXUnits.lean`). The basis is proved
with the last involution `u_{n+1,r} ↦ u_{n+1,r} + u_{n,r}` (`CombRThetaXBasis.lean`), the place at
infinity by induction along the Artin–Schreier steps (`CombRThetaXVal.lean`); the remaining
clauses are in `CombRThetaXMisc.lean` and `CombRThetaXIgusa.lean`.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- **Proposition `prop:theta`, degree over `𝔽₂(x)`** (l.1532): `[K_d : 𝔽₂(x)] = d`, `d = 2ⁿ`. -/
theorem combR_Kx_finrank (n : ℕ) : Module.finrank 𝔽 (thetaTowerField combI2_q0 n) = 2 ^ n :=
  combR_thetaX_finrank n

/-- **Proposition `prop:theta`, Galois group over `𝔽₂(x)`** (l.1533): `K_d/𝔽₂(x)` is Galois and
cyclic of order `d`. -/
theorem combR_Kx_galois (n : ℕ) :
    IsGalois 𝔽 (thetaTowerField combI2_q0 n) ∧
      IsCyclic (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n) ∧
      Nat.card (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n) = 2 ^ n :=
  ⟨combR_thetaX_isGalois n, combR_thetaX_isCyclic n, combR_thetaX_card n⟩

/-- **Proposition `prop:theta`, `Gal(K_d/𝔽₂(x)) ≅ (ℤ/4dℤ)^×/{±1}` with the action** (l.1533-1535):
an isomorphism under which the class of `c` acts by `u_{l,r} ↦ u_{l,cr}` (all levels `l ≤ n`,
odd `r`). -/
theorem combR_Kx_units_iso (n : ℕ) :
    ∃ φ : ((ZMod (2 ^ (n + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)) ≃*
        (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n),
      ∀ (c : (ZMod (2 ^ (n + 2)))ˣ) (l : ℕ), l ≤ n → ∀ r : ℤ, Odd r →
        artTower_ext (φ (QuotientGroup.mk c)) (thetaTowerU combI2_q0 l r) =
          thetaTowerU combI2_q0 l (((c : ZMod (2 ^ (n + 2))).val : ℤ) * r) := by
  obtain ⟨φ, hφ⟩ := combR_thetaX_units_iso n
  exact ⟨φ, fun c l hl r _ ↦ hφ c l hl r⟩

/-- **Proposition `prop:theta`, the theta basis over `𝔽₂(x)`** (l.1535): the `d` elements
`u_{m,r}`, `r = 1, 3, …, 2d - 1`, of the top level form an `𝔽₂(x)`-basis of `K_d`. -/
theorem combR_Kx_theta_basis (n : ℕ) :
    LinearIndependent 𝔽 (fun r : thetaTowerOdd n ↦ thetaTowerU combI2_q0 n ((r : ℕ) : ℤ)) ∧
      ∀ t ∈ thetaTowerField combI2_q0 n, t ∈ Submodule.span 𝔽
        (Set.range fun r : thetaTowerOdd n ↦ thetaTowerU combI2_q0 n ((r : ℕ) : ℤ)) :=
  combR_thetaX_basis_gen combI2_q0 combI2_q0_spec.1 combR_thetaX_haut_x n (combR_thetaX_finrank n)

/-- **Proposition `prop:theta`, the theta basis after base change to `𝔽₂(z)`** (l.1535, with
l.1739): the same elements at the point `s(z)` form an `𝔽₂(z)`-basis of `L_n^{(z)}`. -/
theorem combR_Kz_theta_basis (n : ℕ) :
    LinearIndependent 𝔽 (fun r : thetaTowerOdd n ↦ thetaTowerU modTwoS n ((r : ℕ) : ℤ)) ∧
      ∀ t ∈ thetaTowerField modTwoS n, t ∈ Submodule.span 𝔽
        (Set.range fun r : thetaTowerOdd n ↦ thetaTowerU modTwoS n ((r : ℕ) : ℤ)) :=
  combR_thetaX_basis_gen modTwoS modTwo_S_spec.2.1 combR_thetaX_haut_z n (artIndep_tower_finrank n)

/-- **Lemma `lem:diff` / Appendix D.2, complete splitting of `x = 0` in `K_d`** (l.3103): `K_d`
has exactly `d` embeddings over `𝔽₂(x)` into the completion `𝔽₂((x))` at `x = 0`. -/
theorem combR_Kx_split_zero (n : ℕ) :
    Nat.card (thetaTowerField combI2_q0 n →ₐ[𝔽] Ω) = 2 ^ n :=
  combR_thetaX_split_zero n

/-- **Lemma `lem:diff`, the infinite place of `K_d/𝔽₂(x)`** (l.1911, l.3095-3098): the norm
valuation `V = -deg N_{K_d/𝔽₂(x)}` is ultrametric with value group `ℤ`, residue field `𝔽₂` and
`V(x) = -d`; i.e. `x = ∞` has a unique place in `K_d`, totally ramified. -/
theorem combR_Kx_infty (n : ℕ) :
    artTowerC3_Ultra (thetaTowerField combI2_q0 n) ∧
      (∀ k : ℤ, ∃ c ∈ thetaTowerField combI2_q0 n, c ≠ 0 ∧
        artTowerC3_V (thetaTowerField combI2_q0 n) c = k) ∧
      (∀ u ∈ thetaTowerField combI2_q0 n, u ≠ 0 →
        artTowerC3_V (thetaTowerField combI2_q0 n) u = 0 →
          u + 1 = 0 ∨ 0 < artTowerC3_V (thetaTowerField combI2_q0 n) (u + 1)) ∧
      artTowerC3_V (thetaTowerField combI2_q0 n) (algebraMap 𝔽 Ω RatFunc.X) = -2 ^ n :=
  combR_thetaX_infty n

/-- **Proposition `prop:theta`, pole order in `K_d`** (l.1538-1540): `pole_∞(u_{m,r}) =
(d² - 1)/6` with the pole of `x` normalised to one: `6 V(u_{n,r}) = (4ⁿ - 1) V(x)`. -/
theorem combR_Kx_theta_pole (n : ℕ) {r : ℤ} (hr : Odd r) :
    6 * artTowerC3_V (thetaTowerField combI2_q0 n) (thetaTowerU combI2_q0 n r) =
      (4 ^ n - 1) * artTowerC3_V (thetaTowerField combI2_q0 n) (algebraMap 𝔽 Ω RatFunc.X) :=
  combR_thetaX_pole n hr

/-- **Lemma `lem:diff`, finite places of `K_d` away from `x = 0`, integral-basis form**
(l.1911, l.3099-3102): with `w = u_{n+1,1}/u_{n,1}` (`w² + w ∈ K_d`, integral over
`𝔽₂[x, x⁻¹]`), the integral closure of `𝔽₂[x, x⁻¹]` in `K_{2d}` is `O_d ⊕ O_d w`; the relative
discriminant of `1, w` is `1`, so no finite place of `K_d` away from `x = 0` ramifies. -/
theorem combR_Kx_int_basis (n : ℕ) :
    thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1 ∈ combI2_Rx ∧
      ∀ t ∈ thetaTowerField combI2_q0 (n + 1), (t ∈ combI2_Rx ↔
        ∃ α ∈ thetaTowerField combI2_q0 n, α ∈ combI2_Rx ∧
          ∃ β ∈ thetaTowerField combI2_q0 n, β ∈ combI2_Rx ∧
            t = α + β * (thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1)) :=
  combR_thetaX_int_basis n

/-- The field `K_d` embedded in `𝔽₂((y))` through `x = b(y) = y(1+y)³`: generated over `𝔽₂` by
`b` and the theta elements at the point `s̃(y)` (`Δ(s̃) = b`, `artTowerC4_delta_eq`). -/
def combR_Kd_y (n : ℕ) : IntermediateField (ZMod 2) Ω :=
  IntermediateField.adjoin (ZMod 2) (insert artTowerC4I_b (thetaTowerGens artTowerC4_s n))

/-- **The remark `K_d ∩ 𝔽₂(y) = 𝔽₂(x)`** (l.1739): an element of the embedded `K_d` that is a
rational function of `y` is a rational function of `x = b(y)`. -/
theorem combR_Kd_inter_y (n : ℕ) (t : Ω) (ht : t ∈ combR_Kd_y n)
    (hy : ∃ ρ : 𝔽, t = algebraMap 𝔽 Ω ρ) :
    t ∈ IntermediateField.adjoin (ZMod 2) {artTowerC4I_b} :=
  combR_thetaX_inter_y n t ht hy

/-- **The remark `Gal(L_d/𝔽₂(y)) ≅ C_d`** (l.1741): the Galois group of `L_d/𝔽₂(y)` is cyclic of
order `d`. -/
theorem combR_Ly_cyclic (n : ℕ) :
    IsCyclic (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) ∧
      Nat.card (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) = 2 ^ n :=
  combR_thetaX_Ly_cyclic n

/-- The theta element `X_{n+2} = q E(q^{4d})⁶ (B_{M,2d-1}/B_{M,1})²` at `q = q₀(x)`. -/
def combR_igusaXx (n : ℕ) : Ω :=
  ((modTwoComp (combI_igusaXq n) combI2_q0 : (ZMod 2)⟦X⟧) : Ω)

local notation "Ω̄" => AlgebraicClosure (LaurentSeries (ZMod 2))

open Classical in
/-- **Appendix D.3 over `𝔽₂(x)` itself** (l.3145-3169): on Igusa's curve
`E_x : Y² + XY = X³ + x` there are points `P_m` of exact order `2^m` with `[2]P_{m+1} = P_m` and
`X(P_m)^{2^m} = X_m`, and `𝔽₂(x)(T_m) = K_{2^{m-2}}`. -/
theorem combR_igusa_identification_x :
    ∃ P : ℕ → (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Point,
      (∀ k, 2 • P (k + 1) = P k) ∧ (∀ k, addOrderOf (P k) = 2 ^ (k + 2)) ∧
      (∀ k, ∃ (u v : Ω̄) (h : (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Nonsingular
          u v), P k = .some u v h ∧ u ^ 2 ^ (k + 2) = algebraMap Ω Ω̄ (combR_igusaXx k)) ∧
      ∀ k, IntermediateField.adjoin 𝔽 {algebraMap Ω Ω̄ (combR_igusaXx k)} =
        (thetaTowerField combI2_q0 k).map (IsScalarTower.toAlgHom 𝔽 Ω Ω̄) :=
  combR_thetaX_igusa_identification

end

end Ising3D
