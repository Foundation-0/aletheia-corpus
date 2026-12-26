/-
Rung 0 (substrate) — CROWN JEWEL UNIFICATION: MULTIPLICATIVE COHERENCE CAPITAL AS
SELF-TUNING SCALE-INVARIANT NEMATIC & BURG LOHE, UNIFIED LYAPUNOV FOLDING ON THE
MOTHER SPINE / SU(2), THERMODYNAMIC SHERMAN–MORRISON LEDGER, NPD FIEDLER COLLAPSE,
AND HIGH-DIMENSIONAL SPHERE SPAWN & DIFFERENTIATION.

This module unifies five Rung-0 theorem families connecting Foundation's core coherence-capital
primitives (`Capital`, `Ascent`, `CertifiedCoherenceGrowth`, `CoherenceCapitalThermodynamics`,
`NestedDepth`, `MotherSpine`, `SpineSU2`, `BridgeLohe`) with the Platonic-manifold Lohe /
Nyström / Burg formalism (`SpectralLoheNystromDuality`, `CausalBurgShermanMorrison`,
`ZeroNNFrontierTheorems`, `UniversalCouplingManifold`), together with high-dimensional `S(E)`
analogues of the `S¹` spawn/differentiation laws in `Growth.lean`:

WHAT IS PROVEN (19 registered headline theorems; kernel-checked; standard Lean axioms only):
1. **Family 1 — Multiplicative Coherence Capital ≡ Self-Tuning Nematic & Burg Lohe
   (7 nodes; all `.mathematics`):**
   - `coherenceCapital_PR_both_required_and_pos`: instantiates `capital_both_required` and
     `capital_le_of_le` on `C_p(K, z) := capital (alignmentObservable K z) (PR(gramMatrix z)^p)`,
     proving both-required vanishing, `alignmentObservable K z ≤ 0 → C_p ≤ 0`, `selfTuningGamma`
     identities (`0 < N`, and unit-sphere `PR` form), and—under `0 < N`, unit sphere
     (`∀ i, normSq (z i) = 1`), and `0 < alignmentObservable K z`—positivity,
     `log C_p = log I_φ + p log PR`, plus `I_φ ≤ C_p ≤ I_φ · D^p, I_φ · N^p` when `0 ≤ p`.
   - `coherenceCapital_PR_scale_invariance`: for `0 < c`, degree-1 homogeneity under `K ↦ c • K`
     of `alignmentObservable`, `spectralCoherenceCapital`, and `selfTuningGamma`; under `0 < N`,
     unit sphere (`∀ i, normSq (z i) = 1`), and `0 < alignmentObservable K z`, exact constant
     shift `log C_p(c • K, z) = log c + log C_p(K, z)` and exact invariance of the sitewise
     directional derivative of `log C_p` at `ε = 0` under `K ↦ c • K`.
   - `coherenceCapital_PR_sitewise_directional_deriv_eq_selfTuning_nematic`: for unit-sphere `z`,
     `0 < I_φ := alignmentObservable K z`, row-`i₀`-symmetric `K`, and arbitrary `p : ℝ`, exact
     ambient `HasDerivAt` of `log C_p(K, z)` at `ε = 0`, exact vanishing of the radial term
     `(4 p / N) ⟨z_{i₀}, δ⟩` on tangent directions (`dot (z i₀) δ = 0`) yielding `-(2 / I_φ)`
     times the `nematicLoheEnergy K γ_auto` directional derivative, and exact tangent-projection
     scaling `tangProj (z i₀) g_cap = (2 / I_φ) • tangProj (z i₀) g_nem` at
     `γ_auto := selfTuningGamma p K z`.
   - `coherenceCapital_PR_stationary_iff_selfTuning_nematic`: for unit-sphere `z`,
     `0 < alignmentObservable K z`, row-`i₀`-symmetric `K`, and arbitrary `p : ℝ`, four-way
     logical equivalence (`↔`) between spherical first-order stationarity of `log C_p`, literal
     `C_p`, `nematicLoheEnergy K γ_auto`, and vanishing of the Nematic Lohe spherical tangent
     force at `γ_auto := selfTuningGamma p K z`.
   - `coherenceCapital_PR_nystrom_selfTuning_fixedPoint`: for `0 < N` and symmetric `K`
     (`hK : K.IsHermitian`) with positive spectral trace `γ_Nys := diffusionNystromTrace hK > 0`,
     `G_Nys := (N / γ_Nys) • diffusionNystromHalfGram hK` satisfies `G_Nys.PosSemidef`,
     `G_Nys.trace = N`, `matrixSelfTuningGamma p K G_Nys = 2 p γ_Nys`, exact `p = 1/2` fixed
     point `matrixSelfTuningGamma (1/2) K G_Nys = γ_Nys`, and unique global minimality of
     `matrixNematicLoheEnergy K (matrixSelfTuningGamma (1/2) K G_Nys)` over
     `{G | G.PosSemidef ∧ G.trace = N}`.
   - `coherenceCapital_PR_fiedler_instability`: for `0 < N`, symmetric `d`-regular `K` (`0 < d`),
     orthonormal `u, v : Fin D → ℝ`, and nonzero centered mode `w : Fin N → ℝ` (`∑_i w_i = 0`,
     `0 < normSq w`) with Rayleigh quotient `lam₂ := (w ⬝ᵥ K *ᵥ w) / normSq w`, along the exact
     unit-sphere curve `z_pert ε i = cos(ε w_i) u + sin(ε w_i) v`, proves stationarity at `ε = 0`,
     exact second variation `(2 normSq w / N) (2 p - (d - lam₂) / d)`, strict local
     destabilization whenever `(d - lam₂) / d < 2 p`, strict local stability whenever
     `2 p < (d - lam₂) / d`, and at `p = 1` strict local destabilization for every mode with
     `-d < lam₂` (in particular every `0 ≤ lam₂`).
   - `coherenceCapital_Burg_log_eq_neg_burgEnergy`: for `0 < ε`, proves `S := uncenteredScatter z
     + ε • 1` is `PosDef`, `0 < capital (exp (β I_φ)) ((det S)^α)`, exact identity
     `log (capital (exp (β I_φ)) ((det S)^α)) = -burgLogDetFreeEnergy K z β α ε`
     `= β I_φ + α log det S`, plus exact bridges to `N • nematicCov z` (`0 < N`) and
     `causalGramSum ε z_seq T`.

2. **Family 2 — Unified Lyapunov Folding on `Ascent`, `MotherSpine` & `SpineSU2`
   (4 nodes: 2 `.mathematics`, 2 `.rooted`):**
   - `gradientFlow_energyReserve_capital_ascent_and_legal` (`.mathematics`): on a Hilbert space
     `F`, along gradient descent `φ̇ = -∇H`, proves exact energy rate `-‖∇H‖² ≤ 0`, reserve-capital
     rate `ρ ‖∇H‖²` (`≥ 0` when `0 ≤ ρ`; `> 0` when `0 < ρ` and `g t ≠ 0`), and on `[t₀, t₁]`
     (`t₀ ≤ t₁`, `0 ≤ ρ`) proves `H (φ t₁) ≤ H (φ t₀)`, `CapitalLegal`, nonnegative `production`,
     and `legalityGate` acceptance.
   - `su2_lohe_capital_ascent_rate_and_spine_bridge` (`.rooted`): for row-`i₀`-symmetric
     `K : Coupling (Fin N)` and unit `q : Fin N → ℍ`, connects `MotherSpine.su2TwistedEnergy` at
     `R ≡ 1`, `SpineSU2.su2Energy`, `SpineSU2.su2Flow`, and `loheRHS` to `capital`: for any
     unit-sphere curve `γ : ℝ → ℍ` with `γ 0 = q i₀` and `HasDerivAt γ v 0` where
     `toMatrixℂ (2 • v) = su2Flow`, proves instantaneous single-site derivatives at `s = 0` of
     `-4 ‖v‖²` (energy) and `+4 ρ ‖v‖²` (reserve capital; `≥ 0` when `0 ≤ ρ`), plus non-vacuous
     existence of such a smooth unit-sphere retraction curve.
   - `coherenceCapital_PR_quat_ascent_eq_su2Flow_add_nematic` (`.rooted`): for row-`i₀`-symmetric
     `K : Coupling (Fin N)`, unit `q : Fin N → ℍ` (`z := quatCoords ∘ q`),
     `0 < I_φ := alignmentObservable (Matrix.of (Spine.Kr K)) z`, and arbitrary `p : ℝ`, proves
     `spectralCoherenceCapital p` equals `capital (-SpineSU2.su2Energy K (ofQuat q hq 1) / 2)
     (PR(gramMatrix z)^p)`, certifies ambient `HasGradientAt` and unique constrained spherical
     gradient `IsConstrainedGradientFor` of `log C_p` on `S³ ⊂ ℍ`, and maps `toMatrixℂ (2 • t)`
     to `(2 / I_φ) • (SpineSU2.su2Flow + toMatrixℂ (2 • loheRHS (q i₀) (γ_auto •
     innerCovApply q (q i₀))))`.
   - `discrete_capital_ascent_certified_trace` (`.mathematics`): certifies `CapitalLegal`,
     `CertifiedStep`, `legalityGate` preservation, and exact `production` telescoping for
     finite-horizon monotone trajectories, and proves unconditional `CertifiedStep`, `Monotone`,
     and telescoping for any `legalityGate`-filtered proposal stream (`gatedTrace`).

3. **Family 3 — Thermodynamic Information-Gain Bridge
   (`CoherenceCapitalThermodynamics` & `CausalBurgShermanMorrison`, 2 nodes; `.mathematics`):**
   - `shermanMorrison_infoGain_step_thermodynamic_bound`: for `S.PosDef`, instantiates
     `suppliedResource` with `I_sm := log (1 + z ⬝ᵥ S⁻¹ *ᵥ z) = log det(S + z zᵀ) - log det S ≥ 0`,
     deriving `scale * ΔC ≤ beta * W + I_sm` under explicit `IsCapitalNegentropyConversion` and
     `IsOpenSystemResourceLedger` premises (and `ΔC ≤ 0` when `W = 0` and `z = 0`).
   - `shermanMorrison_cumulative_thermodynamic_capital_ledger`: for `0 < ε₀`, telescopes stepwise
     calibration and open-system ledger premises across `t < T` via
     `causal_burg_logDet_telescoping_info_gain`, proving
     `scale * (C T - C 0) ≤ beta * ∑_{t < T} W t + (log det(causalGramSum ε₀ z T) - D log ε₀)`.

4. **Family 4 — NPD Fiedler-Collapse Bridge & High-Dimensional Sphere Spawn / Differentiation
   (`NestedDepth` and `S(E)` analogues of `Growth.lean`, 3 nodes; all `.mathematics`):**
   - `rank1_collapse_coherent_bond_and_npd_zero`: proves any rank-1 unit-sphere configuration on a
     connected graph satisfies `CoherentBond` on every edge and `¬ Splits` for every `τ ≤ 1`,
     restates `npd comp N = 0` for any supplied `comp : ℕ → ℕ` with `comp N < 2` (via
     `npd_eq_zero_iff`), and proves the corresponding result (including unique spectrahedron
     minimality via `spectral_waterfilling_global_minimizer`) for the sub-Fiedler (`0 < γ ≤ μ_F`)
     minimizer of `fiedler_bifurcation_threshold_and_rank1_collapse`.
   - `sphere_spawn_consensus_is_global_argmin`: arbitrary inner-product-space `S(E)` analogue of
     `Growth.localSpawnEnergy_ge` / `_consensus` / `_foc` (not importing `Growth.lean`; requires
     `v ≠ 0`, excluding `R = 0`): for `v := ∑ k_j • Z_j ≠ 0`, `z⋆ := ‖v‖⁻¹ • v` is unit-norm,
     attains `sphereSpawnEnergy k Z z⋆ = -‖v‖ < 0`, is the unique global minimizer on `‖z‖ = 1`,
     and satisfies `tangentProj z⋆ v = 0`.
   - `sphere_differentiation_separates_collided_pair`: arbitrary `S(E)` analogue of
     `Growth.differentiation_separates` / `_energy`: for unit `u, w` with `-1 < ⟪u, w⟫ < 1` and
     `0 < a, b`, consensus `z₁⋆ := ‖a • u + b • w‖⁻¹ • (a • u + b • w)` strictly separates from `u`
     (`z₁⋆ ≠ u`, `0 < ‖z₁⋆ - u‖`, `0 < ‖z₁⋆ - u‖² = 2 (1 - (a + b ⟪u, w⟫) / ‖a • u + b • w‖)`)
     and strictly lowers `sphereSpawnEnergy` below `u`.

5. **Family 5 — Concrete Finite Non-Vacuity Witnesses (3 nodes; all `.mathematics`):**
   - `witness_coherenceCapital_PR_fin2`: explicit `K := !![2, 1; 1, 2]` (`N = 2, D = 2`) showing
     `C₁` rises strictly from rank-1 collapse (`6`, `PR = 1`, `γ_auto = 6`) to orthogonal split
     (`8`, `PR = 2`, `γ_auto = 8`), verifying `c = 3` scale invariance, Fiedler second variation
     `8 / 3 > 0` at `p = 1`, and kernel-certifying `K.PosDef`, `diffusionNystromTrace hK = 4`,
     `((2 : ℝ) / 4) • diffusionNystromHalfGram hK = !![1, 1/2; 1/2, 1]`, and Theorem 1.5's
     `p = 1/2` fixed point `matrixSelfTuningGamma (1/2) K G_Nys = 4` plus unique minimality.
   - `witness_sphere_spawn_and_differentiation_fin2`: explicit `EuclideanSpace ℝ (Fin 2)` witness
     (`a = 3, b = 4, u = e₀, w = e₁`, `‖v‖ = 5`, `z⋆ = ![3/5, 4/5]`, energy `-3 → -5`,
     `‖z⋆ - u‖² = 4/5`).
   - `witness_thermodynamic_shermanMorrison_ledger_fin2`: explicit 2-step zero-work witness
     combining `witness_shermanMorrison_and_detLemma_fin2` (`ε₀ = 1/2`) with
     `shermanMorrison_cumulative_thermodynamic_capital_ledger`, saturating
     `C 2 - C 0 = log det(causalGramSum (1/2) z 2) - 2 log (1/2) = log 3 + log (63/25) > 0`.

HARD BOUNDARY (do not round up):
- All derivative theorems in Family 1, Thm 2.2 (`su2_lohe_capital_ascent_rate_and_spine_bridge`),
  and Theorem 2.3 (`coherenceCapital_PR_quat_ascent_eq_su2Flow_add_nematic`) certify exact STATIC
  single-site derivatives / constrained spherical gradients (holding all other sites fixed), or
  instantaneous derivatives at `0` along explicit 1-parameter curves `z_pert` / `γ`; no coupled
  multi-site continuous-time ODE existence or global convergence to optimal embeddings is claimed.
- `coherenceCapital_PR_nystrom_selfTuning_fixedPoint` operates on the matrix spectrahedron
  `{G | G.PosSemidef ∧ G.trace = N}` (matching `SpectralLoheNystrom` Family 2), NOT the stricter
  unit-diagonal elliptope; no empirical LLM benchmark accuracy is formalized here.
- Family 3 preserves `CoherenceCapitalThermodynamics`'s honest accounting boundary: the
  calibration predicate `IsCapitalNegentropyConversion` and open-system receipt
  `IsOpenSystemResourceLedger` are explicit named premises; no theorem identifies raw `log det`
  with physical joules or Shannon mutual information without them.
- In `rank1_collapse_coherent_bond_and_npd_zero`, the `npd comp N = 0` clause invokes
  `npd_eq_zero_iff` for an arbitrary supplied `comp : ℕ → ℕ` with `comp N < 2` (matching
  `NestedDepth`'s Layer A / Layer B separation; `comp` is not constructed from `adj` here).
- Theorems 4.2 and 4.3 are `S(E)` analogues of `Growth.lean` (`Growth.lean` is not imported here,
  and the `v ≠ 0` hypothesis excludes `Growth.lean`'s degenerate `R = 0` case).
- Every internal helper lemma is `private`; all 19 public `theorem` declarations are registered
  1-to-1 with `NodeMeta` (`rung := 0, kind := .proven, imports := []`), with `root := .rooted`
  used strictly on the two `SpineSU2` / `loheRHS` bridge theorems.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.Capital
import Foundation.Rung0_Substrate.Ascent
import Foundation.Rung0_Substrate.CertifiedCoherenceGrowth
import Foundation.Rung0_Substrate.CoherenceCapitalThermodynamics
import Foundation.Rung0_Substrate.NestedDepth
import Foundation.Rung0_Substrate.MotherSpine
import Foundation.Rung0_Substrate.SpineSU2
import Foundation.Rung0_Substrate.BridgeLohe
import Foundation.Rung0_Substrate.UniversalCouplingManifold
import Foundation.Rung0_Substrate.ZeroNNFrontierTheorems
import Foundation.Rung0_Substrate.SpectralLoheNystromDuality
import Foundation.Rung0_Substrate.CausalBurgShermanMorrison

namespace Foundation.Rung0.CoherenceCapitalLohe

open Foundation.Meta Foundation.Rung0
open Foundation.Rung0.UniversalCouplingManifold
open Foundation.Rung0.ZeroNNFrontier
open Foundation.Rung0.SpectralLoheNystrom
open Foundation.Rung0.CausalBurgSM
open Foundation.Rung0.CertifiedCoherenceGrowth
open Foundation.Rung0.CoherenceCapitalThermodynamics
open Finset Matrix
open scoped BigOperators RealInnerProductSpace Quaternion

/-! ## 0. Core Definitions & Private Helper Infrastructure -/

section CoreDefinitions

/-- Alignment observable `I_φ(K, z) := ⟨K, G(z)⟩_F = ∑_i ∑_j K_{ij} ⟨z_i, z_j⟩`. -/
def alignmentObservable {N D : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → Fin D → ℝ) : ℝ :=
  frobInner K (gramMatrix z)

/-- Multiplicative Spectral Coherence Capital `C_p(K, z) := I_φ(K, z) · PR(G(z))^p`,
instantiating `Foundation.Rung0.capital` directly. -/
noncomputable def spectralCoherenceCapital {N D : ℕ} (p : ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → Fin D → ℝ) : ℝ :=
  capital (alignmentObservable K z) ((participationRatio (gramMatrix z)) ^ p)

/-- Matrix-level self-tuning nematic repulsion `γ_auto(p, K, G) := 2 p N ⟨K, G⟩_F / ‖G‖_F²`. -/
noncomputable def matrixSelfTuningGamma {N : ℕ} (p : ℝ)
    (K G : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (2 * p * (N : ℝ) * frobInner K G) / frobSq G

/-- Embedding-level self-tuning nematic repulsion
`γ_auto(p, K, z) := 2 p I_φ(K, z) / (N ‖nematicCov z‖_F²)`.
Equals `matrixSelfTuningGamma p K (gramMatrix z)` whenever `0 < N`, and equals
`2 p I_φ(K, z) PR(gramMatrix z) / N` whenever `0 < N` and `∀ i, normSq (z i) = 1`. -/
noncomputable def selfTuningGamma {N D : ℕ} (p : ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → Fin D → ℝ) : ℝ :=
  (2 * p * alignmentObservable K z) / ((N : ℝ) * frobSq (nematicCov z))

/-- Uncentered scatter matrix `Zᵀ Z = ∑_i z_i z_iᵀ` in `ℝ^{D × D}`. -/
def uncenteredScatter {N D : ℕ} (z : Fin N → Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  ∑ i : Fin N, Matrix.vecMulVec (z i) (z i)

/-- Ridge-regularized Burg Log-Det Lohe free energy on embeddings `z : Fin N → Fin D → ℝ`:
`B(K, z; β, α, ε) := -(β * alignmentObservable K z + α * log det(uncenteredScatter z + ε • 1))`. -/
noncomputable def burgLogDetFreeEnergy {N D : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → Fin D → ℝ) (β α ε : ℝ) : ℝ :=
  -(β * alignmentObservable K z +
    α * Real.log (Matrix.det (uncenteredScatter z + ε • (1 : Matrix (Fin D) (Fin D) ℝ))))

/-- Energy-reserve Coherence Capital `capital (ceil - H x) ρ` for a potential `H : F → ℝ`,
energy ceiling `ceil`, and fixed structural richness `ρ`. -/
def energyReserveCapital {F : Type*} (H : F → ℝ) (ceil ρ : ℝ) (x : F) : ℝ :=
  capital (ceil - H x) ρ

/-- Legality-gated discrete trajectory generated from an arbitrary proposal stream `proposal`:
each step commits `proposal k` iff capital does not decrease, otherwise retains the prior state. -/
noncomputable def gatedTrace {S : Type*} (C : S → ℝ) (s₀ : S) (proposal : ℕ → S) : ℕ → S
  | 0 => s₀
  | k + 1 => legalityGate C (gatedTrace C s₀ proposal k) (proposal k)

/-- Clamped-bath local spawn energy on a real inner-product space `E`:
`E_spawn(k, Z; z) := - ∑_j k_j ⟪z, Z_j⟫_ℝ`, the `S(E)` analogue of `Growth.localSpawnEnergy`. -/
noncomputable def sphereSpawnEnergy {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : Fin m → ℝ) (Z : Fin m → E) (z : E) : ℝ :=
  - ∑ j : Fin m, k j * inner ℝ z (Z j)

end CoreDefinitions

section PrivateHelpers

private lemma frobInner_smul_left {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  unfold frobInner
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma frobInner_smul_right' {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  unfold frobInner
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma frobSq_smul' {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (c • A) = c ^ 2 * frobSq A := by
  unfold frobSq
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private lemma vecMulVec_posSemidef' {D : ℕ} (z : Fin D → ℝ) :
    (Matrix.vecMulVec z z).PosSemidef := by
  have hHerm : (Matrix.vecMulVec z z).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm ?_
  intro x
  have hquad : star x ⬝ᵥ ((Matrix.vecMulVec z z).mulVec x) = (dotProduct z x) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    have hpt : ∀ i : Fin D, x i * ∑ j : Fin D, z i * z j * x j =
        (z i * x i) * ∑ j : Fin D, z j * x j := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt, ← Finset.sum_mul, sq]
  rw [hquad]
  exact sq_nonneg _

private lemma uncenteredScatter_posSemidef {N D : ℕ} (z : Fin N → Fin D → ℝ) :
    (uncenteredScatter z).PosSemidef := by
  unfold uncenteredScatter
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
    simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (vecMulVec_posSemidef' (z a)).add ih

private lemma tangProj_add' {D : ℕ} (z a b : Fin D → ℝ) :
    tangProj z (a + b) = tangProj z a + tangProj z b := by
  funext k
  simp only [tangProj, Pi.add_apply, dot_add_left]
  ring

private lemma tangProj_smul' {D : ℕ} (c : ℝ) (z a : Fin D → ℝ) :
    tangProj z (c • a) = c • tangProj z a := by
  funext k
  simp only [tangProj, Pi.smul_apply, smul_eq_mul, dot_smul_left]
  ring

private lemma tangProj_self_zero' {D : ℕ} {z : Fin D → ℝ} (hz : normSq z = 1) :
    tangProj z z = 0 := by
  funext k
  simp only [tangProj, Pi.zero_apply]
  change z k - normSq z * z k = 0
  rw [hz]
  ring

private lemma dot_tangProj_eq_of_orth {D : ℕ} {z g δ : Fin D → ℝ} (hδ : dot z δ = 0) :
    dot (tangProj z g) δ = dot g δ := by
  have hdef : tangProj z g = g - dot g z • z := by
    funext k; simp [tangProj]
  rw [hdef, dot_sub_left, dot_smul_left, hδ, mul_zero, sub_zero]

private lemma isConstrainedGradientFor_unique' {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x t₁ t₂ : E}
    (h₁ : InnerProductSpace.IsConstrainedGradientFor f x t₁)
    (h₂ : InnerProductSpace.IsConstrainedGradientFor f x t₂) :
    t₁ = t₂ := by
  have hdiff : inner ℝ x (t₁ - t₂) = 0 := by
    rw [inner_sub_right, h₁.1, h₂.1, sub_zero]
  have hself : inner ℝ (t₁ - t₂) (t₁ - t₂) = 0 := by
    rw [inner_sub_left, h₁.2 _ hdiff, h₂.2 _ hdiff, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hself)

private lemma quatCoords_dot' (p q : ℍ) :
    dot (quatCoords p) (quatCoords q) = inner ℝ p q := by
  have h1 := Quaternion.linearIsometryEquivTuple.inner_map_map p q
  rw [← h1, PiLp.inner_apply]
  unfold dot quatCoords
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [RCLike.inner_apply, mul_comm]

private lemma quatCoords_normSq' (p : ℍ) :
    normSq (quatCoords p) = ‖p‖ ^ 2 := by
  unfold normSq
  rw [quatCoords_dot', real_inner_self_eq_norm_sq]

private lemma innerGram_quat_eq_gramMatrix' {N : ℕ} (q : Fin N → ℍ) :
    innerGram q = gramMatrix (fun i => quatCoords (q i)) := by
  ext i j
  simp [innerGram, gramMatrix, quatCoords_dot']

private lemma trace_gramMatrix_update {N D : ℕ} (z : Fin N → Fin D → ℝ)
    (hz : ∀ i : Fin N, normSq (z i) = 1) (i₀ : Fin N) (δ : Fin D → ℝ) (ε : ℝ) :
    Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) =
      (N : ℝ) + (2 * dot (z i₀) δ) * ε + normSq δ * ε ^ 2 := by
  rw [(gramMatrix_posSemidef _).2.2]
  have hpt : ∀ i : Fin N,
      normSq (Function.update z i₀ (z i₀ + ε • δ) i) =
        (1 : ℝ) + if i = i₀ then (2 * dot (z i₀) δ) * ε + normSq δ * ε ^ 2 else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self, ↓reduceIte]
      rw [normSq_add, hz i, normSq_smul, dot_smul_right]
      ring
    · simp only [Function.update_of_ne hi, hi, ↓reduceIte, add_zero, hz i]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma hasDerivAt_trace_gramMatrix_update {N D : ℕ} (z : Fin N → Fin D → ℝ)
    (hz : ∀ i : Fin N, normSq (z i) = 1) (i₀ : Fin N) (δ : Fin D → ℝ) :
    HasDerivAt
      (fun ε : ℝ => Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))))
      (2 * dot (z i₀) δ) 0 := by
  have hfn :
      (fun ε : ℝ => Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ)))) =
        fun ε : ℝ => (N : ℝ) + (2 * dot (z i₀) δ) * ε + normSq δ * ε ^ 2 := by
    funext ε
    exact trace_gramMatrix_update z hz i₀ δ ε
  rw [hfn]
  have ha := hasDerivAt_const (0 : ℝ) (N : ℝ)
  have hb := (hasDerivAt_id (0 : ℝ)).const_mul (2 * dot (z i₀) δ)
  have hc := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (normSq δ)
  convert (ha.add hb).add hc using 1
  norm_num

private lemma hasDerivAt_alignment_update {N D : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → Fin D → ℝ) (i₀ : Fin N) (hK : ∀ j : Fin N, K i₀ j = K j i₀)
    (δ : Fin D → ℝ) :
    HasDerivAt
      (fun ε : ℝ => alignmentObservable K (Function.update z i₀ (z i₀ + ε • δ)))
      (2 * dot (∑ j : Fin N, K i₀ j • z j) δ) 0 := by
  have h0 := (nematicLohe_sitewise_directional_deriv K 0 z i₀ hK δ).const_mul (-2 : ℝ)
  have hfn :
      (fun ε : ℝ => (-2 : ℝ) * nematicLoheEnergy K 0 (Function.update z i₀ (z i₀ + ε • δ))) =
        fun ε : ℝ => alignmentObservable K (Function.update z i₀ (z i₀ + ε • δ)) := by
    funext ε
    unfold alignmentObservable nematicLoheEnergy matrixNematicLoheEnergy
    ring
  rw [hfn] at h0
  convert h0 using 1
  simp only [zero_smul, add_zero]
  have hneg : dot (-(∑ j : Fin N, K i₀ j • z j)) δ = -dot (∑ j : Fin N, K i₀ j • z j) δ := by
    have := dot_smul_left (-1 : ℝ) (∑ j : Fin N, K i₀ j • z j) δ
    simpa using this
  rw [hneg]
  ring

private lemma hasDerivAt_frobSq_gramMatrix_update {N D : ℕ}
    (z : Fin N → Fin D → ℝ) (i₀ : Fin N) (δ : Fin D → ℝ) :
    HasDerivAt
      (fun ε : ℝ => frobSq (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))))
      (4 * (N : ℝ) * dot (Matrix.mulVec (nematicCov z) (z i₀)) δ) 0 := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hK0 : ∀ j : Fin N,
      (0 : Matrix (Fin N) (Fin N) ℝ) i₀ j = (0 : Matrix (Fin N) (Fin N) ℝ) j i₀ :=
    fun _ => rfl
  have hd := (nematicLohe_sitewise_directional_deriv (0 : Matrix (Fin N) (Fin N) ℝ) 1 z i₀ hK0 δ)
    |>.const_mul (4 * (N : ℝ))
  have hfn :
      (fun ε : ℝ => (4 * (N : ℝ)) *
          nematicLoheEnergy (0 : Matrix (Fin N) (Fin N) ℝ) 1
            (Function.update z i₀ (z i₀ + ε • δ))) =
        fun ε : ℝ => frobSq (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
    funext ε
    unfold nematicLoheEnergy matrixNematicLoheEnergy frobInner
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
    field_simp [hN0]
  rw [hfn] at hd
  convert hd using 1
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, neg_zero, zero_add, one_smul]

private lemma continuous_alignment_update {N D : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → Fin D → ℝ) (i₀ : Fin N) (δ : Fin D → ℝ) :
    Continuous (fun ε : ℝ => alignmentObservable K (Function.update z i₀ (z i₀ + ε • δ))) := by
  unfold alignmentObservable frobInner gramMatrix
  refine continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ => ?_
  refine continuous_const.mul ?_
  unfold dot
  refine continuous_finsetSum (Finset.univ : Finset (Fin D)) fun k _ => ?_
  have hcoord : ∀ idx : Fin N,
      Continuous (fun ε : ℝ => Function.update z i₀ (z i₀ + ε • δ) idx k) := by
    intro idx
    by_cases hidx : idx = i₀
    · subst hidx
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    · simp only [Function.update_of_ne hidx]
      exact continuous_const
  exact (hcoord i).mul (hcoord j)

private lemma continuous_frobSq_gramMatrix_update {N D : ℕ}
    (z : Fin N → Fin D → ℝ) (i₀ : Fin N) (δ : Fin D → ℝ) :
    Continuous (fun ε : ℝ => frobSq (gramMatrix (Function.update z i₀ (z i₀ + ε • δ)))) := by
  unfold frobSq gramMatrix
  refine continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ => ?_
  refine Continuous.pow ?_ 2
  unfold dot
  refine continuous_finsetSum (Finset.univ : Finset (Fin D)) fun k _ => ?_
  have hcoord : ∀ idx : Fin N,
      Continuous (fun ε : ℝ => Function.update z i₀ (z i₀ + ε • δ) idx k) := by
    intro idx
    by_cases hidx : idx = i₀
    · subst hidx
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    · simp only [Function.update_of_ne hidx]
      exact continuous_const
  exact (hcoord i).mul (hcoord j)

private lemma continuous_trace_gramMatrix_update {N D : ℕ}
    (z : Fin N → Fin D → ℝ) (hz : ∀ i : Fin N, normSq (z i) = 1)
    (i₀ : Fin N) (δ : Fin D → ℝ) :
    Continuous
      (fun ε : ℝ => Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ)))) := by
  have hfn :
      (fun ε : ℝ => Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ)))) =
        fun ε : ℝ => (N : ℝ) + (2 * dot (z i₀) δ) * ε + normSq δ * ε ^ 2 := by
    funext ε
    exact trace_gramMatrix_update z hz i₀ δ ε
  rw [hfn]
  exact (continuous_const.add (continuous_const.mul continuous_id)).add
    (continuous_const.mul (continuous_id.pow 2))

private lemma hasDerivAt_sphereRetract_curve {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z v : E} (hz : ‖z‖ = 1) (htan : inner ℝ z v = 0) :
    let γ : ℝ → E := fun s => (1 / Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2)) • (z + s • v)
    γ 0 = z ∧
    (∀ s : ℝ, ‖γ s‖ = 1) ∧
    HasDerivAt γ v 0 := by
  intro γ
  have h0 : γ 0 = z := by
    simp [γ]
  have hnorm_step : ∀ s : ℝ, ‖z + s • v‖ ^ 2 = 1 + s ^ 2 * ‖v‖ ^ 2 := by
    intro s
    have htan' : inner ℝ v z = 0 := by rw [real_inner_comm, htan]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, hz, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, htan, htan',
      real_inner_self_eq_norm_sq]
    ring
  have hunit : ∀ s : ℝ, ‖γ s‖ = 1 := by
    intro s
    have hpos : 0 < 1 + s ^ 2 * ‖v‖ ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) := Real.sqrt_pos.mpr hpos
    have hns : ‖z + s • v‖ = Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) := by
      have hsq : ‖z + s • v‖ ^ 2 = (Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2)) ^ 2 := by
        rw [hnorm_step s, Real.sq_sqrt (le_of_lt hpos)]
      nlinarith [norm_nonneg (z + s • v), hsqrt_pos]
    dsimp only [γ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsqrt_pos), hns]
    field_simp [ne_of_gt hsqrt_pos]
  have hderiv_rad :
      HasDerivAt (fun s : ℝ => 1 / Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2)) 0 0 := by
    have hpoly : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖v‖ ^ 2) 0 0 := by
      have h1 := hasDerivAt_const (0 : ℝ) (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)
      convert h1.add h2 using 1
      norm_num
    have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2)) 0 0 := by
      have h1 := hpoly.sqrt (by norm_num : (1 : ℝ) + 0 ^ 2 * ‖v‖ ^ 2 ≠ 0)
      convert h1 using 1
      norm_num
    have hdiv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hsqrt (by norm_num)
    convert hdiv using 1
    norm_num
  have hderiv_vec : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    have h1 := hasDerivAt_const (0 : ℝ) z
    have h2 := (hasDerivAt_id (0 : ℝ)).smul_const v
    convert h1.add h2 using 1
    simp
  have hderiv : HasDerivAt γ v 0 := by
    have hsm := hderiv_rad.smul hderiv_vec
    convert hsm using 1
    simp
  exact ⟨h0, hunit, hderiv⟩

private lemma second_deriv_local_strict_min_or_max
    {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ᶠ ε in nhds (0 : ℝ), HasDerivAt f (g ε) ε)
    (hg0 : g 0 = 0)
    (hgc : HasDerivAt g c 0) :
    (0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ → f 0 < f ε) ∧
    (c < 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ → f ε < f 0) := by
  have hmain : ∀ {f₀ g₀ : ℝ → ℝ} {c₀ : ℝ},
      (∀ᶠ ε in nhds (0 : ℝ), HasDerivAt f₀ (g₀ ε) ε) →
      g₀ 0 = 0 → HasDerivAt g₀ c₀ 0 → 0 < c₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ → f₀ 0 < f₀ ε := by
    intro f₀ g₀ c₀ hf₀ hg₀ hgc₀ hc₀
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hf₀
    have hslope := hasDerivAt_iff_tendsto_slope.mp hgc₀
    have hball : Metric.ball c₀ c₀ ∈ nhds c₀ := Metric.ball_mem_nhds c₀ hc₀
    have hev_slope : ∀ᶠ ε in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        slope g₀ 0 ε ∈ Metric.ball c₀ c₀ := hslope hball
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_slope
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev_slope
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ε hε_pos hε_lt => ?_⟩
    have hε_ne : ε ≠ 0 := abs_pos.mp hε_pos
    have hε_lt₁ : |ε| < δ₁ := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_lt₂ : |ε| < δ₂ := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hsign : ∀ t : ℝ, 0 < |t| → |t| < δ₂ → 0 < g₀ t / t := by
      intro t ht_pos ht_lt
      have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
      have hdist : dist t 0 < δ₂ := by simpa [Real.dist_eq] using ht_lt
      have hmem := hδ₂ hdist (Set.mem_compl_singleton_iff.mpr ht_ne)
      rw [Metric.mem_ball, Real.dist_eq] at hmem
      have hslope_eq : slope g₀ 0 t = g₀ t / t := by
        simp [slope, hg₀, div_eq_inv_mul]
      rw [hslope_eq] at hmem
      have habs := abs_lt.mp hmem
      linarith
    rcases lt_or_gt_of_ne hε_ne with hneg | hpos
    · have hcont : ContinuousOn f₀ (Set.Icc ε 0) := by
        intro t ht
        have ht_dist : dist t 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero]
          have hle : |t| ≤ |ε| := by
            rw [abs_of_nonpos ht.2, abs_of_neg hneg]
            linarith [ht.1]
          exact lt_of_le_of_lt hle hε_lt₁
        exact (hδ₁ ht_dist).continuousAt.continuousWithinAt
      have hder : ∀ t ∈ Set.Ioo ε 0, HasDerivAt f₀ (g₀ t) t := by
        intro t ht
        have ht_dist : dist t 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero]
          have hle : |t| ≤ |ε| := by
            rw [abs_of_neg ht.2, abs_of_neg hneg]
            linarith [ht.1]
          exact lt_of_le_of_lt hle hε_lt₁
        exact hδ₁ ht_dist
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope f₀ g₀ hneg hcont hder
      have hξ_neg : ξ < 0 := hξ.2
      have hξ_pos : 0 < |ξ| := abs_pos.mpr (ne_of_lt hξ_neg)
      have hξ_lt₂ : |ξ| < δ₂ := by
        have hle : |ξ| ≤ |ε| := by
          rw [abs_of_neg hξ_neg, abs_of_neg hneg]
          linarith [hξ.1]
        exact lt_of_le_of_lt hle hε_lt₂
      have hq := hsign ξ hξ_pos hξ_lt₂
      have hgξ_neg : g₀ ξ < 0 := by
        have hmul := mul_neg_of_pos_of_neg hq hξ_neg
        rwa [div_mul_cancel₀ _ (ne_of_lt hξ_neg)] at hmul
      have hden_pos : 0 < 0 - ε := by linarith
      have hquot_neg : (f₀ 0 - f₀ ε) / (0 - ε) < 0 := by linarith
      have hnum_neg : f₀ 0 - f₀ ε < 0 := by
        have := (div_lt_iff₀ hden_pos).mp hquot_neg
        linarith
      linarith
    · have hcont : ContinuousOn f₀ (Set.Icc 0 ε) := by
        intro t ht
        have ht_dist : dist t 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero]
          have hle : |t| ≤ |ε| := by
            rw [abs_of_nonneg ht.1, abs_of_pos hpos]
            exact ht.2
          exact lt_of_le_of_lt hle hε_lt₁
        exact (hδ₁ ht_dist).continuousAt.continuousWithinAt
      have hder : ∀ t ∈ Set.Ioo 0 ε, HasDerivAt f₀ (g₀ t) t := by
        intro t ht
        have ht_dist : dist t 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero]
          have hle : |t| ≤ |ε| := by
            rw [abs_of_pos ht.1, abs_of_pos hpos]
            exact le_of_lt ht.2
          exact lt_of_le_of_lt hle hε_lt₁
        exact hδ₁ ht_dist
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope f₀ g₀ hpos hcont hder
      have hξ_pos_val : 0 < ξ := hξ.1
      have hξ_pos : 0 < |ξ| := abs_pos.mpr (ne_of_gt hξ_pos_val)
      have hξ_lt₂ : |ξ| < δ₂ := by
        have hle : |ξ| ≤ |ε| := by
          rw [abs_of_pos hξ_pos_val, abs_of_pos hpos]
          exact le_of_lt hξ.2
        exact lt_of_le_of_lt hle hε_lt₂
      have hq := hsign ξ hξ_pos hξ_lt₂
      have hgξ_pos : 0 < g₀ ξ := by
        have hmul := mul_pos hq hξ_pos_val
        rwa [div_mul_cancel₀ _ (ne_of_gt hξ_pos_val)] at hmul
      have hden_pos : 0 < ε - 0 := by linarith
      have hquot_pos : 0 < (f₀ ε - f₀ 0) / (ε - 0) := by linarith
      have hnum_pos : 0 < f₀ ε - f₀ 0 := by
        have := (lt_div_iff₀ hden_pos).mp hquot_pos
        linarith
      linarith
  refine ⟨fun hc => hmain hf hg0 hgc hc, fun hc => ?_⟩
  have hf_neg : ∀ᶠ ε in nhds (0 : ℝ), HasDerivAt (fun s => -f s) (-g ε) ε :=
    hf.mono fun _ h => h.neg
  have hg0_neg : -g 0 = 0 := by rw [hg0, neg_zero]
  have hgc_neg : HasDerivAt (fun s => -g s) (-c) 0 := hgc.neg
  obtain ⟨δ, hδ_pos, hδ⟩ := hmain hf_neg hg0_neg hgc_neg (neg_pos.mpr hc)
  exact ⟨δ, hδ_pos, fun ε h1 h2 => by linarith [hδ ε h1 h2]⟩

private lemma spectral_nystrom_frob_identities
    {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsHermitian)
    (hpos : 0 < diffusionNystromTrace hK) :
    let γ_Nys := diffusionNystromTrace hK
    let G_Nys := ((N : ℝ) / γ_Nys) • diffusionNystromHalfGram hK
    frobInner K G_Nys = ((N : ℝ) / γ_Nys) * ∑ m : Fin N, (max (hK.eigenvalues m) 0) ^ 2 ∧
    frobSq G_Nys = (((N : ℝ) / γ_Nys) ^ 2) * ∑ m : Fin N, (max (hK.eigenvalues m) 0) ^ 2 ∧
    0 < ∑ m : Fin N, (max (hK.eigenvalues m) 0) ^ 2 := by
  intro γ_Nys G_Nys
  set U : Matrix (Fin N) (Fin N) ℝ := (hK.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUU : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hK.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hK.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hK_spec : K = U * Matrix.diagonal hK.eigenvalues * Uᵀ := by
    have hs := hK.spectral_theorem
    simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hK_conj : Uᵀ * K * U = Matrix.diagonal hK.eigenvalues := by
    calc
      Uᵀ * K * U = Uᵀ * (U * Matrix.diagonal hK.eigenvalues * Uᵀ) * U := by
        conv_lhs => rw [hK_spec]
      _ = (Uᵀ * U) * Matrix.diagonal hK.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hK.eigenvalues := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hHalf_conj :
      Uᵀ * diffusionNystromHalfGram hK * U =
        Matrix.diagonal (fun m => max (hK.eigenvalues m) 0) := by
    unfold diffusionNystromHalfGram spectralMatrix
    calc
      Uᵀ * (U * Matrix.diagonal (fun m => max (hK.eigenvalues m) 0) * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal (fun m => max (hK.eigenvalues m) 0) * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun m => max (hK.eigenvalues m) 0) := by
            rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hortho_inner : ∀ A B : Matrix (Fin N) (Fin N) ℝ,
      frobInner (Uᵀ * A * U) (Uᵀ * B * U) = frobInner A B := by
    intro A B
    have htr_frob : ∀ X Y : Matrix (Fin N) (Fin N) ℝ, frobInner X Y = Matrix.trace (Xᵀ * Y) := by
      intro X Y
      simp only [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      rw [Finset.sum_comm]
    rw [htr_frob, htr_frob]
    have htr : (Uᵀ * A * U)ᵀ = Uᵀ * Aᵀ * U := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htr]
    calc
      Matrix.trace (Uᵀ * Aᵀ * U * (Uᵀ * B * U))
          = Matrix.trace (Uᵀ * Aᵀ * (U * Uᵀ) * B * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᵀ * Aᵀ * B * U) := by rw [hUU, Matrix.mul_one]
      _ = Matrix.trace (U * (Uᵀ * Aᵀ * B)) := Matrix.trace_mul_comm _ U
      _ = Matrix.trace ((U * Uᵀ) * (Aᵀ * B)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Aᵀ * B) := by rw [hUU, Matrix.one_mul]
  have hdiag_inner : ∀ a b : Fin N → ℝ,
      frobInner (Matrix.diagonal a) (Matrix.diagonal b) = ∑ m : Fin N, a m * b m := by
    intro a b
    unfold frobInner
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt : ∀ j : Fin N,
        Matrix.diagonal a i j * Matrix.diagonal b i j = if i = j then a i * b i else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hpt]
    simp
  have hIn : frobInner K G_Nys =
      ((N : ℝ) / γ_Nys) * ∑ m : Fin N, (max (hK.eigenvalues m) 0) ^ 2 := by
    dsimp only [G_Nys]
    rw [frobInner_smul_right', ← hortho_inner K (diffusionNystromHalfGram hK),
      hK_conj, hHalf_conj, hdiag_inner]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases le_or_gt (hK.eigenvalues m) 0 with hle | hgt
    · rw [max_eq_right hle]; ring
    · rw [max_eq_left (le_of_lt hgt), sq]
  have hFr : frobSq G_Nys =
      (((N : ℝ) / γ_Nys) ^ 2) * ∑ m : Fin N, (max (hK.eigenvalues m) 0) ^ 2 := by
    dsimp only [G_Nys]
    rw [frobSq_smul']
    congr 1
    have hself : frobSq (diffusionNystromHalfGram hK) =
        frobInner (diffusionNystromHalfGram hK) (diffusionNystromHalfGram hK) := by
      unfold frobSq frobInner
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    rw [hself, ← hortho_inner, hHalf_conj, hdiag_inner]
    refine Finset.sum_congr rfl fun m _ => (sq _).symm
  have hSumPos : 0 < ∑ m : Fin N, (max (hK.eigenvalues m) 0) ^ 2 := by
    have hex : ∃ m : Fin N, 0 < max (hK.eigenvalues m) 0 := by
      by_contra hall
      push Not at hall
      have hle : diffusionNystromTrace hK ≤ 0 := Finset.sum_nonpos fun m _ => hall m
      linarith
    obtain ⟨m₀, hm₀⟩ := hex
    exact Finset.sum_pos' (fun m _ => sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, sq_pos_of_pos hm₀⟩
  exact ⟨hIn, hFr, hSumPos⟩

private lemma posDef_diffusionNystrom_eq_self
    {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsHermitian) (hpd : K.PosDef) :
    (∀ m : Fin N, 0 < hK.eigenvalues m) ∧
    diffusionNystromHalfGram hK = K ∧
    diffusionNystromTrace hK = K.trace := by
  set U : Matrix (Fin N) (Fin N) ℝ := (hK.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUU : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hK.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hK.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hK_spec : K = U * Matrix.diagonal hK.eigenvalues * Uᵀ := by
    have hs := hK.spectral_theorem
    simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hK_conj : Uᵀ * K * U = Matrix.diagonal hK.eigenvalues := by
    calc
      Uᵀ * K * U = Uᵀ * (U * Matrix.diagonal hK.eigenvalues * Uᵀ) * U := by
        conv_lhs => rw [hK_spec]
      _ = (Uᵀ * U) * Matrix.diagonal hK.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hK.eigenvalues := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hEigPos : ∀ m : Fin N, 0 < hK.eigenvalues m := by
    intro m
    let e : Fin N → ℝ := Pi.single m 1
    let v : Fin N → ℝ := U.mulVec e
    have hv_ne : v ≠ 0 := by
      intro hv
      have he0 : e = 0 := by
        dsimp only [v] at hv
        calc
          e = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec e := by simp
          _ = (Uᵀ * U).mulVec e := by rw [hUtU]
          _ = Uᵀ.mulVec (U.mulVec e) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv, Matrix.mulVec_zero]
      have h1 : e m = 1 := by simp [e]
      rw [he0] at h1
      norm_num at h1
    have hpos : 0 < dotProduct v (K.mulVec v) := by
      simpa [star_trivial] using hpd.dotProduct_mulVec_pos hv_ne
    have hquad : dotProduct v (K.mulVec v) = hK.eigenvalues m := by
      dsimp only [v]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hK_conj]
      simp [e, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    linarith
  have hHalf : diffusionNystromHalfGram hK = K := by
    unfold diffusionNystromHalfGram spectralMatrix
    have hmax : (fun m : Fin N => max (hK.eigenvalues m) 0) = hK.eigenvalues :=
      funext fun m => max_eq_left (le_of_lt (hEigPos m))
    rw [hmax]
    exact hK_spec.symm
  have hTr : diffusionNystromTrace hK = K.trace := by
    unfold diffusionNystromTrace
    have hmax : ∀ m : Fin N, max (hK.eigenvalues m) 0 = hK.eigenvalues m :=
      fun m => max_eq_left (le_of_lt (hEigPos m))
    simp_rw [hmax]
    calc
      ∑ m : Fin N, hK.eigenvalues m = Matrix.trace (Matrix.diagonal hK.eigenvalues) := by
        simp [Matrix.trace_diagonal]
      _ = Matrix.trace (Uᵀ * K * U) := by rw [hK_conj]
      _ = Matrix.trace (U * (Uᵀ * K)) := Matrix.trace_mul_comm _ U
      _ = Matrix.trace ((U * Uᵀ) * K) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace K := by rw [hUU, Matrix.one_mul]
  exact ⟨hEigPos, hHalf, hTr⟩

end PrivateHelpers

/-! ## 1. Family 1 — Multiplicative Coherence Capital ≡ Self-Tuning Nematic & Burg Lohe -/

section Family1

/-- **Theorem 1.1 — Both-Required Vanishing, `selfTuningGamma` Identities, Unit-Sphere Positivity,
Log Factorization, and Saturation Bounds for `spectralCoherenceCapital`.**
Instantiates `capital_both_required` and `capital_le_of_le` on
`C_p(K, z) := capital (alignmentObservable K z) ((participationRatio (gramMatrix z)) ^ p)`:
1. Both-required vanishing: `I_φ = 0 ∨ PR^p = 0 → C_p = 0` (note: on the unit sphere `PR ≥ 1`, so
   the `PR^p = 0` branch only occurs off-sphere where `PR = 0/0 := 0`);
2. Nonpositivity: `alignmentObservable K z ≤ 0 → C_p(K, z) ≤ 0` (since `0 ≤ PR^p` unconditionally);
3. For `0 < N`, `selfTuningGamma p K z = matrixSelfTuningGamma p K (gramMatrix z)`, and under
   `∀ i, normSq (z i) = 1`, `selfTuningGamma p K z = (2 p I_φ PR(gramMatrix z)) / N`;
4. Under `0 < N`, unit sphere (`∀ i, normSq (z i) = 1`), and `0 < alignmentObservable K z`:
   `0 < PR(gramMatrix z)`, `0 < C_p(K, z)`, `log C_p = log I_φ + p log PR`, and for `0 ≤ p`,
   `I_φ ≤ C_p ≤ I_φ · D^p` and `C_p ≤ I_φ · N^p`. -/
theorem coherenceCapital_PR_both_required_and_pos
    {N D : ℕ} (p : ℝ) (K : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → Fin D → ℝ) :
    ((alignmentObservable K z = 0 ∨ (participationRatio (gramMatrix z)) ^ p = 0) →
      spectralCoherenceCapital p K z = 0) ∧
    (alignmentObservable K z ≤ 0 → spectralCoherenceCapital p K z ≤ 0) ∧
    (0 < N → selfTuningGamma p K z = matrixSelfTuningGamma p K (gramMatrix z)) ∧
    (0 < N → (∀ i : Fin N, normSq (z i) = 1) →
      selfTuningGamma p K z =
        (2 * p * alignmentObservable K z * participationRatio (gramMatrix z)) / (N : ℝ)) ∧
    (0 < N → (∀ i : Fin N, normSq (z i) = 1) → 0 < alignmentObservable K z →
      0 < participationRatio (gramMatrix z) ∧
      0 < spectralCoherenceCapital p K z ∧
      Real.log (spectralCoherenceCapital p K z) =
        Real.log (alignmentObservable K z) + p * Real.log (participationRatio (gramMatrix z)) ∧
      (0 ≤ p →
        alignmentObservable K z ≤ spectralCoherenceCapital p K z ∧
        spectralCoherenceCapital p K z ≤ alignmentObservable K z * (D : ℝ) ^ p ∧
        spectralCoherenceCapital p K z ≤ alignmentObservable K z * (N : ℝ) ^ p)) := by
  refine ⟨fun h => capital_both_required h, fun hI => ?_, fun hN => ?_, fun hN hz => ?_,
    fun hN hz hIpos => ?_⟩
  · unfold spectralCoherenceCapital capital
    have hPR_nn : 0 ≤ participationRatio (gramMatrix z) :=
      div_nonneg (sq_nonneg _) (frobSq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg hI (Real.rpow_nonneg hPR_nn p)
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    unfold selfTuningGamma matrixSelfTuningGamma alignmentObservable
    rw [(gram_frobSq_eq_sq_card_mul_nematicCov_frobSq hN z).2]
    by_cases hC0 : frobSq (nematicCov z) = 0
    · simp [hC0]
    · field_simp [hN0, hC0]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    obtain ⟨_, hCpos, _, hPR_C, _⟩ := unit_sphere_participationRatio_bounds hN z hz
    unfold selfTuningGamma
    rw [hPR_C]
    field_simp [hN0, ne_of_gt hCpos]
  · obtain ⟨_, _, _, _, _, hPR_ge1, hPR_leD, hPR_leN, _, _, _⟩ :=
      unit_sphere_participationRatio_bounds hN z hz
    have hPR_pos : 0 < participationRatio (gramMatrix z) := lt_of_lt_of_le zero_lt_one hPR_ge1
    have hrpow_pos : 0 < (participationRatio (gramMatrix z)) ^ p :=
      Real.rpow_pos_of_pos hPR_pos p
    have hCap_pos : 0 < spectralCoherenceCapital p K z := by
      unfold spectralCoherenceCapital capital
      exact mul_pos hIpos hrpow_pos
    have hLog :
        Real.log (spectralCoherenceCapital p K z) =
          Real.log (alignmentObservable K z) +
            p * Real.log (participationRatio (gramMatrix z)) := by
      unfold spectralCoherenceCapital capital
      rw [Real.log_mul (ne_of_gt hIpos) (ne_of_gt hrpow_pos), Real.log_rpow hPR_pos]
    refine ⟨hPR_pos, hCap_pos, hLog, fun hp => ?_⟩
    have hPR_rpow_ge1 : (1 : ℝ) ≤ (participationRatio (gramMatrix z)) ^ p := by
      simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hPR_ge1 hp
    have hPR_rpow_leD : (participationRatio (gramMatrix z)) ^ p ≤ (D : ℝ) ^ p :=
      Real.rpow_le_rpow (le_of_lt hPR_pos) hPR_leD hp
    have hPR_rpow_leN : (participationRatio (gramMatrix z)) ^ p ≤ (N : ℝ) ^ p :=
      Real.rpow_le_rpow (le_of_lt hPR_pos) hPR_leN hp
    have hLo : alignmentObservable K z ≤ spectralCoherenceCapital p K z := by
      unfold spectralCoherenceCapital capital
      nlinarith
    have hHiD : spectralCoherenceCapital p K z ≤ alignmentObservable K z * (D : ℝ) ^ p :=
      capital_le_of_le (le_of_lt hIpos) (le_of_lt hrpow_pos) le_rfl hPR_rpow_leD
    have hHiN : spectralCoherenceCapital p K z ≤ alignmentObservable K z * (N : ℝ) ^ p :=
      capital_le_of_le (le_of_lt hIpos) (le_of_lt hrpow_pos) le_rfl hPR_rpow_leN
    exact ⟨hLo, hHiD, hHiN⟩

/-- **Theorem 1.2 — Exact `K`-Scale Invariance of Multiplicative Coherence Capital.**
For every positive rescaling `0 < c`, `alignmentObservable`, `spectralCoherenceCapital`, and
`selfTuningGamma` are homogeneous of degree `1` in `K`. Under `0 < N`, unit sphere
(`∀ i, normSq (z i) = 1`), and `0 < alignmentObservable K z`, `log C_p(c • K, z) = log c +
log C_p(K, z)` shifts by a `z`-independent constant, and the sitewise directional derivative of
`log C_p` at `ε = 0` is identically invariant under `K ↦ c • K` (zero dependence on `c`). -/
theorem coherenceCapital_PR_scale_invariance
    {N D : ℕ} (p c : ℝ) (hc : 0 < c) (K : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → Fin D → ℝ) :
    alignmentObservable (c • K) z = c * alignmentObservable K z ∧
    spectralCoherenceCapital p (c • K) z = c * spectralCoherenceCapital p K z ∧
    selfTuningGamma p (c • K) z = c * selfTuningGamma p K z ∧
    (0 < N → (∀ i : Fin N, normSq (z i) = 1) → 0 < alignmentObservable K z →
      Real.log (spectralCoherenceCapital p (c • K) z) =
        Real.log c + Real.log (spectralCoherenceCapital p K z) ∧
      ∀ (i₀ : Fin N) (δ : Fin D → ℝ),
        deriv (fun ε : ℝ =>
            Real.log (spectralCoherenceCapital p (c • K) (Function.update z i₀ (z i₀ + ε • δ)))) 0 =
          deriv (fun ε : ℝ =>
            Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))) 0) := by
  have hAlign : alignmentObservable (c • K) z = c * alignmentObservable K z :=
    frobInner_smul_left c K (gramMatrix z)
  have hCap : spectralCoherenceCapital p (c • K) z = c * spectralCoherenceCapital p K z := by
    unfold spectralCoherenceCapital capital
    rw [hAlign]
    ring
  have hGam : selfTuningGamma p (c • K) z = c * selfTuningGamma p K z := by
    unfold selfTuningGamma
    rw [hAlign]
    ring
  refine ⟨hAlign, hCap, hGam, fun hN hz hIpos => ?_⟩
  have hCpos : 0 < spectralCoherenceCapital p K z :=
    (coherenceCapital_PR_both_required_and_pos p K z).2.2.2.2 hN hz hIpos |>.2.1
  have hLog :
      Real.log (spectralCoherenceCapital p (c • K) z) =
        Real.log c + Real.log (spectralCoherenceCapital p K z) := by
    rw [hCap, Real.log_mul (ne_of_gt hc) (ne_of_gt hCpos)]
  refine ⟨hLog, fun i₀ δ => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hGpos : 0 < frobSq (gramMatrix z) :=
    (unit_sphere_participationRatio_bounds hN z hz).2.2.1
  have hTr0 : Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + (0 : ℝ) • δ))) = (N : ℝ) := by
    rw [trace_gramMatrix_update z hz i₀ δ 0]
    ring
  have hevI : ∀ᶠ ε in nhds (0 : ℝ),
      0 < alignmentObservable K (Function.update z i₀ (z i₀ + ε • δ)) := by
    have hcont := (continuous_alignment_update K z i₀ δ).continuousAt (x := (0 : ℝ))
    have h0 : 0 < alignmentObservable K (Function.update z i₀ (z i₀ + (0 : ℝ) • δ)) := by
      simpa using hIpos
    exact hcont.eventually (Ioi_mem_nhds h0)
  have hevG : ∀ᶠ ε in nhds (0 : ℝ),
      0 < frobSq (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
    have hcont := (continuous_frobSq_gramMatrix_update z i₀ δ).continuousAt (x := (0 : ℝ))
    have h0 : 0 < frobSq (gramMatrix (Function.update z i₀ (z i₀ + (0 : ℝ) • δ))) := by
      simpa using hGpos
    exact hcont.eventually (Ioi_mem_nhds h0)
  have hevT : ∀ᶠ ε in nhds (0 : ℝ),
      0 < Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
    have hcont := (continuous_trace_gramMatrix_update z hz i₀ δ).continuousAt (x := (0 : ℝ))
    have h0 : 0 < Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + (0 : ℝ) • δ))) := by
      rw [hTr0]; exact hNpos
    exact hcont.eventually (Ioi_mem_nhds h0)
  have hev_eq :
      (fun ε : ℝ =>
        Real.log (spectralCoherenceCapital p (c • K) (Function.update z i₀ (z i₀ + ε • δ))))
      =ᶠ[nhds (0 : ℝ)]
      (fun ε : ℝ =>
        Real.log c +
          Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))) := by
    filter_upwards [hevI, hevG, hevT] with ε hIε hGε hTε
    have hPRε : 0 < participationRatio (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
      unfold participationRatio
      exact div_pos (sq_pos_of_pos hTε) hGε
    have hCapε : 0 < spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)) := by
      unfold spectralCoherenceCapital capital
      exact mul_pos hIε (Real.rpow_pos_of_pos hPRε p)
    have hScaleε :
        spectralCoherenceCapital p (c • K) (Function.update z i₀ (z i₀ + ε • δ)) =
          c * spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)) := by
      unfold spectralCoherenceCapital capital alignmentObservable
      rw [frobInner_smul_left]
      ring
    rw [hScaleε, Real.log_mul (ne_of_gt hc) (ne_of_gt hCapε)]
  rw [hev_eq.deriv_eq, deriv_const_add']

/-- **Theorem 1.3 — Exact Sitewise Directional Derivative of `log C_p` ≡ Self-Tuning Nematic Lohe.**
For unit-sphere states `z`, `0 < I_φ := alignmentObservable K z`, row-`i₀`-symmetric `K`, and
arbitrary `p : ℝ`, letting `γ_auto := selfTuningGamma p K z` and `C(z) := nematicCov z`:
1. Exact ambient `HasDerivAt` of `ε ↦ log (spectralCoherenceCapital p K (update ...))` at `ε = 0`
   equals
   `(2 / I_φ) ⟨∑_j K_{i₀ j} z_j - γ_auto C(z) z_{i₀}, δ⟩ + (4 p / N) ⟨z_{i₀}, δ⟩`;
2. Along every tangent perturbation `dot (z i₀) δ = 0`, the radial term vanishes and the
   directional derivative equals identically `-(2 / I_φ)` times the directional derivative of
   `nematicLoheEnergy K γ_auto` (`nematicLohe_sitewise_directional_deriv`);
3. The spherical tangent projection of the ambient log-capital gradient equals identically
   `(2 / I_φ) • tangProj (z i₀) ((∑_j K_{i₀ j} z_j) - γ_auto C(z) z_{i₀})`. -/
theorem coherenceCapital_PR_sitewise_directional_deriv_eq_selfTuning_nematic
    {N D : ℕ} (p : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → Fin D → ℝ) (hz : ∀ i : Fin N, normSq (z i) = 1)
    (hIpos : 0 < alignmentObservable K z)
    (i₀ : Fin N) (hK : ∀ j : Fin N, K i₀ j = K j i₀) (δ : Fin D → ℝ) :
    let I_φ := alignmentObservable K z
    let γ_auto := selfTuningGamma p K z
    let g_nem : Fin D → ℝ :=
      (∑ j : Fin N, K i₀ j • z j) - γ_auto • Matrix.mulVec (nematicCov z) (z i₀)
    let g_cap : Fin D → ℝ := (2 / I_φ) • g_nem + (4 * p / (N : ℝ)) • z i₀
    HasDerivAt
      (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))))
      ((2 / I_φ) * dot g_nem δ + (4 * p / (N : ℝ)) * dot (z i₀) δ)
      0 ∧
    (dot (z i₀) δ = 0 →
      HasDerivAt
        (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))))
        ((2 / I_φ) * dot g_nem δ) 0 ∧
      deriv
        (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))))
        0 =
        -(2 / I_φ) *
          deriv (fun ε : ℝ => nematicLoheEnergy K γ_auto (Function.update z i₀ (z i₀ + ε • δ)))
            0) ∧
    tangProj (z i₀) g_cap = (2 / I_φ) • tangProj (z i₀) g_nem := by
  intro I_φ γ_auto g_nem g_cap
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  obtain ⟨_, hCpos, hGpos, _, _, _, _, _, _, _, _⟩ := unit_sphere_participationRatio_bounds hN z hz
  have hGeq : frobSq (gramMatrix z) = ((N : ℝ) ^ 2) * frobSq (nematicCov z) :=
    (gram_frobSq_eq_sq_card_mul_nematicCov_frobSq hN z).2
  have hTr0 : Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + (0 : ℝ) • δ))) = (N : ℝ) := by
    rw [trace_gramMatrix_update z hz i₀ δ 0]
    ring
  have hevI : ∀ᶠ ε in nhds (0 : ℝ),
      0 < alignmentObservable K (Function.update z i₀ (z i₀ + ε • δ)) := by
    have hcont := (continuous_alignment_update K z i₀ δ).continuousAt (x := (0 : ℝ))
    have h0 : 0 < alignmentObservable K (Function.update z i₀ (z i₀ + (0 : ℝ) • δ)) := by
      simpa using hIpos
    exact hcont.eventually (Ioi_mem_nhds h0)
  have hevG : ∀ᶠ ε in nhds (0 : ℝ),
      0 < frobSq (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
    have hcont := (continuous_frobSq_gramMatrix_update z i₀ δ).continuousAt (x := (0 : ℝ))
    have h0 : 0 < frobSq (gramMatrix (Function.update z i₀ (z i₀ + (0 : ℝ) • δ))) := by
      simpa using hGpos
    exact hcont.eventually (Ioi_mem_nhds h0)
  have hevT : ∀ᶠ ε in nhds (0 : ℝ),
      0 < Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
    have hcont := (continuous_trace_gramMatrix_update z hz i₀ δ).continuousAt (x := (0 : ℝ))
    have h0 : 0 < Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + (0 : ℝ) • δ))) := by
      rw [hTr0]; exact hNpos
    exact hcont.eventually (Ioi_mem_nhds h0)
  have hev_log :
      (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))))
      =ᶠ[nhds (0 : ℝ)]
      (fun ε : ℝ =>
        Real.log (alignmentObservable K (Function.update z i₀ (z i₀ + ε • δ))) +
        (2 * p) * Real.log (Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ)))) -
        p * Real.log (frobSq (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))))) := by
    filter_upwards [hevI, hevG, hevT] with ε hIε hGε hTε
    have hPRε : 0 < participationRatio (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
      unfold participationRatio
      exact div_pos (sq_pos_of_pos hTε) hGε
    unfold spectralCoherenceCapital capital
    rw [Real.log_mul (ne_of_gt hIε) (ne_of_gt (Real.rpow_pos_of_pos hPRε p)),
      Real.log_rpow hPRε]
    unfold participationRatio
    rw [Real.log_div (ne_of_gt (sq_pos_of_pos hTε)) (ne_of_gt hGε), Real.log_pow]
    push_cast
    ring
  have hdI : HasDerivAt
      (fun ε : ℝ => Real.log (alignmentObservable K (Function.update z i₀ (z i₀ + ε • δ))))
      ((2 * dot (∑ j : Fin N, K i₀ j • z j) δ) / I_φ) 0 := by
    have h1 := (hasDerivAt_alignment_update K z i₀ hK δ).log (by simpa [I_φ] using ne_of_gt hIpos)
    simpa [I_φ] using h1
  have hdT : HasDerivAt
      (fun ε : ℝ =>
        (2 * p) * Real.log (Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ)))))
      ((2 * p) * ((2 * dot (z i₀) δ) / (N : ℝ))) 0 := by
    have h1 := (hasDerivAt_trace_gramMatrix_update z hz i₀ δ).log (by rw [hTr0]; exact hN0)
    rw [hTr0] at h1
    exact h1.const_mul (2 * p)
  have hdG : HasDerivAt
      (fun ε : ℝ => p * Real.log (frobSq (gramMatrix (Function.update z i₀ (z i₀ + ε • δ)))))
      (p * ((4 * (N : ℝ) * dot (Matrix.mulVec (nematicCov z) (z i₀)) δ) / frobSq (gramMatrix z)))
      0 := by
    have h1 := (hasDerivAt_frobSq_gramMatrix_update z i₀ δ).log (by simpa using ne_of_gt hGpos)
    simpa using h1.const_mul p
  have hdComb := (hdI.add hdT).sub hdG
  have hdMain : HasDerivAt
      (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))))
      ((2 / I_φ) * dot g_nem δ + (4 * p / (N : ℝ)) * dot (z i₀) δ) 0 := by
    refine (hdComb.congr_of_eventuallyEq hev_log).congr_deriv ?_
    dsimp only [g_nem, γ_auto, selfTuningGamma, I_φ]
    rw [dot_sub_left, dot_smul_left, hGeq]
    have hIne : alignmentObservable K z ≠ 0 := ne_of_gt hIpos
    have hCne : frobSq (nematicCov z) ≠ 0 := ne_of_gt hCpos
    field_simp [hN0, hIne, hCne]
    ring
  have hTang : tangProj (z i₀) g_cap = (2 / I_φ) • tangProj (z i₀) g_nem := by
    dsimp only [g_cap]
    rw [tangProj_add', tangProj_smul', tangProj_smul', tangProj_self_zero' (hz i₀),
      smul_zero, add_zero]
  refine ⟨hdMain, fun hδ => ?_, hTang⟩
  have hdTan : HasDerivAt
      (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))))
      ((2 / I_φ) * dot g_nem δ) 0 := by
    convert hdMain using 1
    rw [hδ]
    ring
  have hNem := nematicLohe_sitewise_directional_deriv K γ_auto z i₀ hK δ
  have hEqDeriv :
      deriv
        (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))))
        0 =
        -(2 / I_φ) *
          deriv (fun ε : ℝ => nematicLoheEnergy K γ_auto (Function.update z i₀ (z i₀ + ε • δ)))
            0 := by
    rw [hdTan.deriv, hNem.deriv]
    have hsign :
        dot (-(∑ j : Fin N, K i₀ j • z j) + γ_auto • Matrix.mulVec (nematicCov z) (z i₀)) δ =
          -dot g_nem δ := by
      dsimp only [g_nem]
      rw [dot_add_left, dot_sub_left]
      have hneg : dot (-(∑ j : Fin N, K i₀ j • z j)) δ = -dot (∑ j : Fin N, K i₀ j • z j) δ := by
        have := dot_smul_left (-1 : ℝ) (∑ j : Fin N, K i₀ j • z j) δ
        simpa using this
      rw [hneg]
      ring
    rw [hsign]
    ring
  exact ⟨hdTan, hEqDeriv⟩

/-- **Theorem 1.4 — Exact Spherical Stationarity Equivalence: Coherence Capital ↔ Self-Tuning
Nematic Lohe.**
For unit-sphere states `z`, `0 < alignmentObservable K z`, row-`i₀`-symmetric `K`, and ANY `p : ℝ`,
letting `γ_auto := selfTuningGamma p K z` and `C(z) := nematicCov z`, the following four sitewise
spherical stationarity conditions at `z i₀` are pairwise equivalent:
1. `log (spectralCoherenceCapital p K)` is stationary along every tangent `dot (z i₀) δ = 0`;
2. Literal `spectralCoherenceCapital p K` is stationary along every tangent direction;
3. `nematicLoheEnergy K γ_auto` is stationary along every tangent direction;
4. The Nematic Lohe spherical tangent force vanishes:
   `tangProj (z i₀) ((∑_j K_{i₀ j} z_j) - γ_auto C(z) z_{i₀}) = 0`. -/
theorem coherenceCapital_PR_stationary_iff_selfTuning_nematic
    {N D : ℕ} (p : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → Fin D → ℝ) (hz : ∀ i : Fin N, normSq (z i) = 1)
    (hIpos : 0 < alignmentObservable K z)
    (i₀ : Fin N) (hK : ∀ j : Fin N, K i₀ j = K j i₀) :
    let γ_auto := selfTuningGamma p K z
    let g_nem : Fin D → ℝ :=
      (∑ j : Fin N, K i₀ j • z j) - γ_auto • Matrix.mulVec (nematicCov z) (z i₀)
    ((∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))) 0 = 0) ↔
      (∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))) 0 = 0)) ∧
    ((∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))) 0 = 0) ↔
      (∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          nematicLoheEnergy K γ_auto (Function.update z i₀ (z i₀ + ε • δ))) 0 = 0)) ∧
    ((∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          nematicLoheEnergy K γ_auto (Function.update z i₀ (z i₀ + ε • δ))) 0 = 0) ↔
      tangProj (z i₀) g_nem = 0) := by
  intro γ_auto g_nem
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hCpos : 0 < spectralCoherenceCapital p K z :=
    (coherenceCapital_PR_both_required_and_pos p K z).2.2.2.2 hN hz hIpos |>.2.1
  have hGpos : 0 < frobSq (gramMatrix z) :=
    (unit_sphere_participationRatio_bounds hN z hz).2.2.1
  -- Exact relation `C'(0) = C(0) * (log C)'(0)` for every `δ`
  have hCapDeriv : ∀ δ : Fin D → ℝ,
      deriv (fun ε : ℝ => spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))) 0 =
        spectralCoherenceCapital p K z *
          deriv (fun ε : ℝ =>
            Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))) 0 := by
    intro δ
    have hlog :=
      (coherenceCapital_PR_sitewise_directional_deriv_eq_selfTuning_nematic
        p K z hz hIpos i₀ hK δ).1
    have hTr0 :
        Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + (0 : ℝ) • δ))) = (N : ℝ) := by
      rw [trace_gramMatrix_update z hz i₀ δ 0]; ring
    have hevI : ∀ᶠ ε in nhds (0 : ℝ),
        0 < alignmentObservable K (Function.update z i₀ (z i₀ + ε • δ)) := by
      have hcont := (continuous_alignment_update K z i₀ δ).continuousAt (x := (0 : ℝ))
      exact hcont.eventually (Ioi_mem_nhds (by simpa using hIpos))
    have hevG : ∀ᶠ ε in nhds (0 : ℝ),
        0 < frobSq (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
      have hcont := (continuous_frobSq_gramMatrix_update z i₀ δ).continuousAt (x := (0 : ℝ))
      exact hcont.eventually (Ioi_mem_nhds (by simpa using hGpos))
    have hevT : ∀ᶠ ε in nhds (0 : ℝ),
        0 < Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
      have hcont := (continuous_trace_gramMatrix_update z hz i₀ δ).continuousAt (x := (0 : ℝ))
      have hTpos : 0 < Matrix.trace (gramMatrix (Function.update z i₀ (z i₀ + (0 : ℝ) • δ))) := by
        rw [hTr0]; exact hNpos
      exact hcont.eventually (Ioi_mem_nhds hTpos)
    have hev_exp :
        (fun ε : ℝ => spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))
        =ᶠ[nhds (0 : ℝ)]
        (fun ε : ℝ => Real.exp
          (Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))))) := by
      filter_upwards [hevI, hevG, hevT] with ε hIε hGε hTε
      have hPRε : 0 < participationRatio (gramMatrix (Function.update z i₀ (z i₀ + ε • δ))) := by
        unfold participationRatio
        exact div_pos (sq_pos_of_pos hTε) hGε
      have hCapε : 0 < spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)) := by
        unfold spectralCoherenceCapital capital
        exact mul_pos hIε (Real.rpow_pos_of_pos hPRε p)
      exact (Real.exp_log hCapε).symm
    have hexp : HasDerivAt
        (fun ε : ℝ => spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))
        (Real.exp (Real.log (spectralCoherenceCapital p K
            (Function.update z i₀ (z i₀ + (0 : ℝ) • δ)))) *
          ((2 / alignmentObservable K z) * dot g_nem δ + (4 * p / (N : ℝ)) * dot (z i₀) δ)) 0 :=
      (hlog.exp).congr_of_eventuallyEq hev_exp
    rw [hexp.deriv, hlog.deriv]
    simp only [zero_smul, add_zero, Function.update_eq_self, Real.exp_log hCpos]
    rfl
  have h12 :
      (∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))) 0 = 0) ↔
      (∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ))) 0 = 0) := by
    constructor <;> intro h δ hδ
    · rw [hCapDeriv δ, h δ hδ, mul_zero]
    · have hc := h δ hδ
      rw [hCapDeriv δ] at hc
      exact (mul_eq_zero.mp hc).resolve_left (ne_of_gt hCpos)
  have h13 :
      (∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          Real.log (spectralCoherenceCapital p K (Function.update z i₀ (z i₀ + ε • δ)))) 0 = 0) ↔
      (∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          nematicLoheEnergy K γ_auto (Function.update z i₀ (z i₀ + ε • δ))) 0 = 0) := by
    have hfac_ne : -(2 / alignmentObservable K z) ≠ 0 :=
      neg_ne_zero.mpr (ne_of_gt (div_pos two_pos hIpos))
    constructor <;> intro h δ hδ
    · have hrel :=
        (coherenceCapital_PR_sitewise_directional_deriv_eq_selfTuning_nematic
          p K z hz hIpos i₀ hK δ).2.1 hδ |>.2
      rw [h δ hδ] at hrel
      exact (mul_eq_zero.mp hrel.symm).resolve_left hfac_ne
    · have hrel :=
        (coherenceCapital_PR_sitewise_directional_deriv_eq_selfTuning_nematic
          p K z hz hIpos i₀ hK δ).2.1 hδ |>.2
      rw [hrel, h δ hδ, mul_zero]
  have h34 :
      (∀ δ : Fin D → ℝ, dot (z i₀) δ = 0 →
        deriv (fun ε : ℝ =>
          nematicLoheEnergy K γ_auto (Function.update z i₀ (z i₀ + ε • δ))) 0 = 0) ↔
      tangProj (z i₀) g_nem = 0 := by
    have hnem_eval : ∀ δ : Fin D → ℝ,
        deriv (fun ε : ℝ =>
          nematicLoheEnergy K γ_auto (Function.update z i₀ (z i₀ + ε • δ))) 0 = -dot g_nem δ := by
      intro δ
      rw [(nematicLohe_sitewise_directional_deriv K γ_auto z i₀ hK δ).deriv]
      dsimp only [g_nem]
      rw [dot_add_left, dot_sub_left]
      have hneg : dot (-(∑ j : Fin N, K i₀ j • z j)) δ = -dot (∑ j : Fin N, K i₀ j • z j) δ := by
        have := dot_smul_left (-1 : ℝ) (∑ j : Fin N, K i₀ j • z j) δ
        simpa using this
      rw [hneg]
      ring
    constructor
    · intro h
      have horth : dot (z i₀) (tangProj (z i₀) g_nem) = 0 := by
        rw [dot_comm]
        exact tangProj_orthogonal (z i₀) g_nem (hz i₀)
      have h0 := h (tangProj (z i₀) g_nem) horth
      rw [hnem_eval, ← dot_tangProj_eq_of_orth horth] at h0
      have hns : normSq (tangProj (z i₀) g_nem) = 0 := by
        unfold normSq
        linarith
      exact (normSq_eq_zero_iff _).mp hns
    · intro hzero δ hδ
      rw [hnem_eval, ← dot_tangProj_eq_of_orth hδ, hzero]
      simp [dot]
  exact ⟨h12, h13, h34⟩

/-- **Theorem 1.5 — Exact Self-Tuning Fixed Point of Positive-Spectral Nyström at `p = 1/2`.**
For any symmetric kernel `K` (`hK : K.IsHermitian`, `0 < N`) with positive spectral trace
`γ_Nys := diffusionNystromTrace hK > 0`, the positive-spectral Diffusion Nyström Gram matrix
`G_Nys := (N / γ_Nys) • diffusionNystromHalfGram hK` satisfies:
1. `0 < frobInner K G_Nys` and `0 < frobSq G_Nys`;
2. `matrixSelfTuningGamma p K G_Nys = 2 * p * γ_Nys` for every `p : ℝ`;
3. At `p = 1 / 2`, `matrixSelfTuningGamma (1 / 2) K G_Nys = γ_Nys` identically;
4. Spectrahedron feasibility (`G_Nys.PosSemidef ∧ G_Nys.trace = N`) and unique global minimality
   on `{G | G.PosSemidef ∧ G.trace = N}` of
   `matrixNematicLoheEnergy K (matrixSelfTuningGamma (1 / 2) K G_Nys)`. -/
theorem coherenceCapital_PR_nystrom_selfTuning_fixedPoint
    {N : ℕ} (hN : 0 < N) {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsHermitian)
    (hpos : 0 < diffusionNystromTrace hK) :
    let γ_Nys := diffusionNystromTrace hK
    let G_Nys := ((N : ℝ) / γ_Nys) • diffusionNystromHalfGram hK
    0 < frobInner K G_Nys ∧
    0 < frobSq G_Nys ∧
    (∀ p : ℝ, matrixSelfTuningGamma p K G_Nys = 2 * p * γ_Nys) ∧
    matrixSelfTuningGamma (1 / 2) K G_Nys = γ_Nys ∧
    G_Nys.PosSemidef ∧
    G_Nys.trace = (N : ℝ) ∧
    (∀ G : Matrix (Fin N) (Fin N) ℝ, G.PosSemidef → G.trace = (N : ℝ) →
      matrixNematicLoheEnergy K (matrixSelfTuningGamma (1 / 2) K G_Nys) G_Nys ≤
        matrixNematicLoheEnergy K (matrixSelfTuningGamma (1 / 2) K G_Nys) G ∧
      (matrixNematicLoheEnergy K (matrixSelfTuningGamma (1 / 2) K G_Nys) G =
        matrixNematicLoheEnergy K (matrixSelfTuningGamma (1 / 2) K G_Nys) G_Nys ↔
        G = G_Nys)) := by
  intro γ_Nys G_Nys
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hγ0 : γ_Nys ≠ 0 := ne_of_gt hpos
  obtain ⟨hIn, hFr, hSumPos⟩ := spectral_nystrom_frob_identities hK hpos
  have hInPos : 0 < frobInner K G_Nys := by
    rw [hIn]
    exact mul_pos (div_pos hNpos hpos) hSumPos
  have hFrPos : 0 < frobSq G_Nys := by
    rw [hFr]
    exact mul_pos (sq_pos_of_pos (div_pos hNpos hpos)) hSumPos
  have hGamma : ∀ p : ℝ, matrixSelfTuningGamma p K G_Nys = 2 * p * γ_Nys := by
    intro p
    unfold matrixSelfTuningGamma
    rw [hIn, hFr]
    have hS0 : (∑ m : Fin N, (max (hK.eigenvalues m) 0) ^ 2) ≠ 0 := ne_of_gt hSumPos
    dsimp only [γ_Nys]
    field_simp [hN0, hγ0, hS0]
  have hHalf : matrixSelfTuningGamma (1 / 2) K G_Nys = γ_Nys := by
    rw [hGamma (1 / 2)]
    ring
  have hNys := nematicLohe_eq_diffusionNystrom_half_at_trace_gamma hN hK hpos
  have hPSD : G_Nys.PosSemidef := hNys.2.2.1
  have hTr : G_Nys.trace = (N : ℝ) := hNys.2.2.2.1
  have hMin := hNys.2.2.2.2.1
  refine ⟨hInPos, hFrPos, hGamma, hHalf, hPSD, hTr, fun G hGPSD htr => ?_⟩
  rw [hHalf]
  exact hMin G hGPSD htr

/-- **Theorem 1.6 — Exact Second Variation & Dimensionless Fiedler Instability of Rank-1 Collapse.**
On any symmetric `d`-regular kernel `K` (`0 < N`, `0 < d`), orthonormal plane `u, v : Fin D → ℝ`,
and nonzero centered mode `w : Fin N → ℝ` (`∑_i w_i = 0`, `0 < normSq w`) with Rayleigh quotient
`lam₂ := dotProduct w (K.mulVec w) / normSq w`, let
`z_pert ε i := Real.cos (ε * w i) • u + Real.sin (ε * w i) • v`. Then:
1. `z_pert ε` stays exactly on the unit sphere (`∀ ε i, normSq (z_pert ε i) = 1`);
2. At rank-1 collapse `ε = 0`, `I_φ = N d`, `PR = 1`, and `C_p = N d`;
3. `ε = 0` is a first-order stationary point of `log C_p(K, z_pert ε)`;
4. Exact second derivative at `ε = 0`:
   `HasDerivAt (deriv (fun ε => log (C_p K (z_pert ε))))`
   `((2 * normSq w / N) * (2 p - (d - lam₂) / d)) 0`;
5. Whenever `(d - lam₂) / d < 2 p`, rank-1 collapse is STRICTLY DESTABILIZED along `w`
   (`∃ δ > 0, ∀ ε, 0 < |ε| < δ → C_p(0) < C_p(ε)`); conversely, whenever `2 p < (d - lam₂) / d`,
   rank-1 collapse is locally stable along `w`;
6. At literal `p = 1`, EVERY mode with `-d < lam₂` (in particular every `0 ≤ lam₂`) satisfies
   strict local destabilization `∃ δ > 0, ∀ ε, 0 < |ε| < δ → C_p(0) < C_p(ε)` with zero `γ`. -/
theorem coherenceCapital_PR_fiedler_instability
    {N D : ℕ} (hN : 0 < N) (p d : ℝ) (hd : 0 < d)
    (K : Matrix (Fin N) (Fin N) ℝ)
    (hKsymm : ∀ i j : Fin N, K i j = K j i)
    (hKreg : ∀ i : Fin N, (∑ j : Fin N, K i j) = d)
    (u v : Fin D → ℝ) (hu : normSq u = 1) (hv : normSq v = 1) (huv : dot u v = 0)
    (w : Fin N → ℝ) (hw_sum : (∑ i : Fin N, w i) = 0) (hw_pos : 0 < normSq w) :
    let lam₂ : ℝ := dotProduct w (K.mulVec w) / normSq w
    let z_pert : ℝ → Fin N → Fin D → ℝ :=
      fun ε i => Real.cos (ε * w i) • u + Real.sin (ε * w i) • v
    (∀ (ε : ℝ) (i : Fin N), normSq (z_pert ε i) = 1) ∧
    alignmentObservable K (z_pert 0) = (N : ℝ) * d ∧
    participationRatio (gramMatrix (z_pert 0)) = 1 ∧
    spectralCoherenceCapital p K (z_pert 0) = (N : ℝ) * d ∧
    HasDerivAt (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (z_pert ε))) 0 0 ∧
    HasDerivAt
      (deriv (fun ε : ℝ => Real.log (spectralCoherenceCapital p K (z_pert ε))))
      ((2 * normSq w / (N : ℝ)) * (2 * p - (d - lam₂) / d)) 0 ∧
    ((d - lam₂) / d < 2 * p →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        spectralCoherenceCapital p K (z_pert 0) < spectralCoherenceCapital p K (z_pert ε)) ∧
    (2 * p < (d - lam₂) / d →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        spectralCoherenceCapital p K (z_pert ε) < spectralCoherenceCapital p K (z_pert 0)) ∧
    (p = 1 → -d < lam₂ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        spectralCoherenceCapital p K (z_pert 0) < spectralCoherenceCapital p K (z_pert ε)) := by
  intro lam₂ z_pert
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hd0 : d ≠ 0 := ne_of_gt hd
  -- Step 1: exact Gram entries `⟨z_pert ε i, z_pert ε j⟩ = cos(ε (w i - w j))`
  have hdot_pert : ∀ (ε : ℝ) (i j : Fin N),
      dot (z_pert ε i) (z_pert ε j) = Real.cos (ε * (w i - w j)) := by
    intro ε i j
    dsimp only [z_pert]
    rw [dot_add_left, dot_add_right, dot_add_right,
      dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right]
    have huu : dot u u = 1 := hu
    have hvv : dot v v = 1 := hv
    have hvu : dot v u = 0 := by rw [dot_comm, huv]
    rw [huu, hvv, huv, hvu]
    have hsub : ε * (w i - w j) = ε * w i - ε * w j := by ring
    rw [hsub, Real.cos_sub]
    ring
  have hunit : ∀ (ε : ℝ) (i : Fin N), normSq (z_pert ε i) = 1 := by
    intro ε i
    unfold normSq
    rw [hdot_pert ε i i, sub_self, mul_zero, Real.cos_zero]
  -- Define smooth scalar observables `I(ε) = I_φ(z_pert ε)` and `F(ε) = ‖G(z_pert ε)‖_F²`
  let I_fn : ℝ → ℝ := fun ε => ∑ i : Fin N, ∑ j : Fin N, K i j * Real.cos (ε * (w i - w j))
  let I' : ℝ → ℝ :=
    fun ε => ∑ i : Fin N, ∑ j : Fin N, -(K i j * (w i - w j) * Real.sin (ε * (w i - w j)))
  let F_fn : ℝ → ℝ := fun ε => ∑ i : Fin N, ∑ j : Fin N, (Real.cos (ε * (w i - w j))) ^ 2
  let F' : ℝ → ℝ := fun ε => ∑ i : Fin N, ∑ j : Fin N,
    -(2 * (w i - w j) * Real.cos (ε * (w i - w j)) * Real.sin (ε * (w i - w j)))
  have hI_eq : ∀ ε : ℝ, alignmentObservable K (z_pert ε) = I_fn ε := by
    intro ε
    unfold alignmentObservable frobInner gramMatrix
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [hdot_pert]
  have hF_eq : ∀ ε : ℝ, frobSq (gramMatrix (z_pert ε)) = F_fn ε := by
    intro ε
    unfold frobSq gramMatrix
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [hdot_pert]
  have hI0 : I_fn 0 = (N : ℝ) * d := by
    simp only [I_fn, zero_mul, Real.cos_zero, mul_one, hKreg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hF0 : F_fn 0 = (N : ℝ) ^ 2 := by
    simp only [F_fn, zero_mul, Real.cos_zero, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hI_base : alignmentObservable K (z_pert 0) = (N : ℝ) * d := by rw [hI_eq 0, hI0]
  have hPR_base : participationRatio (gramMatrix (z_pert 0)) = 1 := by
    have hPR_G := (unit_sphere_participationRatio_bounds hN (z_pert 0) (hunit 0)).2.2.2.2.1
    rw [hPR_G, hF_eq 0, hF0, div_self (pow_ne_zero 2 hN0)]
  have hCap_base : spectralCoherenceCapital p K (z_pert 0) = (N : ℝ) * d := by
    unfold spectralCoherenceCapital capital
    rw [hI_base, hPR_base, Real.one_rpow, mul_one]
  -- Derivatives of `I_fn` and `F_fn`
  have hId : ∀ ε : ℝ, HasDerivAt I_fn (I' ε) ε := by
    intro ε
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => t * (w i - w j)) (w i - w j) ε := by
      simpa using (hasDerivAt_id ε).mul_const (w i - w j)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * (w i - w j)))
        (-Real.sin (ε * (w i - w j)) * (w i - w j)) ε :=
      hlin.cos
    convert hcos.const_mul (K i j) using 1
    ring
  have hFd : ∀ ε : ℝ, HasDerivAt F_fn (F' ε) ε := by
    intro ε
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => t * (w i - w j)) (w i - w j) ε := by
      simpa using (hasDerivAt_id ε).mul_const (w i - w j)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * (w i - w j)))
        (-Real.sin (ε * (w i - w j)) * (w i - w j)) ε :=
      hlin.cos
    convert hcos.pow 2 using 1
    ring
  -- Second derivatives at `ε = 0`
  have hI'0 : I' 0 = 0 := by simp [I']
  have hF'0 : F' 0 = 0 := by simp [F']
  have hQuad_K :
      ∑ i : Fin N, ∑ j : Fin N, K i j * (w i - w j) ^ 2 = 2 * (d - lam₂) * normSq w := by
    have hpt : ∀ i j : Fin N,
        K i j * (w i - w j) ^ 2 =
          K i j * (w i) ^ 2 + K i j * (w j) ^ 2 - 2 * (w i * (K i j * w j)) := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hS1 : (∑ i : Fin N, ∑ j : Fin N, K i j * (w i) ^ 2) = d * normSq w := by
      have hinner : ∀ i : Fin N, (∑ j : Fin N, K i j * (w i) ^ 2) = d * (w i) ^ 2 := by
        intro i
        rw [← Finset.sum_mul, hKreg i]
      simp_rw [hinner, ← Finset.mul_sum, normSq_eq_sum_sq]
    have hS2 : (∑ i : Fin N, ∑ j : Fin N, K i j * (w j) ^ 2) = d * normSq w := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin N, (∑ i : Fin N, K i j * (w j) ^ 2) = d * (w j) ^ 2 := by
        intro j
        have hcol : (∑ i : Fin N, K i j) = d := by
          have : (∑ i : Fin N, K i j) = ∑ i : Fin N, K j i :=
            Finset.sum_congr rfl fun i _ => hKsymm i j
          rw [this, hKreg j]
        rw [← Finset.sum_mul, hcol]
      simp_rw [hinner, ← Finset.mul_sum, normSq_eq_sum_sq]
    have hS3 : (∑ i : Fin N, ∑ j : Fin N, 2 * (w i * (K i j * w j))) = 2 * (lam₂ * normSq w) := by
      have hdot : dotProduct w (K.mulVec w) = ∑ i : Fin N, ∑ j : Fin N, w i * (K i j * w j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hlam : lam₂ * normSq w = dotProduct w (K.mulVec w) :=
        div_mul_cancel₀ _ (ne_of_gt hw_pos)
      rw [hlam, hdot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hS1, hS2, hS3]
    ring
  have hQuad_1 : ∑ i : Fin N, ∑ j : Fin N, (w i - w j) ^ 2 = 2 * (N : ℝ) * normSq w := by
    have hpt : ∀ i j : Fin N, (w i - w j) ^ 2 = (w i) ^ 2 + (w j) ^ 2 - 2 * (w i * w j) :=
      fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hS1 : (∑ i : Fin N, ∑ _j : Fin N, (w i) ^ 2) = (N : ℝ) * normSq w := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, normSq_eq_sum_sq]
    have hS2 : (∑ _i : Fin N, ∑ j : Fin N, (w j) ^ 2) = (N : ℝ) * normSq w := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        normSq_eq_sum_sq]
    have hS3 : (∑ i : Fin N, ∑ j : Fin N, 2 * (w i * w j)) = 0 := by
      have : ∀ i : Fin N, (∑ j : Fin N, 2 * (w i * w j)) = 2 * w i * ∑ j : Fin N, w j := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, hw_sum, mul_zero, Finset.sum_const_zero]
    rw [hS1, hS2, hS3]
    ring
  have hI'' : HasDerivAt I' (-(2 * (d - lam₂) * normSq w)) 0 := by
    have hraw : HasDerivAt I'
        (∑ i : Fin N, ∑ j : Fin N, -(K i j * (w i - w j) ^ 2)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => t * (w i - w j)) (w i - w j) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w i - w j)
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * (w i - w j)))
          (Real.cos (0 * (w i - w j)) * (w i - w j)) 0 :=
        hlin.sin
      have hmul := (hsin.const_mul (K i j * (w i - w j))).fun_neg
      convert hmul using 1
      simp only [zero_mul, Real.cos_zero, one_mul]
      ring
    convert hraw using 1
    simp only [Finset.sum_neg_distrib, hQuad_K]
  have hF'' : HasDerivAt F' (-(4 * (N : ℝ) * normSq w)) 0 := by
    have hraw : HasDerivAt F' (∑ i : Fin N, ∑ j : Fin N, -(2 * (w i - w j) ^ 2)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => t * (w i - w j)) (w i - w j) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w i - w j)
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * (w i - w j)))
          (-Real.sin (0 * (w i - w j)) * (w i - w j)) 0 :=
        hlin.cos
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * (w i - w j)))
          (Real.cos (0 * (w i - w j)) * (w i - w j)) 0 :=
        hlin.sin
      have hprod := ((hcos.fun_mul hsin).const_mul (2 * (w i - w j))).fun_neg
      have hfn :
          (fun t : ℝ => -(2 * (w i - w j) * Real.cos (t * (w i - w j)) *
            Real.sin (t * (w i - w j)))) =
          fun t : ℝ => -(2 * (w i - w j) *
            (Real.cos (t * (w i - w j)) * Real.sin (t * (w i - w j)))) := by
        funext t; ring
      rw [hfn]
      convert hprod using 1
      simp only [zero_mul, Real.sin_zero, Real.cos_zero]
      ring
    convert hraw using 1
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, hQuad_1]
    ring
  -- Smooth first derivative `g(ε) = I'(ε)/I(ε) - p F'(ε)/F(ε)` of `log C_p` near `ε = 0`
  let f_log : ℝ → ℝ := fun ε => Real.log (spectralCoherenceCapital p K (z_pert ε))
  let g_log : ℝ → ℝ := fun ε => I' ε / I_fn ε - p * (F' ε / F_fn ε)
  have hI_pos0 : 0 < I_fn 0 := by rw [hI0]; exact mul_pos hNpos hd
  have hF_pos0 : 0 < F_fn 0 := by rw [hF0]; exact sq_pos_of_pos hNpos
  have hevI : ∀ᶠ ε in nhds (0 : ℝ), 0 < I_fn ε :=
    (hId 0).continuousAt.eventually (Ioi_mem_nhds hI_pos0)
  have hevF : ∀ᶠ ε in nhds (0 : ℝ), 0 < F_fn ε :=
    (hFd 0).continuousAt.eventually (Ioi_mem_nhds hF_pos0)
  have hev_f_eq : ∀ᶠ ε in nhds (0 : ℝ),
      f_log ε = Real.log (I_fn ε) + 2 * p * Real.log (N : ℝ) - p * Real.log (F_fn ε) := by
    filter_upwards [hevI, hevF] with ε hIε hFε
    have hPR_G := (unit_sphere_participationRatio_bounds hN (z_pert ε) (hunit ε)).2.2.2.2.1
    have hPR_pos : 0 < participationRatio (gramMatrix (z_pert ε)) := by
      rw [hPR_G, hF_eq ε]
      exact div_pos (sq_pos_of_pos hNpos) hFε
    dsimp only [f_log]
    unfold spectralCoherenceCapital capital
    rw [hI_eq ε, Real.log_mul (ne_of_gt hIε) (ne_of_gt (Real.rpow_pos_of_pos hPR_pos p)),
      Real.log_rpow hPR_pos, hPR_G, hF_eq ε,
      Real.log_div (ne_of_gt (sq_pos_of_pos hNpos)) (ne_of_gt hFε), Real.log_pow]
    push_cast
    ring
  have hev_fderiv : ∀ᶠ ε in nhds (0 : ℝ), HasDerivAt f_log (g_log ε) ε := by
    filter_upwards [hev_f_eq.eventually_nhds, hevI, hevF] with ε hloc hIε hFε
    have h1 := (hId ε).log (ne_of_gt hIε)
    have h2 := hasDerivAt_const ε (2 * p * Real.log (N : ℝ))
    have h3 := ((hFd ε).log (ne_of_gt hFε)).const_mul p
    have hcomb := (h1.add h2).sub h3
    refine (hcomb.congr_of_eventuallyEq hloc).congr_deriv ?_
    dsimp only [g_log]
    ring
  have hg0 : g_log 0 = 0 := by simp [g_log, hI'0, hF'0]
  have hf_at0 : HasDerivAt f_log 0 0 := by
    have h0 := hev_fderiv.self_of_nhds
    rwa [hg0] at h0
  have hg_deriv :
      HasDerivAt g_log ((2 * normSq w / (N : ℝ)) * (2 * p - (d - lam₂) / d)) 0 := by
    have h1 := hI''.div (hId 0) (ne_of_gt hI_pos0)
    have h2 := (hF''.div (hFd 0) (ne_of_gt hF_pos0)).const_mul p
    convert h1.sub h2 using 1
    rw [hI0, hF0, hI'0, hF'0]
    field_simp [hN0, hd0]
    ring
  have hderiv_ev : deriv f_log =ᶠ[nhds (0 : ℝ)] g_log :=
    hev_fderiv.mono fun _ h => h.deriv
  have hf'' :
      HasDerivAt (deriv f_log) ((2 * normSq w / (N : ℝ)) * (2 * p - (d - lam₂) / d)) 0 :=
    hg_deriv.congr_of_eventuallyEq hderiv_ev
  obtain ⟨hMin, hMax⟩ := second_deriv_local_strict_min_or_max hev_fderiv hg0 hg_deriv
  have hCap_pos_ev : ∀ᶠ ε in nhds (0 : ℝ), 0 < spectralCoherenceCapital p K (z_pert ε) := by
    filter_upwards [hevI, hevF] with ε hIε hFε
    have hPR_G := (unit_sphere_participationRatio_bounds hN (z_pert ε) (hunit ε)).2.2.2.2.1
    have hPR_pos : 0 < participationRatio (gramMatrix (z_pert ε)) := by
      rw [hPR_G, hF_eq ε]; exact div_pos (sq_pos_of_pos hNpos) hFε
    unfold spectralCoherenceCapital capital
    rw [hI_eq ε]
    exact mul_pos hIε (Real.rpow_pos_of_pos hPR_pos p)
  have hCap0_pos : 0 < spectralCoherenceCapital p K (z_pert 0) := by
    rw [hCap_base]; exact mul_pos hNpos hd
  have hInstab :
      (d - lam₂) / d < 2 * p →
        ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
          spectralCoherenceCapital p K (z_pert 0) < spectralCoherenceCapital p K (z_pert ε) := by
    intro hlt
    have hc_pos : 0 < (2 * normSq w / (N : ℝ)) * (2 * p - (d - lam₂) / d) :=
      mul_pos (div_pos (mul_pos two_pos hw_pos) hNpos) (by linarith)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hMin hc_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hCap_pos_ev
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ε hε_pos hε_lt => ?_⟩
    have hlog_lt := hδ₁ ε hε_pos (lt_of_lt_of_le hε_lt (min_le_left _ _))
    have hposε := hδ₂ (by simpa [Real.dist_eq] using lt_of_lt_of_le hε_lt (min_le_right _ _))
    exact (Real.log_lt_log_iff hCap0_pos hposε).mp hlog_lt
  have hStab :
      2 * p < (d - lam₂) / d →
        ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
          spectralCoherenceCapital p K (z_pert ε) < spectralCoherenceCapital p K (z_pert 0) := by
    intro hlt
    have hc_neg : (2 * normSq w / (N : ℝ)) * (2 * p - (d - lam₂) / d) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (mul_pos two_pos hw_pos) hNpos) (by linarith)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hMax hc_neg
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hCap_pos_ev
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ε hε_pos hε_lt => ?_⟩
    have hlog_lt := hδ₁ ε hε_pos (lt_of_lt_of_le hε_lt (min_le_left _ _))
    have hposε := hδ₂ (by simpa [Real.dist_eq] using lt_of_lt_of_le hε_lt (min_le_right _ _))
    exact (Real.log_lt_log_iff hposε hCap0_pos).mp hlog_lt
  have hP1 :
      p = 1 → -d < lam₂ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
          spectralCoherenceCapital p K (z_pert 0) < spectralCoherenceCapital p K (z_pert ε) := by
    intro hp hgt
    apply hInstab
    rw [hp, div_lt_iff₀ hd]
    linarith
  exact ⟨hunit, hI_base, hPR_base, hCap_base, hf_at0, hf'', hInstab, hStab, hP1⟩

/-- **Theorem 1.7 — Burg Log-Det Multiplicative Coherence Capital Bridge.**
For exponential alignment `I_exp = exp (β * alignmentObservable K z)` and ridge-regularized
determinant volume richness `ρ_Burg = (det (uncenteredScatter z + ε • 1))^α` (`0 < ε`):
1. `S := uncenteredScatter z + ε • 1` is `PosDef` with strictly positive determinant;
2. `0 < capital I_exp ρ_Burg`;
3. `Real.log (capital I_exp ρ_Burg) = -burgLogDetFreeEnergy K z β α ε`
   `= β * alignmentObservable K z + α * Real.log (det S)`;
4. For `0 < N`, `uncenteredScatter z = (N : ℝ) • nematicCov z`;
5. For any causal stream `z_seq : ℕ → Fin D → ℝ` and horizon `T : ℕ`,
   `uncenteredScatter (fun i : Fin T => z_seq i.val) + ε • 1 = causalGramSum ε z_seq T`. -/
theorem coherenceCapital_Burg_log_eq_neg_burgEnergy
    {N D : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → Fin D → ℝ)
    (β α ε : ℝ) (hε : 0 < ε) :
    let S := uncenteredScatter z + ε • (1 : Matrix (Fin D) (Fin D) ℝ)
    S.PosDef ∧
    0 < Matrix.det S ∧
    0 < capital (Real.exp (β * alignmentObservable K z)) ((Matrix.det S) ^ α) ∧
    Real.log (capital (Real.exp (β * alignmentObservable K z)) ((Matrix.det S) ^ α)) =
      -burgLogDetFreeEnergy K z β α ε ∧
    Real.log (capital (Real.exp (β * alignmentObservable K z)) ((Matrix.det S) ^ α)) =
      β * alignmentObservable K z + α * Real.log (Matrix.det S) ∧
    (0 < N → uncenteredScatter z = (N : ℝ) • nematicCov z) ∧
    (∀ (z_seq : ℕ → Fin D → ℝ) (T : ℕ),
      uncenteredScatter (fun i : Fin T => z_seq i.val) + ε • (1 : Matrix (Fin D) (Fin D) ℝ) =
        causalGramSum ε z_seq T) := by
  intro S
  have hPD : S.PosDef := by
    dsimp only [S]
    rw [add_comm]
    exact (Matrix.PosDef.one.smul hε).add_posSemidef (uncenteredScatter_posSemidef z)
  have hDetPos : 0 < Matrix.det S := hPD.det_pos
  have hExpPos : 0 < Real.exp (β * alignmentObservable K z) := Real.exp_pos _
  have hRpowPos : 0 < (Matrix.det S) ^ α := Real.rpow_pos_of_pos hDetPos α
  have hCapPos : 0 < capital (Real.exp (β * alignmentObservable K z)) ((Matrix.det S) ^ α) := by
    unfold capital
    exact mul_pos hExpPos hRpowPos
  have hLog :
      Real.log (capital (Real.exp (β * alignmentObservable K z)) ((Matrix.det S) ^ α)) =
        β * alignmentObservable K z + α * Real.log (Matrix.det S) := by
    unfold capital
    rw [Real.log_mul (ne_of_gt hExpPos) (ne_of_gt hRpowPos), Real.log_exp, Real.log_rpow hDetPos]
  have hNegBurg :
      Real.log (capital (Real.exp (β * alignmentObservable K z)) ((Matrix.det S) ^ α)) =
        -burgLogDetFreeEnergy K z β α ε := by
    rw [hLog]
    unfold burgLogDetFreeEnergy
    dsimp only [S]
    ring
  have hCov : 0 < N → uncenteredScatter z = (N : ℝ) • nematicCov z := by
    intro hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    ext k l
    simp only [uncenteredScatter, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, nematicCov]
    field_simp [hN0]
  have hCausal : ∀ (z_seq : ℕ → Fin D → ℝ) (T : ℕ),
      uncenteredScatter (fun i : Fin T => z_seq i.val) + ε • (1 : Matrix (Fin D) (Fin D) ℝ) =
        causalGramSum ε z_seq T := by
    intro z_seq T
    unfold uncenteredScatter causalGramSum
    rw [add_comm, Fin.sum_univ_eq_sum_range (fun t => Matrix.vecMulVec (z_seq t) (z_seq t)) T]
  exact ⟨hPD, hDetPos, hCapPos, hNegBurg, hLog, hCov, hCausal⟩

end Family1

/-! ## 2. Family 2 — Unified Lyapunov Folding on `Ascent`, `MotherSpine` & `SpineSU2` -/

section Family2

/-- **Theorem 2.1 — Abstract Gradient-Flow Lyapunov Descent ⟹ Certified Reserve-Capital Ascent.**
For any potential `H : F → ℝ` on a real Hilbert space `F`, trajectory `φ : ℝ → F`, gradient field
`g : ℝ → F`, ceiling `ceil`, and fixed richness `ρ`:
1. Pointwise at `t` where `HasGradientAt H (g t) (φ t)` and `HasDerivAt φ (-g t) t`:
   `HasDerivAt (H ∘ φ) (-‖g t‖²) t`, `deriv (H ∘ φ) t ≤ 0`,
   `HasDerivAt (energyReserveCapital H ceil ρ ∘ φ) (ρ * ‖g t‖²) t`, and for `0 ≤ ρ`,
   `0 ≤ deriv (energyReserveCapital H ceil ρ ∘ φ) t` (strict when `0 < ρ` and `g t ≠ 0`);
2. On any interval `[t₀, t₁]` (`t₀ ≤ t₁`) where the gradient flow holds and `0 ≤ ρ`:
   `H (φ t₁) ≤ H (φ t₀)`, `CapitalLegal (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁)`,
   `0 ≤ production (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁)`, and
   `legalityGate (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁) = φ t₁`. -/
theorem gradientFlow_energyReserve_capital_ascent_and_legal
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (H : F → ℝ) (φ g : ℝ → F) (ceil ρ : ℝ) :
    (∀ t : ℝ, HasGradientAt H (g t) (φ t) → HasDerivAt φ (-g t) t →
      HasDerivAt (fun s => H (φ s)) (-‖g t‖ ^ 2) t ∧
      deriv (fun s => H (φ s)) t ≤ 0 ∧
      HasDerivAt (fun s => energyReserveCapital H ceil ρ (φ s)) (ρ * ‖g t‖ ^ 2) t ∧
      (0 ≤ ρ → 0 ≤ deriv (fun s => energyReserveCapital H ceil ρ (φ s)) t) ∧
      (0 < ρ → g t ≠ 0 → 0 < deriv (fun s => energyReserveCapital H ceil ρ (φ s)) t)) ∧
    (∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → 0 ≤ ρ →
      (∀ s ∈ Set.Icc t₀ t₁, HasGradientAt H (g s) (φ s) ∧ HasDerivAt φ (-g s) s) →
      H (φ t₁) ≤ H (φ t₀) ∧
      CapitalLegal (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁) ∧
      0 ≤ production (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁) ∧
      legalityGate (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁) = φ t₁) := by
  have hPt : ∀ t : ℝ, HasGradientAt H (g t) (φ t) → HasDerivAt φ (-g t) t →
      HasDerivAt (fun s => H (φ s)) (-‖g t‖ ^ 2) t ∧
      deriv (fun s => H (φ s)) t ≤ 0 ∧
      HasDerivAt (fun s => energyReserveCapital H ceil ρ (φ s)) (ρ * ‖g t‖ ^ 2) t ∧
      (0 ≤ ρ → 0 ≤ deriv (fun s => energyReserveCapital H ceil ρ (φ s)) t) ∧
      (0 < ρ → g t ≠ 0 → 0 < deriv (fun s => energyReserveCapital H ceil ρ (φ s)) t) := by
    intro t hH hφ
    have hEd := gradientFlow_hasDerivAt hH hφ
    have hEdesc := gradientFlow_descent hH hφ
    have hCd : HasDerivAt (fun s => energyReserveCapital H ceil ρ (φ s)) (ρ * ‖g t‖ ^ 2) t := by
      unfold energyReserveCapital capital
      have hsub := (hasDerivAt_const t ceil).sub hEd
      convert hsub.mul_const ρ using 1
      ring
    refine ⟨hEd, hEdesc, hCd, fun hρ => ?_, fun hρ hg => ?_⟩
    · rw [hCd.deriv]
      exact mul_nonneg hρ (sq_nonneg _)
    · rw [hCd.deriv]
      exact mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hg))
  refine ⟨hPt, fun t₀ t₁ hle hρ hflow => ?_⟩
  have hNegE_mono : MonotoneOn (fun s => -H (φ s)) (Set.Icc t₀ t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁) ?_ ?_ ?_
    · intro s hs
      exact (hPt s (hflow s hs).1 (hflow s hs).2).1.neg.continuousAt.continuousWithinAt
    · intro s hs
      have hmem : s ∈ Set.Icc t₀ t₁ := interior_subset hs
      exact (hPt s (hflow s hmem).1 (hflow s hmem).2).1.neg.differentiableAt.differentiableWithinAt
    · intro s hs
      have hmem : s ∈ Set.Icc t₀ t₁ := interior_subset hs
      have hnd : HasDerivAt (fun τ => -H (φ τ)) (-(-‖g s‖ ^ 2)) s :=
        (hPt s (hflow s hmem).1 (hflow s hmem).2).1.neg
      rw [hnd.deriv]
      have : -(-‖g s‖ ^ 2) = ‖g s‖ ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
  have hE_le : H (φ t₁) ≤ H (φ t₀) := by
    have h := hNegE_mono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    linarith
  have hLegal : CapitalLegal (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁) := by
    unfold CapitalLegal energyReserveCapital capital
    have : ceil - H (φ t₀) ≤ ceil - H (φ t₁) := by linarith
    exact mul_le_mul_of_nonneg_right this hρ
  have hProd : 0 ≤ production (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁) :=
    (production_nonneg_iff_legal _ _ _).2 hLegal
  have hGate : legalityGate (energyReserveCapital H ceil ρ) (φ t₀) (φ t₁) = φ t₁ := by
    unfold legalityGate
    exact if_pos hLegal
  exact ⟨hE_le, hLegal, hProd, hGate⟩

/-- **Theorem 2.2 — Spine-Rooted `MotherSpine` / `SpineSU2` Lohe Descent ⟹ Capital Ascent
(`root := .rooted`).**
Connects `MotherSpine.su2TwistedEnergy` at identity connection `R ≡ 1`, `SpineSU2.su2Energy`,
`SpineSU2.su2Flow`, and `loheRHS` directly to `capital`: for row-`i₀`-symmetric `K : Coupling
(Fin N)`, unit quaternions `q : Fin N → ℍ`, ceiling `ceil`, and richness `ρ`, letting
`v := loheRHS (q i₀) (-(∑ j, Spine.Kr K i₀ j • q j))`:
1. `MotherSpine.su2TwistedEnergy K 1 (ofQuat q hq 1) = SpineSU2.su2Energy K (ofQuat q hq 1)`;
2. `Quaternion.toMatrixℂ (2 • v) = SpineSU2.su2Flow K (ofQuat q hq 1) i₀`;
3. For ANY unit-sphere curve `γ : ℝ → ℍ` perturbing site `i₀` with `γ 0 = q i₀`,
   `∀ s, ‖γ s‖ = 1`, and `HasDerivAt γ v 0`, the instantaneous single-site derivative at `s = 0`
   of `MotherSpine.su2TwistedEnergy` is `-4 ‖v‖²` and of `capital (ceil - SpineSU2.su2Energy ...) ρ`
   is `4 ρ ‖v‖²` (`≥ 0` when `0 ≤ ρ`);
4. Non-vacuity: such a smooth unit-sphere curve `γ` always exists (sphere retraction). -/
theorem su2_lohe_capital_ascent_rate_and_spine_bridge
    {N : ℕ} (K : Coupling (Fin N)) (q : Fin N → ℍ) (hq : ∀ i : Fin N, ‖q i‖ = 1)
    (i₀ : Fin N) (hK : ∀ j : Fin N, K i₀ j = K j i₀) (ceil ρ : ℝ) :
    let v : ℍ := loheRHS (q i₀) (-(∑ j : Fin N, Spine.Kr K i₀ j • q j))
    MotherSpine.su2TwistedEnergy K (fun _ _ => 1) (SpineSU2.ofQuat q hq (fun _ => 1)) =
      SpineSU2.su2Energy K (SpineSU2.ofQuat q hq (fun _ => 1)) ∧
    Quaternion.toMatrixℂ ((2 : ℝ) • v) =
      SpineSU2.su2Flow K (SpineSU2.ofQuat q hq (fun _ => 1)) i₀ ∧
    (∀ (γ : ℝ → ℍ) (hγ_unit : ∀ s : ℝ, ‖γ s‖ = 1),
      γ 0 = q i₀ → HasDerivAt γ v 0 →
      let hq_upd : ∀ (s : ℝ) (i : Fin N), ‖Function.update q i₀ (γ s) i‖ = 1 :=
        fun s i => by by_cases hi : i = i₀ <;> simp [hi, hγ_unit s, hq i]
      HasDerivAt
        (fun s : ℝ => MotherSpine.su2TwistedEnergy K (fun _ _ => 1)
          (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1)))
        (-4 * ‖v‖ ^ 2) 0 ∧
      HasDerivAt
        (fun s : ℝ => capital
          (ceil - SpineSU2.su2Energy K
            (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1))) ρ)
        (4 * ρ * ‖v‖ ^ 2) 0 ∧
      (0 ≤ ρ → 0 ≤ deriv
        (fun s : ℝ => capital
          (ceil - SpineSU2.su2Energy K
            (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1))) ρ) 0)) ∧
    (∃ γ : ℝ → ℍ, γ 0 = q i₀ ∧ (∀ s : ℝ, ‖γ s‖ = 1) ∧ HasDerivAt γ v 0) := by
  intro v
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hzz : inner ℝ (q i₀) (q i₀) = 1 := by
    rw [real_inner_self_eq_norm_sq, hq i₀]; norm_num
  set g_E : ℍ := -(∑ j : Fin N, Spine.Kr K i₀ j • q j)
  have hSpec := nematicLohe_quat_descent_eq_loheRHS_sub_nematic K 0 q hq i₀ hK
  have hGradE :
      HasGradientAt
        (fun x : ℍ => innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) 0 (Function.update q i₀ x))
        g_E (q i₀) := by
    simpa [g_E] using hSpec.1
  have hv_eq : v = -InnerProductSpace.projTangent (q i₀) g_E := by
    dsimp only [v, g_E]
    rw [loheRHS_eq_neg_tangentProj hzz, tangentProj_eq_projTangent]
  have hv_tan : inner ℝ (q i₀) v = 0 := by
    rw [hv_eq, inner_neg_right, InnerProductSpace.inner_projTangent_left_eq_zero (hq i₀) g_E,
      neg_zero]
  have hFlow :
      Quaternion.toMatrixℂ ((2 : ℝ) • v) =
        SpineSU2.su2Flow K (SpineSU2.ofQuat q hq (fun _ => 1)) i₀ := by
    have hProjE : InnerProductSpace.IsConstrainedGradientFor
        (fun x : ℍ => innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) 0 (Function.update q i₀ x))
        (q i₀) (InnerProductSpace.projTangent (q i₀) g_E) := by
      simpa [g_E] using hSpec.2.1
    have h3 := (hSpec.2.2 (InnerProductSpace.projTangent (q i₀) g_E) hProjE).2.2
    have hlohe0 : loheRHS (q i₀) ((0 : ℝ) • innerCovApply q (q i₀)) = 0 := by
      simp [loheRHS, su2Proj]
    rw [hlohe0, smul_zero, map_zero, add_zero] at h3
    rw [hv_eq]
    exact h3
  have hTwist0 :
      MotherSpine.su2TwistedEnergy K (fun _ _ => 1) (SpineSU2.ofQuat q hq (fun _ => 1)) =
        SpineSU2.su2Energy K (SpineSU2.ofQuat q hq (fun _ => 1)) :=
    MotherSpine.su2TwistedEnergy_one_eq_su2Energy K _
  refine ⟨hTwist0, hFlow, fun γ hγ_unit hγ0 hγd => ?_, ?_⟩
  · intro hq_upd
    have hE_eq :
        (fun s : ℝ => SpineSU2.su2Energy K
            (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1))) =
          fun s : ℝ => (4 : ℝ) *
            innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) 0 (Function.update q i₀ (γ s)) := by
      funext s
      have hb := (nematicLoheEnergy_su2Energy_bridge hN K 0
        (Function.update q i₀ (γ s)) (hq_upd s)).1
      linarith
    have hTwist_eq :
        (fun s : ℝ => MotherSpine.su2TwistedEnergy K (fun _ _ => 1)
            (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1))) =
          fun s : ℝ => SpineSU2.su2Energy K
            (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1)) := by
      funext s
      exact MotherSpine.su2TwistedEnergy_one_eq_su2Energy K _
    have hInner_gv : inner ℝ g_E v = -‖v‖ ^ 2 := by
      have hproj := InnerProductSpace.isConstrainedGradient_projTangent (hq i₀) g_E
      have heq := (hproj.2 v hv_tan).symm
      rw [heq, hv_eq, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    have hf_comp :
        HasDerivAt
          (fun s : ℝ => innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) 0
            (Function.update q i₀ (γ s)))
          (-‖v‖ ^ 2) 0 := by
      have hGradE' :
          HasFDerivAt
            (fun x : ℍ => innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) 0
              (Function.update q i₀ x))
            (InnerProductSpace.toDual ℝ ℍ g_E) (γ 0) := by
        rw [hγ0]
        exact hGradE.hasFDerivAt
      have hc := hGradE'.comp_hasDerivAt (0 : ℝ) hγd
      convert hc using 1
      rw [InnerProductSpace.toDual_apply_apply, hInner_gv]
    have hSU2_deriv :
        HasDerivAt
          (fun s : ℝ => SpineSU2.su2Energy K
            (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1)))
          (-4 * ‖v‖ ^ 2) 0 := by
      rw [hE_eq]
      convert hf_comp.const_mul (4 : ℝ) using 1
      ring
    have hTwist_deriv :
        HasDerivAt
          (fun s : ℝ => MotherSpine.su2TwistedEnergy K (fun _ _ => 1)
            (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1)))
          (-4 * ‖v‖ ^ 2) 0 := by
      rw [hTwist_eq]
      exact hSU2_deriv
    have hCap_deriv :
        HasDerivAt
          (fun s : ℝ => capital
            (ceil - SpineSU2.su2Energy K
              (SpineSU2.ofQuat (Function.update q i₀ (γ s)) (hq_upd s) (fun _ => 1))) ρ)
          (4 * ρ * ‖v‖ ^ 2) 0 := by
      unfold capital
      convert ((hasDerivAt_const (0 : ℝ) ceil).sub hSU2_deriv).mul_const ρ using 1
      ring
    refine ⟨hTwist_deriv, hCap_deriv, fun hρ => ?_⟩
    rw [hCap_deriv.deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) hρ) (sq_nonneg _)
  · obtain ⟨h0, hunit, hd⟩ := hasDerivAt_sphereRetract_curve (hq i₀) hv_tan
    exact ⟨_, h0, hunit, hd⟩

/-- **Theorem 2.3 — Spine-Rooted Multiplicative Capital on `SU(2) ≅ S³` (`root := .rooted`).**
On unit-amplitude quaternion `SU(2)` states `q : Fin N → ℍ` (`D = 4`), with row-`i₀`-symmetric
`K : Coupling (Fin N)`, `0 < I_φ := alignmentObservable (Matrix.of (Spine.Kr K)) (quatCoords ∘ q)`,
and arbitrary `p : ℝ`, letting `γ_auto := selfTuningGamma p (Matrix.of (Spine.Kr K)) z`:
1. `spectralCoherenceCapital p` equals
   `capital (-SpineSU2.su2Energy K (ofQuat q hq 1) / 2) ((PR (gramMatrix (quatCoords ∘ q))) ^ p)`;
2. Sitewise `f_cap(x) := log (spectralCoherenceCapital p (Matrix.of (Spine.Kr K)) ...)`
   has ambient Fréchet gradient `g_cap` at `q i₀` and constrained spherical gradient
   `projTangent (q i₀) g_cap` on `S³ ⊂ ℍ`;
3. For every `t : ℍ` satisfying `IsConstrainedGradientFor f_cap (q i₀) t`,
   `t` equals `(2 / I_φ)` times the self-tuning Nematic Lohe spherical descent field, and
   `Quaternion.toMatrixℂ (2 • t)` equals
   `(2 / I_φ) • (SpineSU2.su2Flow K (ofQuat q hq 1) i₀ + toMatrixℂ (2 • loheRHS (q i₀) ...))`. -/
theorem coherenceCapital_PR_quat_ascent_eq_su2Flow_add_nematic
    {N : ℕ} (p : ℝ) (K : Coupling (Fin N))
    (q : Fin N → ℍ) (hq : ∀ i : Fin N, ‖q i‖ = 1)
    (i₀ : Fin N) (hK : ∀ j : Fin N, K i₀ j = K j i₀)
    (hIpos : 0 < alignmentObservable (Matrix.of (Spine.Kr K)) (fun i => quatCoords (q i))) :
    let z : Fin N → Fin 4 → ℝ := fun i => quatCoords (q i)
    let I_φ : ℝ := alignmentObservable (Matrix.of (Spine.Kr K)) z
    let γ_auto : ℝ := selfTuningGamma p (Matrix.of (Spine.Kr K)) z
    let f_cap : ℍ → ℝ := fun x =>
      Real.log (spectralCoherenceCapital p (Matrix.of (Spine.Kr K))
        (fun i => quatCoords (Function.update q i₀ x i)))
    let g_cap : ℍ :=
      (2 / I_φ) • ((∑ j : Fin N, Spine.Kr K i₀ j • q j) - γ_auto • innerCovApply q (q i₀)) +
        (4 * p / (N : ℝ)) • q i₀
    spectralCoherenceCapital p (Matrix.of (Spine.Kr K)) z =
      capital (-SpineSU2.su2Energy K (SpineSU2.ofQuat q hq (fun _ => 1)) / 2)
        ((participationRatio (gramMatrix z)) ^ p) ∧
    HasGradientAt f_cap g_cap (q i₀) ∧
    InnerProductSpace.IsConstrainedGradientFor f_cap (q i₀)
      (InnerProductSpace.projTangent (q i₀) g_cap) ∧
    (∀ t : ℍ, InnerProductSpace.IsConstrainedGradientFor f_cap (q i₀) t →
      t = (2 / I_φ) • (coupledLoheDescentField (Spine.Kr K) q i₀ -
            tangentProj (q i₀) (γ_auto • innerCovApply q (q i₀))) ∧
      Quaternion.toMatrixℂ ((2 : ℝ) • t) =
        (2 / I_φ) •
          (SpineSU2.su2Flow K (SpineSU2.ofQuat q hq (fun _ => 1)) i₀ +
            Quaternion.toMatrixℂ
              ((2 : ℝ) • loheRHS (q i₀) (γ_auto • innerCovApply q (q i₀))))) := by
  intro z I_φ γ_auto f_cap g_cap
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hz : ∀ i : Fin N, normSq (z i) = 1 := fun i => by
    dsimp only [z]; rw [quatCoords_normSq', hq i]; norm_num
  obtain ⟨_, hCpos, hGpos, _, _, _, _, _, _, _, _⟩ := unit_sphere_participationRatio_bounds hN z hz
  have hGeq : frobSq (gramMatrix z) = ((N : ℝ) ^ 2) * frobSq (nematicCov z) :=
    (gram_frobSq_eq_sq_card_mul_nematicCov_frobSq hN z).2
  -- 1. Energy-capital bridge
  have hCap_su2 :
      spectralCoherenceCapital p (Matrix.of (Spine.Kr K)) z =
        capital (-SpineSU2.su2Energy K (SpineSU2.ofQuat q hq (fun _ => 1)) / 2)
          ((participationRatio (gramMatrix z)) ^ p) := by
    have hbridge := (nematicLoheEnergy_su2Energy_bridge hN K 0 q hq).1
    have hI_su2 :
        alignmentObservable (Matrix.of (Spine.Kr K)) z =
          -SpineSU2.su2Energy K (SpineSU2.ofQuat q hq (fun _ => 1)) / 2 := by
      unfold innerNematicLoheEnergy matrixNematicLoheEnergy at hbridge
      rw [innerGram_quat_eq_gramMatrix'] at hbridge
      simp only [zero_div, zero_mul, add_zero] at hbridge
      dsimp only [alignmentObservable, z]
      linarith
    unfold spectralCoherenceCapital
    rw [hI_su2]
  -- 2. Ambient Fréchet gradients of the three polynomial factors on `ℍ`
  let f_I : ℍ → ℝ := fun x =>
    frobInner (Matrix.of (Spine.Kr K)) (innerGram (Function.update q i₀ x))
  let f_F : ℍ → ℝ := fun x => frobSq (innerGram (Function.update q i₀ x))
  let f_T : ℍ → ℝ := fun x => Matrix.trace (innerGram (Function.update q i₀ x))
  have hGrad0 := (nematicLohe_quat_descent_eq_loheRHS_sub_nematic K 0 q hq i₀ hK).1
  have hGrad1 := (nematicLohe_quat_descent_eq_loheRHS_sub_nematic K 1 q hq i₀ hK).1
  have hGrad_I : HasGradientAt f_I ((2 : ℝ) • ∑ j : Fin N, Spine.Kr K i₀ j • q j) (q i₀) := by
    rw [hasGradientAt_iff_hasFDerivAt] at hGrad0 ⊢
    have hfn :
        f_I = fun x => (-2 : ℝ) *
          innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) 0 (Function.update q i₀ x) := by
      funext x
      dsimp only [f_I]
      unfold innerNematicLoheEnergy matrixNematicLoheEnergy
      ring
    rw [hfn]
    convert hGrad0.const_mul (-2 : ℝ) using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply, InnerProductSpace.toDual_apply_apply,
      zero_smul, add_zero, inner_neg_left, real_inner_smul_left, smul_eq_mul]
    ring
  have hGrad_F : HasGradientAt f_F ((4 * (N : ℝ)) • innerCovApply q (q i₀)) (q i₀) := by
    rw [hasGradientAt_iff_hasFDerivAt] at hGrad0 hGrad1 ⊢
    have hfn :
        f_F = fun x => (4 * (N : ℝ)) *
          (innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) 1 (Function.update q i₀ x) -
            innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) 0 (Function.update q i₀ x)) := by
      funext x
      dsimp only [f_F]
      unfold innerNematicLoheEnergy matrixNematicLoheEnergy
      field_simp [hN0]
      ring
    rw [hfn]
    convert (hGrad1.sub hGrad0).const_mul (4 * (N : ℝ)) using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      InnerProductSpace.toDual_apply_apply, zero_smul, one_smul, add_zero, inner_add_left,
      inner_neg_left, real_inner_smul_left, smul_eq_mul]
    ring
  have hGrad_T : HasGradientAt f_T ((2 : ℝ) • q i₀) (q i₀) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfn : f_T = fun x =>
        (∑ i : Fin N, if i = i₀ then (0 : ℝ) else inner ℝ (q i) (q i)) + inner ℝ x x := by
      funext x
      dsimp only [f_T]
      simp only [Matrix.trace, Matrix.diag_apply, innerGram, Matrix.of_apply]
      have hpt : ∀ i : Fin N,
          inner ℝ (Function.update q i₀ x i) (Function.update q i₀ x i) =
            (if i = i₀ then (0 : ℝ) else inner ℝ (q i) (q i)) +
            (if i = i₀ then inner ℝ x x else 0) := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      simp_rw [hpt, Finset.sum_add_distrib]
      simp
    rw [hfn]
    have hself : HasFDerivAt (fun x : ℍ => inner ℝ x x)
        (InnerProductSpace.toDual ℝ ℍ ((2 : ℝ) • q i₀)) (q i₀) := by
      have h1 := (hasFDerivAt_id (q i₀)).inner ℝ (hasFDerivAt_id (q i₀))
      refine h1.congr_fderiv ?_
      ext v
      simp [real_inner_comm v (q i₀)]
      ring
    have hconst : HasFDerivAt
        (fun _ : ℍ => ∑ i : Fin N, if i = i₀ then (0 : ℝ) else inner ℝ (q i) (q i))
        (0 : ℍ →L[ℝ] ℝ) (q i₀) :=
      hasFDerivAt_const _ (q i₀)
    have hadd := hconst.fun_add hself
    simpa only [zero_add] using hadd
  -- Values at `q i₀`
  have hfI0 : f_I (q i₀) = I_φ := by
    dsimp only [f_I, I_φ, alignmentObservable, z]
    rw [Function.update_eq_self, innerGram_quat_eq_gramMatrix']
  have hfF0 : f_F (q i₀) = frobSq (gramMatrix z) := by
    dsimp only [f_F, z]
    rw [Function.update_eq_self, innerGram_quat_eq_gramMatrix']
  have hfT0 : f_T (q i₀) = (N : ℝ) := by
    dsimp only [f_T]
    rw [Function.update_eq_self, innerGram_quat_eq_gramMatrix', (gramMatrix_posSemidef z).2.2]
    simp [hz]
  -- Local log expansion on `nhds (q i₀)`
  have hevI : ∀ᶠ x in nhds (q i₀), 0 < f_I x :=
    hGrad_I.hasFDerivAt.continuousAt.eventually (Ioi_mem_nhds (by rw [hfI0]; exact hIpos))
  have hevF : ∀ᶠ x in nhds (q i₀), 0 < f_F x :=
    hGrad_F.hasFDerivAt.continuousAt.eventually (Ioi_mem_nhds (by rw [hfF0]; exact hGpos))
  have hevT : ∀ᶠ x in nhds (q i₀), 0 < f_T x :=
    hGrad_T.hasFDerivAt.continuousAt.eventually (Ioi_mem_nhds (by rw [hfT0]; exact hNpos))
  have hev_eq :
      f_cap =ᶠ[nhds (q i₀)]
        fun x => Real.log (f_I x) + (2 * p) * Real.log (f_T x) - p * Real.log (f_F x) := by
    filter_upwards [hevI, hevF, hevT] with x hIx hFx hTx
    have hGram_x :
        gramMatrix (fun i => quatCoords (Function.update q i₀ x i)) =
          innerGram (Function.update q i₀ x) := (innerGram_quat_eq_gramMatrix' _).symm
    have hPR_x : 0 < participationRatio (innerGram (Function.update q i₀ x)) := by
      unfold participationRatio
      exact div_pos (sq_pos_of_pos hTx) hFx
    dsimp only [f_cap]
    unfold spectralCoherenceCapital capital alignmentObservable
    rw [hGram_x, Real.log_mul (ne_of_gt hIx) (ne_of_gt (Real.rpow_pos_of_pos hPR_x p)),
      Real.log_rpow hPR_x]
    unfold participationRatio
    rw [Real.log_div (ne_of_gt (sq_pos_of_pos hTx)) (ne_of_gt hFx), Real.log_pow]
    push_cast
    ring
  have hGrad_cap : HasGradientAt f_cap g_cap (q i₀) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdI := hGrad_I.hasFDerivAt.log (by rw [hfI0]; exact ne_of_gt hIpos)
    have hdT := (hGrad_T.hasFDerivAt.log (by rw [hfT0]; exact hN0)).const_mul (2 * p)
    have hdF := (hGrad_F.hasFDerivAt.log (by rw [hfF0]; exact ne_of_gt hGpos)).const_mul p
    have hcomb := ((hdI.add hdT).sub hdF).congr_of_eventuallyEq hev_eq
    convert hcomb using 1
    ext v
    rw [hfI0, hfT0, hfF0, hGeq]
    dsimp only [g_cap, γ_auto, selfTuningGamma, I_φ]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_sub_left, real_inner_smul_left, smul_eq_mul]
    have hIne : alignmentObservable (Matrix.of (Spine.Kr K)) z ≠ 0 := ne_of_gt hIpos
    have hCne : frobSq (nematicCov z) ≠ 0 := ne_of_gt hCpos
    field_simp [hN0, hIne, hCne]
    ring
  have hProj := InnerProductSpace.HasGradientAt.isConstrainedGradient_sphere (hq i₀) hGrad_cap
  refine ⟨hCap_su2, hGrad_cap, hProj, fun t ht => ?_⟩
  have ht_eq : t = InnerProductSpace.projTangent (q i₀) g_cap :=
    isConstrainedGradientFor_unique' ht hProj
  have hNem_spec := nematicLohe_quat_descent_eq_loheRHS_sub_nematic K γ_auto q hq i₀ hK
  set g_nem_q : ℍ := -(∑ j : Fin N, Spine.Kr K i₀ j • q j) + γ_auto • innerCovApply q (q i₀)
  set t_nem : ℍ := InnerProductSpace.projTangent (q i₀) g_nem_q
  have ht_nem_is : InnerProductSpace.IsConstrainedGradientFor
      (fun x => innerNematicLoheEnergy (Matrix.of (Spine.Kr K)) γ_auto (Function.update q i₀ x))
      (q i₀) t_nem := hNem_spec.2.1
  have hzz : inner ℝ (q i₀) (q i₀) = 1 := by
    rw [real_inner_self_eq_norm_sq, hq i₀]; norm_num
  have ht_eq_scaled : t = (2 / I_φ) • (-t_nem) := by
    rw [ht_eq]
    dsimp only [g_cap, t_nem, g_nem_q]
    unfold InnerProductSpace.projTangent
    simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right, hzz,
      mul_one]
    module
  obtain ⟨hNem1, _, hNem3⟩ := hNem_spec.2.2 t_nem ht_nem_is
  have ht_decomp :
      t = (2 / I_φ) • (coupledLoheDescentField (Spine.Kr K) q i₀ -
            tangentProj (q i₀) (γ_auto • innerCovApply q (q i₀))) := by
    rw [ht_eq_scaled, hNem1]
  have ht_mat :
      Quaternion.toMatrixℂ ((2 : ℝ) • t) =
        (2 / I_φ) •
          (SpineSU2.su2Flow K (SpineSU2.ofQuat q hq (fun _ => 1)) i₀ +
            Quaternion.toMatrixℂ
              ((2 : ℝ) • loheRHS (q i₀) (γ_auto • innerCovApply q (q i₀)))) := by
    rw [ht_eq_scaled, smul_comm, map_smul, hNem3]
  exact ⟨ht_decomp, ht_mat⟩

/-- **Theorem 2.4 — Certified Discrete Capital Ascent Traces, Legality Gate Preservation,
and Exact Telescoping Production.**
1. Any finite-horizon capital-monotone trace `run : ℕ → S` (`∀ k < T, C (run k) ≤ C (run (k + 1))`)
   satisfies `CapitalLegal`, `CertifiedStep`, `legalityGate` preservation at every step `k < T`,
   and exact telescoping `∑_{k < T} production C (run k) (run (k + 1)) = C (run T) - C (run 0) ≥ 0`;
2. For ANY proposal stream `proposal : ℕ → S`, the gated trajectory `gatedTrace C s₀ proposal`
   unconditionally satisfies `CertifiedStep` at every `k : ℕ`, global `Monotone`, and exact
   nonnegative telescoping over every horizon `T : ℕ`. -/
theorem discrete_capital_ascent_certified_trace
    {S : Type*} (C : S → ℝ) :
    (∀ (run : ℕ → S) (T : ℕ), (∀ k < T, C (run k) ≤ C (run (k + 1))) →
      (∀ k < T, CapitalLegal C (run k) (run (k + 1)) ∧
        CertifiedStep C (run k) (run (k + 1)) ∧
        legalityGate C (run k) (run (k + 1)) = run (k + 1)) ∧
      (∑ k ∈ Finset.range T, production C (run k) (run (k + 1))) = C (run T) - C (run 0) ∧
      0 ≤ C (run T) - C (run 0) ∧
      C (run 0) ≤ C (run T)) ∧
    (∀ (s₀ : S) (proposal : ℕ → S),
      let tr := gatedTrace C s₀ proposal
      (∀ k : ℕ, CertifiedStep C (tr k) (tr (k + 1))) ∧
      Monotone (fun k : ℕ => C (tr k)) ∧
      ∀ T : ℕ,
        (∑ k ∈ Finset.range T, production C (tr k) (tr (k + 1))) = C (tr T) - C s₀ ∧
        0 ≤ C (tr T) - C s₀) := by
  have hTele : ∀ (run : ℕ → S) (T : ℕ),
      (∑ k ∈ Finset.range T, production C (run k) (run (k + 1))) = C (run T) - C (run 0) := by
    intro run T
    induction T with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      unfold production
      ring
  constructor
  · intro run T hmono
    have hSteps : ∀ k < T, CapitalLegal C (run k) (run (k + 1)) ∧
        CertifiedStep C (run k) (run (k + 1)) ∧
        legalityGate C (run k) (run (k + 1)) = run (k + 1) := by
      intro k hk
      have hleg : CapitalLegal C (run k) (run (k + 1)) := hmono k hk
      exact ⟨hleg, CertifiedStep.commit hleg, by unfold legalityGate; exact if_pos hleg⟩
    have hNonneg : 0 ≤ C (run T) - C (run 0) := by
      rw [← hTele run T]
      exact Finset.sum_nonneg fun k hk =>
        (production_nonneg_iff_legal _ _ _).2 (hmono k (Finset.mem_range.mp hk))
    exact ⟨hSteps, hTele run T, hNonneg, sub_nonneg.mp hNonneg⟩
  · intro s₀ proposal tr
    have hStep : ∀ k : ℕ, CertifiedStep C (tr k) (tr (k + 1)) := by
      intro k
      exact CertifiedStep.commit (legalityGate_capitalLegal C (tr k) (proposal k))
    have hMono : Monotone (fun k : ℕ => C (tr k)) := certifiedTrace_monotone C tr hStep
    refine ⟨hStep, hMono, fun T => ?_⟩
    have h0 : tr 0 = s₀ := rfl
    have hT := hTele tr T
    rw [h0] at hT
    exact ⟨hT, sub_nonneg.mpr (hMono (Nat.zero_le T))⟩

end Family2

/-! ## 3. Family 3 — Thermodynamic Information-Gain Bridge (Thermodynamics & CausalBurgSM) -/

section Family3

/-- **Theorem 3.1 — One-Step Sherman–Morrison Information-Gain Thermodynamic Capital Bound.**
For any `S.PosDef` and vector `z : Fin D → ℝ`, let `I_sm := Real.log (1 + z ⬝ᵥ S⁻¹ *ᵥ z)`. Then:
1. `0 ≤ I_sm` (strictly `0 < I_sm` whenever `z ≠ 0`);
2. `I_sm = Real.log (det (S + vecMulVec z z)) - Real.log (det S)`;
3. Under explicit calibration `IsCapitalNegentropyConversion scale ΔC ΔN` and open-system ledger
   `IsOpenSystemResourceLedger beta W I_sm ΔN`:
   `0 ≤ generalizedCapitalEntropyProduction scale beta W I_sm ΔC` and
   `scale * ΔC ≤ beta * W + I_sm`;
4. At zero mechanical work (`W = 0`), `scale * ΔC ≤ I_sm`, and when `z = 0` (zero novelty),
   `ΔC ≤ 0`. -/
theorem shermanMorrison_infoGain_step_thermodynamic_bound
    {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) (z : Fin D → ℝ)
    (scale beta W ΔC ΔN : ℝ) :
    let I_sm : ℝ := Real.log (1 + dotProduct z (S⁻¹.mulVec z))
    0 ≤ I_sm ∧
    (z ≠ 0 → 0 < I_sm) ∧
    I_sm = Real.log (Matrix.det (S + Matrix.vecMulVec z z)) - Real.log (Matrix.det S) ∧
    (IsCapitalNegentropyConversion scale ΔC ΔN →
      IsOpenSystemResourceLedger beta W I_sm ΔN →
      0 ≤ generalizedCapitalEntropyProduction scale beta W I_sm ΔC ∧
      scale * ΔC ≤ beta * W + I_sm) ∧
    (IsCapitalNegentropyConversion scale ΔC ΔN →
      IsOpenSystemResourceLedger beta 0 I_sm ΔN →
      scale * ΔC ≤ I_sm ∧ (z = 0 → ΔC ≤ 0)) := by
  intro I_sm
  obtain ⟨hge1, hpos, hstrict⟩ := shermanMorrison_denom_ge_one hS z
  have hNonneg : 0 ≤ I_sm := Real.log_nonneg hge1
  have hPosOfNe : z ≠ 0 → 0 < I_sm := fun hz => Real.log_pos (hstrict hz)
  have hDetEq :
      I_sm = Real.log (Matrix.det (S + Matrix.vecMulVec z z)) - Real.log (Matrix.det S) := by
    rw [matrix_determinant_lemma_rankOne hS z,
      Real.log_mul (ne_of_gt hS.det_pos) (ne_of_gt hpos)]
    dsimp only [I_sm]
    ring
  refine ⟨hNonneg, hPosOfNe, hDetEq, fun hconv hled => ?_, fun hconv hled0 => ?_⟩
  · exact ⟨generalizedCapitalEntropyProduction_nonnegative hconv hled,
      scaledCapitalChange_le_suppliedResource hconv hled⟩
  · have hbound := scaledCapitalChange_le_suppliedResource hconv hled0
    unfold suppliedResource at hbound
    rw [mul_zero, zero_add] at hbound
    refine ⟨hbound, fun hz0 => ?_⟩
    have hI0 : I_sm = 0 := by
      dsimp only [I_sm]
      rw [hz0, Matrix.mulVec_zero, dotProduct_zero, add_zero, Real.log_one]
    have hle : scale * ΔC ≤ 0 := by linarith
    by_contra hnot
    have hΔpos : 0 < ΔC := lt_of_not_ge hnot
    linarith [mul_pos hconv.1 hΔpos]

/-- **Theorem 3.2 — Cumulative Thermodynamic Capital Ledger via Causal Log-Det Telescoping.**
For `0 < ε₀`, sequence `z : ℕ → Fin D → ℝ`, horizon `T : ℕ`, uniform `scale, beta : ℝ`, mechanical
work stream `W : ℕ → ℝ`, capital trace `C : ℕ → ℝ`, and negentropy trace `N_th : ℕ → ℝ`, let
`I_sm t := Real.log (1 + z t ⬝ᵥ (causalGramSum ε₀ z t)⁻¹ *ᵥ z t)`.
If every step `t < T` satisfies `IsCapitalNegentropyConversion scale (ΔC_t) (ΔN_t)`
and `IsOpenSystemResourceLedger beta (W t) (I_sm t) (ΔN_t)`, then:
1. Total generalized capital entropy production over `t < T` is nonnegative;
2. `scale * (C T - C 0) ≤ beta * ∑_{t < T} W t + (log det(causalGramSum ε₀ z T) - D log ε₀)`;
3. At zero mechanical work (`∀ t < T, W t = 0`),
   `scale * (C T - C 0) ≤ Real.log (det (causalGramSum ε₀ z T)) - D * Real.log ε₀`. -/
theorem shermanMorrison_cumulative_thermodynamic_capital_ledger
    {D : ℕ} {ε₀ : ℝ} (hε : 0 < ε₀) (z : ℕ → Fin D → ℝ) (T : ℕ)
    (scale beta : ℝ) (W C N_th : ℕ → ℝ)
    (hconv : ∀ t < T,
      IsCapitalNegentropyConversion scale (C (t + 1) - C t) (N_th (t + 1) - N_th t))
    (hled : ∀ t < T,
      IsOpenSystemResourceLedger beta (W t)
        (Real.log (1 + dotProduct (z t) ((causalGramSum ε₀ z t)⁻¹.mulVec (z t))))
        (N_th (t + 1) - N_th t)) :
    let I_sm : ℕ → ℝ := fun t =>
      Real.log (1 + dotProduct (z t) ((causalGramSum ε₀ z t)⁻¹.mulVec (z t)))
    0 ≤ ∑ t ∈ Finset.range T,
      generalizedCapitalEntropyProduction scale beta (W t) (I_sm t) (C (t + 1) - C t) ∧
    scale * (C T - C 0) ≤
      beta * (∑ t ∈ Finset.range T, W t) +
        (Real.log (Matrix.det (causalGramSum ε₀ z T)) - (D : ℝ) * Real.log ε₀) ∧
    ((∀ t < T, W t = 0) →
      scale * (C T - C 0) ≤
        Real.log (Matrix.det (causalGramSum ε₀ z T)) - (D : ℝ) * Real.log ε₀) := by
  intro I_sm
  have hEP_nn :
      0 ≤ ∑ t ∈ Finset.range T,
        generalizedCapitalEntropyProduction scale beta (W t) (I_sm t) (C (t + 1) - C t) :=
    Finset.sum_nonneg fun t ht =>
      generalizedCapitalEntropyProduction_nonnegative
        (hconv t (Finset.mem_range.mp ht)) (hled t (Finset.mem_range.mp ht))
  have hC_tele_all : ∀ n : ℕ, ∑ t ∈ Finset.range n, (C (t + 1) - C t) = C n - C 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hC_tele : ∑ t ∈ Finset.range T, (C (t + 1) - C t) = C T - C 0 := hC_tele_all T
  have hSum_expand :
      ∑ t ∈ Finset.range T,
          generalizedCapitalEntropyProduction scale beta (W t) (I_sm t) (C (t + 1) - C t) =
        beta * (∑ t ∈ Finset.range T, W t) + (∑ t ∈ Finset.range T, I_sm t) -
          scale * (C T - C 0) := by
    unfold generalizedCapitalEntropyProduction suppliedResource
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hC_tele]
  have hLogTele := (causal_burg_logDet_telescoping_info_gain hε z T).2.2.1
  have hBound :
      scale * (C T - C 0) ≤
        beta * (∑ t ∈ Finset.range T, W t) +
          (Real.log (Matrix.det (causalGramSum ε₀ z T)) - (D : ℝ) * Real.log ε₀) := by
    rw [hSum_expand] at hEP_nn
    change Real.log (Matrix.det (causalGramSum ε₀ z T)) - (D : ℝ) * Real.log ε₀ =
      ∑ t ∈ Finset.range T, I_sm t at hLogTele
    linarith
  refine ⟨hEP_nn, hBound, fun hW0 => ?_⟩
  have hWsum : ∑ t ∈ Finset.range T, W t = 0 :=
    Finset.sum_eq_zero fun t ht => hW0 t (Finset.mem_range.mp ht)
  rw [hWsum, mul_zero, zero_add] at hBound
  exact hBound

end Family3

/-! ## 4. Family 4 — NPD Fiedler Collapse & High-Dimensional Sphere Spawn / Differentiation -/

section Family4

/-- **Theorem 4.1 — Rank-1 Collapse ⟹ Coherent Bonds, Non-Splitting, and `npd comp N = 0`.**
1. On any connected graph (`adj : Fin N → Fin N → Prop`) and any rank-1 unit-sphere ensemble
   (`∀ i, z i = u` with `normSq u = 1`), for EVERY threshold `τ ≤ 1`, every base edge satisfies
   `CoherentBond adj (fun i j => dot (z i) (z j)) τ i j`, the graph does NOT split
   (`¬ Splits ...`), and (restating `npd_eq_zero_iff`) any supplied `comp : ℕ → ℕ` with
   `comp N < 2` satisfies `npd comp N = 0` (`comp` is an arbitrary input, not built from `adj`);
2. On any connected `d`-regular graph `w` (`0 < N`) with `IsSimpleFiedlerEigenpair w μ_F v_F` and
   `hK : (Matrix.of w).IsHermitian`, for every sub-Fiedler repulsion `0 < γ ≤ μ_F`,
   `G* := waterfillGram hK γ (d - γ)` satisfies `G*.PosSemidef`, `G*.trace = N`, unique global
   minimality of `matrixNematicLoheEnergy (Matrix.of w) γ` on `{G | G.PosSemidef ∧ G.trace = N}`,
   `G* = 1 ⊗ 1` and `PR(G*) = 1`, `CoherentBond` on every positive-weight edge and `¬ Splits` for
   every `τ ≤ 1`, plus `npd comp N = 0` for any supplied `comp : ℕ → ℕ` with `comp N < 2`. -/
theorem rank1_collapse_coherent_bond_and_npd_zero :
    (∀ {N D : ℕ} (adj : Fin N → Fin N → Prop)
      (_hconn : ∀ i j : Fin N, Relation.ReflTransGen adj i j)
      (z : Fin N → Fin D → ℝ) (u : Fin D → ℝ)
      (_hu : normSq u = 1) (_hcol : ∀ i : Fin N, z i = u)
      (τ : ℝ) (_hτ : τ ≤ 1),
      (∀ i j : Fin N, adj i j → CoherentBond adj (fun a b => dot (z a) (z b)) τ i j) ∧
      ¬ Splits adj (fun a b => dot (z a) (z b)) τ ∧
      ∀ (comp : ℕ → ℕ), comp N < 2 → npd comp N = 0) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (w : Fin N → Fin N → ℝ) (d μ_F : ℝ) (v_F : Fin N → ℝ)
      (_hreg : ∀ i : Fin N, (∑ j : Fin N, w i j) = d)
      (_hconn : ∀ i j : Fin N, Relation.ReflTransGen (fun a b => 0 < w a b) i j)
      (_hFiedler : IsSimpleFiedlerEigenpair w μ_F v_F)
      (hK : (Matrix.of w).IsHermitian)
      (γ : ℝ) (_hγ : 0 < γ) (_hγ_le : γ ≤ μ_F)
      (τ : ℝ) (_hτ : τ ≤ 1),
      let Gstar := waterfillGram hK γ (d - γ)
      Gstar.PosSemidef ∧
      Gstar.trace = (N : ℝ) ∧
      (∀ G : Matrix (Fin N) (Fin N) ℝ, G.PosSemidef → G.trace = (N : ℝ) →
        matrixNematicLoheEnergy (Matrix.of w) γ Gstar ≤
          matrixNematicLoheEnergy (Matrix.of w) γ G ∧
        (matrixNematicLoheEnergy (Matrix.of w) γ G =
          matrixNematicLoheEnergy (Matrix.of w) γ Gstar ↔ G = Gstar)) ∧
      Gstar = Matrix.of (fun _ _ => (1 : ℝ)) ∧
      participationRatio Gstar = 1 ∧
      (∀ i j : Fin N, 0 < w i j →
        CoherentBond (fun a b => 0 < w a b) (fun a b => Gstar a b) τ i j) ∧
      ¬ Splits (fun a b => 0 < w a b) (fun a b => Gstar a b) τ ∧
      ∀ (comp : ℕ → ℕ), comp N < 2 → npd comp N = 0) := by
  constructor
  · intro N D adj hconn z u hu hcol τ hτ
    have hcoh : ∀ i j : Fin N, adj i j → τ ≤ dot (z i) (z j) := by
      intro i j _
      rw [hcol i, hcol j]
      change τ ≤ normSq u
      rw [hu]
      exact hτ
    refine ⟨fun i j hadj => ⟨hadj, hcoh i j hadj⟩,
      not_splits_of_coherent adj (fun a b => dot (z a) (z b)) τ hcoh hconn,
      fun comp hc => (npd_eq_zero_iff comp N).2 hc⟩
  · intro N hN w d μ_F v_F hreg hconn hFiedler hK γ hγ hγ_le τ hτ Gstar
    obtain ⟨hmass, hGram, hPR⟩ :=
      (fiedler_bifurcation_threshold_and_rank1_collapse hN w d μ_F v_F hreg hconn hFiedler hK).1
        γ hγ hγ_le
    obtain ⟨hPSD, hTr, _, hMin⟩ := spectral_waterfilling_global_minimizer hN hK hγ hmass
    have hcoh : ∀ i j : Fin N, 0 < w i j → τ ≤ Gstar i j := by
      intro i j _
      change τ ≤ (waterfillGram hK γ (d - γ)) i j
      rw [hGram]
      simpa using hτ
    refine ⟨hPSD, hTr, hMin, hGram, hPR, fun i j hadj => ⟨hadj, hcoh i j hadj⟩,
      not_splits_of_coherent (fun a b => 0 < w a b) (fun a b => Gstar a b) τ hcoh hconn,
      fun comp hc => (npd_eq_zero_iff comp N).2 hc⟩

/-- **Theorem 4.2 — High-Dimensional `S(E)` Spawn-is-Descent Global Argmin & Uniqueness.**
Arbitrary inner-product-space `S(E)` analogue of `Growth.localSpawnEnergy_ge` / `_consensus` /
`_foc` (not importing `Growth.lean`; `v ≠ 0` excludes `R = 0`): for bath vectors `Z : Fin m → E`,
weights `k : Fin m → ℝ`, and nonzero local field `v := ∑ j, k j • Z j ≠ 0`, the normalized
consensus `z⋆ := ‖v‖⁻¹ • v` satisfies:
1. `‖z⋆‖ = 1`;
2. `sphereSpawnEnergy k Z z⋆ = -‖v‖` and `sphereSpawnEnergy k Z z⋆ < 0`;
3. For EVERY unit vector `z : E` (`‖z‖ = 1`),
   `sphereSpawnEnergy k Z z⋆ ≤ sphereSpawnEnergy k Z z`,
   with equality IF AND ONLY IF `z = z⋆`;
4. First-order spherical stationarity: `tangentProj z⋆ v = 0`. -/
theorem sphere_spawn_consensus_is_global_argmin
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : Fin m → ℝ) (Z : Fin m → E)
    (hv : (∑ j : Fin m, k j • Z j) ≠ 0) :
    let v : E := ∑ j : Fin m, k j • Z j
    let zstar : E := (‖v‖⁻¹ : ℝ) • v
    ‖zstar‖ = 1 ∧
    sphereSpawnEnergy k Z zstar = -‖v‖ ∧
    sphereSpawnEnergy k Z zstar < 0 ∧
    (∀ z : E, ‖z‖ = 1 →
      sphereSpawnEnergy k Z zstar ≤ sphereSpawnEnergy k Z z ∧
      (sphereSpawnEnergy k Z z = sphereSpawnEnergy k Z zstar ↔ z = zstar)) ∧
    tangentProj zstar v = 0 := by
  intro v zstar
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
  have hE_eq : ∀ z : E, sphereSpawnEnergy k Z z = -inner ℝ z v := by
    intro z
    unfold sphereSpawnEnergy
    dsimp only [v]
    rw [inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]
  have hUnit : ‖zstar‖ = 1 := by
    dsimp only [zstar]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_ne]
  have hVal : sphereSpawnEnergy k Z zstar = -‖v‖ := by
    rw [hE_eq]
    dsimp only [zstar]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hv_ne]
  have hNeg : sphereSpawnEnergy k Z zstar < 0 := by rw [hVal]; linarith
  have hMin : ∀ z : E, ‖z‖ = 1 →
      sphereSpawnEnergy k Z zstar ≤ sphereSpawnEnergy k Z z ∧
      (sphereSpawnEnergy k Z z = sphereSpawnEnergy k Z zstar ↔ z = zstar) := by
    intro z hz
    have hcs : inner ℝ z v ≤ ‖v‖ := by
      have h := real_inner_le_norm z v
      rwa [hz, one_mul] at h
    have hle : sphereSpawnEnergy k Z zstar ≤ sphereSpawnEnergy k Z z := by
      rw [hVal, hE_eq]; linarith
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      rw [hE_eq, hVal] at heq
      have hinner_v : inner ℝ z v = ‖v‖ := by linarith
      have hinner_star : inner ℝ z zstar = 1 := by
        dsimp only [zstar]
        rw [real_inner_smul_right, hinner_v, inv_mul_cancel₀ hv_ne]
      have hcomm : inner ℝ zstar z = 1 := by rw [real_inner_comm, hinner_star]
      have hdiff_sq : ‖z - zstar‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hz, hUnit,
          hinner_star, hcomm]
        ring
      have hnorm0 : ‖z - zstar‖ = 0 := by nlinarith [norm_nonneg (z - zstar)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    · intro heq; rw [heq]
  have hFoc : tangentProj zstar v = 0 := by
    unfold tangentProj
    have hinner : inner ℝ v zstar = ‖v‖ := by
      dsimp only [zstar]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hv_ne]
    rw [hinner]
    dsimp only [zstar]
    rw [smul_smul, mul_inv_cancel₀ hv_ne, one_smul, sub_self]
  exact ⟨hUnit, hVal, hNeg, hMin, hFoc⟩

/-- **Theorem 4.3 — High-Dimensional `S(E)` Differentiation Separates a Collided Pair.**
Arbitrary inner-product-space `S(E)` analogue of `Growth.differentiation_separates` and
`Growth.differentiation_energy` (not importing `Growth.lean`): two unit oscillators collided at
context `u` (`‖u‖ = 1`, coupling `a > 0`) separate strictly when a non-collinear unit discriminator
`w` (`‖w‖ = 1`, `-1 < ⟪u, w⟫ < 1`, coupling `b > 0`) pulls site 1 to consensus
`z₁⋆ = ‖a u + b w‖⁻¹ • (a u + b w)`:
1. `a • u + b • w ≠ 0` and `‖z₁⋆‖ = 1`;
2. Exact squared chord separation `‖z₁⋆ - u‖² = 2 (1 - (a + b ⟪u, w⟫) / ‖a u + b w‖) > 0`,
   `0 < ‖z₁⋆ - u‖`, and `z₁⋆ ≠ u`;
3. Strict energy drop below the collided state:
   `sphereSpawnEnergy ![a, b] ![u, w] z₁⋆ < sphereSpawnEnergy ![a, b] ![u, w] u`. -/
theorem sphere_differentiation_separates_collided_pair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hlo : -1 < inner ℝ u w) (hhi : inner ℝ u w < 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let v : E := a • u + b • w
    let z₁ : E := (‖v‖⁻¹ : ℝ) • v
    v ≠ 0 ∧
    ‖z₁‖ = 1 ∧
    ‖z₁ - u‖ ^ 2 = 2 * (1 - (a + b * inner ℝ u w) / ‖v‖) ∧
    0 < ‖z₁ - u‖ ^ 2 ∧
    0 < ‖z₁ - u‖ ∧
    z₁ ≠ u ∧
    sphereSpawnEnergy (![a, b] : Fin 2 → ℝ) (![u, w] : Fin 2 → E) z₁ <
      sphereSpawnEnergy (![a, b] : Fin 2 → ℝ) (![u, w] : Fin 2 → E) u := by
  intro v z₁
  have hv_sq : ‖v‖ ^ 2 = a ^ 2 + 2 * a * b * inner ℝ u w + b ^ 2 := by
    dsimp only [v]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm w u]
    ring
  have h1_sub_sq : 0 < 1 - (inner ℝ u w) ^ 2 := by nlinarith
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := by
    have hab : 0 < a * b := mul_pos ha hb
    have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    nlinarith
  have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hv_norm_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
  have hSum_eq : ∑ j : Fin 2, (![a, b] : Fin 2 → ℝ) j • (![u, w] : Fin 2 → E) j = v := by
    simp [Fin.sum_univ_two, v]
  have hArg := sphere_spawn_consensus_is_global_argmin
    (![a, b] : Fin 2 → ℝ) (![u, w] : Fin 2 → E) (by rwa [hSum_eq])
  have hUnit : ‖z₁‖ = 1 := by
    dsimp only [z₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_norm_ne]
  have hStrict_ab : a + b * inner ℝ u w < ‖v‖ := by
    have hgap : (a + b * inner ℝ u w) ^ 2 < ‖v‖ ^ 2 := by
      rw [hv_sq]
      have : a ^ 2 + 2 * a * b * inner ℝ u w + b ^ 2 - (a + b * inner ℝ u w) ^ 2 =
          b ^ 2 * (1 - (inner ℝ u w) ^ 2) := by ring
      have hb2 : 0 < b ^ 2 * (1 - (inner ℝ u w) ^ 2) := mul_pos (sq_pos_of_pos hb) h1_sub_sq
      linarith
    nlinarith [norm_nonneg v]
  have hInner_z1u : inner ℝ z₁ u = (a + b * inner ℝ u w) / ‖v‖ := by
    dsimp only [z₁, v]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, real_inner_comm w u]
    field_simp [hv_norm_ne]
  have hcomm : inner ℝ u z₁ = (a + b * inner ℝ u w) / ‖v‖ := by
    rw [real_inner_comm, hInner_z1u]
  have hChord : ‖z₁ - u‖ ^ 2 = 2 * (1 - (a + b * inner ℝ u w) / ‖v‖) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hUnit, hu,
      hInner_z1u, hcomm]
    ring
  have hRatio_lt : (a + b * inner ℝ u w) / ‖v‖ < 1 := (div_lt_one hv_pos).mpr hStrict_ab
  have hChord_pos : 0 < ‖z₁ - u‖ ^ 2 := by rw [hChord]; linarith
  have hNe : z₁ ≠ u := by
    intro heq
    rw [heq, sub_self, norm_zero] at hChord_pos
    norm_num at hChord_pos
  have hDist_pos : 0 < ‖z₁ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
  have hE_z1 : sphereSpawnEnergy (![a, b] : Fin 2 → ℝ) (![u, w] : Fin 2 → E) z₁ = -‖v‖ := by
    simpa [hSum_eq, z₁] using hArg.2.1
  have hE_u : sphereSpawnEnergy (![a, b] : Fin 2 → ℝ) (![u, w] : Fin 2 → E) u =
      -(a + b * inner ℝ u w) := by
    unfold sphereSpawnEnergy
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hDrop :
      sphereSpawnEnergy (![a, b] : Fin 2 → ℝ) (![u, w] : Fin 2 → E) z₁ <
        sphereSpawnEnergy (![a, b] : Fin 2 → ℝ) (![u, w] : Fin 2 → E) u := by
    rw [hE_z1, hE_u]
    linarith
  exact ⟨hv_ne, hUnit, hChord, hChord_pos, hDist_pos, hNe, hDrop⟩

end Family4

/-! ## 5. Family 5 — Concrete Finite Non-Vacuity Witnesses -/

section Family5

/-- **Theorem 5.1 — Concrete `K₂` (`N = 2, D = 2`) Coherence Capital Witness.**
For `K = !![2, 1; 1, 2]` (`d = 3`, `lam₂ = 1`), rank-1 collapse `Z_col = ![![1, 0], ![1, 0]]`,
orthogonal split `Z_orth = ![![1, 0], ![0, 1]]`, and `G_Nys = !![1, 1/2; 1/2, 1]`:
1. `PR(Z_col) = 1`, `C₁(K, Z_col) = 6`, `γ_auto(1, K, Z_col) = 6`;
2. `PR(Z_orth) = 2`, `C₁(K, Z_orth) = 8`, `γ_auto(1, K, Z_orth) = 8`, with strict rise `6 < 8`;
3. Scale invariance at `c = 3`: `C₁(3 • K, Z_col) = 18`, `γ_auto(1, 3 • K, Z_col) = 18`, and
   `log C₁(3 • K, Z_orth) - log C₁(3 • K, Z_col) = log C₁(K, Z_orth) - log C₁(K, Z_col)`;
4. Fiedler instability along `w = ![1, -1]` at `p = 1`: exact second derivative `8 / 3 > 0` and
   strict local destabilization `∃ δ > 0, ∀ ε, 0 < |ε| < δ → C₁(0) < C₁(ε)`;
5. Kernel-certified `p = 1/2` Nyström fixed point instantiating Theorem 1.5: `hK : K.IsHermitian`,
   `K.PosDef`, `diffusionNystromTrace hK = 4`, `diffusionNystromHalfGram hK = K`,
   `((2 : ℝ) / 4) • diffusionNystromHalfGram hK = G_Nys`, `matrixSelfTuningGamma (1/2) K G_Nys = 4`,
   `G_Nys.PosSemidef ∧ G_Nys.trace = 2`, and unique spectrahedron minimality for
   `matrixNematicLoheEnergy K 4`. -/
theorem witness_coherenceCapital_PR_fin2 :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let Z_col : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 0]]
    let Z_orth : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let G_Nys : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    let z_pert : ℝ → Fin 2 → Fin 2 → ℝ := fun ε i =>
      Real.cos (ε * (![1, -1] : Fin 2 → ℝ) i) • (![1, 0] : Fin 2 → ℝ) +
        Real.sin (ε * (![1, -1] : Fin 2 → ℝ) i) • (![0, 1] : Fin 2 → ℝ)
    participationRatio (gramMatrix Z_col) = 1 ∧
    spectralCoherenceCapital 1 K Z_col = 6 ∧
    selfTuningGamma 1 K Z_col = 6 ∧
    participationRatio (gramMatrix Z_orth) = 2 ∧
    spectralCoherenceCapital 1 K Z_orth = 8 ∧
    selfTuningGamma 1 K Z_orth = 8 ∧
    spectralCoherenceCapital 1 K Z_col < spectralCoherenceCapital 1 K Z_orth ∧
    spectralCoherenceCapital 1 ((3 : ℝ) • K) Z_col = 18 ∧
    selfTuningGamma 1 ((3 : ℝ) • K) Z_col = 18 ∧
    Real.log (spectralCoherenceCapital 1 ((3 : ℝ) • K) Z_orth) -
      Real.log (spectralCoherenceCapital 1 ((3 : ℝ) • K) Z_col) =
      Real.log (spectralCoherenceCapital 1 K Z_orth) -
        Real.log (spectralCoherenceCapital 1 K Z_col) ∧
    HasDerivAt
      (deriv (fun ε : ℝ => Real.log (spectralCoherenceCapital 1 K (z_pert ε)))) (8 / 3) 0 ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      spectralCoherenceCapital 1 K (z_pert 0) < spectralCoherenceCapital 1 K (z_pert ε)) ∧
    (∃ hK : K.IsHermitian,
      K.PosDef ∧
      diffusionNystromTrace hK = 4 ∧
      diffusionNystromHalfGram hK = K ∧
      ((2 : ℝ) / diffusionNystromTrace hK) • diffusionNystromHalfGram hK = G_Nys ∧
      matrixSelfTuningGamma (1 / 2) K G_Nys = 4 ∧
      G_Nys.PosSemidef ∧
      G_Nys.trace = 2 ∧
      (∀ G : Matrix (Fin 2) (Fin 2) ℝ, G.PosSemidef → G.trace = 2 →
        matrixNematicLoheEnergy K 4 G_Nys ≤ matrixNematicLoheEnergy K 4 G ∧
        (matrixNematicLoheEnergy K 4 G = matrixNematicLoheEnergy K 4 G_Nys ↔
          G = G_Nys))) := by
  intro K Z_col Z_orth G_Nys z_pert
  have hI_col : alignmentObservable K Z_col = 6 := by
    simp [alignmentObservable, frobInner, gramMatrix, dot, Fin.sum_univ_two, K, Z_col]
    norm_num
  have hI_orth : alignmentObservable K Z_orth = 4 := by
    simp [alignmentObservable, frobInner, gramMatrix, dot, Fin.sum_univ_two, K, Z_orth]
    norm_num
  have hPR_col : participationRatio (gramMatrix Z_col) = 1 := by
    simp [participationRatio, Matrix.trace, frobSq, gramMatrix, dot, Fin.sum_univ_two, Z_col]
    norm_num
  have hPR_orth : participationRatio (gramMatrix Z_orth) = 2 := by
    simp [participationRatio, Matrix.trace, frobSq, gramMatrix, dot, Fin.sum_univ_two, Z_orth]
    norm_num
  have hCap_col : spectralCoherenceCapital 1 K Z_col = 6 := by
    unfold spectralCoherenceCapital capital
    rw [hI_col, hPR_col]
    norm_num
  have hCap_orth : spectralCoherenceCapital 1 K Z_orth = 8 := by
    unfold spectralCoherenceCapital capital
    rw [hI_orth, hPR_orth]
    norm_num
  have hGam_col : selfTuningGamma 1 K Z_col = 6 := by
    unfold selfTuningGamma
    rw [hI_col]
    have hf : frobSq (nematicCov Z_col) = 1 := by
      simp [frobSq, nematicCov, Fin.sum_univ_two, Z_col]
    rw [hf]
    norm_num
  have hGam_orth : selfTuningGamma 1 K Z_orth = 8 := by
    unfold selfTuningGamma
    rw [hI_orth]
    have hf : frobSq (nematicCov Z_orth) = 1 / 2 := by
      simp [frobSq, nematicCov, Fin.sum_univ_two, Z_orth]
      norm_num
    rw [hf]
    norm_num
  have hRise : spectralCoherenceCapital 1 K Z_col < spectralCoherenceCapital 1 K Z_orth := by
    rw [hCap_col, hCap_orth]; norm_num
  have hScale_col := coherenceCapital_PR_scale_invariance 1 3 (by norm_num) K Z_col
  have hScale_orth := coherenceCapital_PR_scale_invariance 1 3 (by norm_num) K Z_orth
  have hCap3 : spectralCoherenceCapital 1 ((3 : ℝ) • K) Z_col = 18 := by
    rw [hScale_col.2.1, hCap_col]; norm_num
  have hGam3 : selfTuningGamma 1 ((3 : ℝ) • K) Z_col = 18 := by
    rw [hScale_col.2.2.1, hGam_col]; norm_num
  have hZcol_u : ∀ i : Fin 2, normSq (Z_col i) = 1 := by
    intro i; fin_cases i <;> simp [normSq, dot, Fin.sum_univ_two, Z_col]
  have hZorth_u : ∀ i : Fin 2, normSq (Z_orth i) = 1 := by
    intro i; fin_cases i <;> simp [normSq, dot, Fin.sum_univ_two, Z_orth]
  have hLogDiff :
      Real.log (spectralCoherenceCapital 1 ((3 : ℝ) • K) Z_orth) -
        Real.log (spectralCoherenceCapital 1 ((3 : ℝ) • K) Z_col) =
      Real.log (spectralCoherenceCapital 1 K Z_orth) -
        Real.log (spectralCoherenceCapital 1 K Z_col) := by
    have h1 := (hScale_col.2.2.2 (by norm_num) hZcol_u (by rw [hI_col]; norm_num)).1
    have h2 := (hScale_orth.2.2.2 (by norm_num) hZorth_u (by rw [hI_orth]; norm_num)).1
    linarith
  -- Fiedler instability via Theorem 1.6
  have hKsymm : ∀ i j : Fin 2, K i j = K j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hKreg : ∀ i : Fin 2, (∑ j : Fin 2, K i j) = 3 := by
    intro i; fin_cases i <;> (simp [Fin.sum_univ_two, K]; norm_num)
  have hu : normSq (![1, 0] : Fin 2 → ℝ) = 1 := by simp [normSq, dot, Fin.sum_univ_two]
  have hv : normSq (![0, 1] : Fin 2 → ℝ) = 1 := by simp [normSq, dot, Fin.sum_univ_two]
  have huv : dot (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) = 0 := by
    simp [dot, Fin.sum_univ_two]
  have hw_sum : (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i) = 0 := by simp [Fin.sum_univ_two]
  have hw_ns : normSq (![1, -1] : Fin 2 → ℝ) = 2 := by
    simp [normSq, dot, Fin.sum_univ_two]; norm_num
  have hFied := coherenceCapital_PR_fiedler_instability (by norm_num : 0 < 2) 1 3 (by norm_num)
    K hKsymm hKreg ![1, 0] ![0, 1] hu hv huv ![1, -1] hw_sum (by rw [hw_ns]; norm_num)
  have hLam2 : dotProduct (![1, -1] : Fin 2 → ℝ) (K.mulVec ![1, -1]) / normSq (![1, -1] : Fin 2 → ℝ)
      = 1 := by
    rw [hw_ns]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, K]
    norm_num
  have hD2 : HasDerivAt
      (deriv (fun ε : ℝ => Real.log (spectralCoherenceCapital 1 K (z_pert ε)))) (8 / 3) 0 := by
    have h := hFied.2.2.2.2.2.1
    rw [hLam2, hw_ns] at h
    convert h using 1
    norm_num
  have hDestab : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      spectralCoherenceCapital 1 K (z_pert 0) < spectralCoherenceCapital 1 K (z_pert ε) := by
    apply hFied.2.2.2.2.2.2.1
    rw [hLam2]
    norm_num
  have hKherm : K.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hKpd : K.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hKherm fun x hx => ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2
    have hquad : star x ⬝ᵥ (K *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, K]
      ring
    rw [hquad]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  obtain ⟨_, hHalfK, hTrK⟩ := posDef_diffusionNystrom_eq_self hKherm hKpd
  have hTr4 : diffusionNystromTrace hKherm = 4 := by
    rw [hTrK]
    simp [Matrix.trace, Fin.sum_univ_two, K]
    norm_num
  have hGNys_eq :
      ((2 : ℝ) / diffusionNystromTrace hKherm) • diffusionNystromHalfGram hKherm = G_Nys := by
    rw [hTr4, hHalfK]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [K, G_Nys]; norm_num)
  have hFP := coherenceCapital_PR_nystrom_selfTuning_fixedPoint
    (by norm_num : 0 < 2) hKherm (by rw [hTr4]; norm_num)
  have hGNys_cast :
      (((2 : ℕ) : ℝ) / diffusionNystromTrace hKherm) • diffusionNystromHalfGram hKherm = G_Nys := by
    simpa using hGNys_eq
  dsimp only at hFP
  rw [hGNys_cast, hTr4] at hFP
  have hGam4 : matrixSelfTuningGamma (1 / 2) K G_Nys = 4 := hFP.2.2.2.1
  have hGNys_psd : G_Nys.PosSemidef := hFP.2.2.2.2.1
  have hGNys_tr : G_Nys.trace = 2 := by simpa using hFP.2.2.2.2.2.1
  have hGNys_min :
      ∀ G : Matrix (Fin 2) (Fin 2) ℝ, G.PosSemidef → G.trace = 2 →
        matrixNematicLoheEnergy K 4 G_Nys ≤ matrixNematicLoheEnergy K 4 G ∧
        (matrixNematicLoheEnergy K 4 G = matrixNematicLoheEnergy K 4 G_Nys ↔
          G = G_Nys) := by
    intro G hG htr
    have h := hFP.2.2.2.2.2.2 G hG (by simpa using htr)
    rwa [hGam4] at h
  exact ⟨hPR_col, hCap_col, hGam_col, hPR_orth, hCap_orth, hGam_orth, hRise,
    hCap3, hGam3, hLogDiff, hD2, hDestab,
    ⟨hKherm, hKpd, hTr4, hHalfK, hGNys_eq, hGam4, hGNys_psd, hGNys_tr, hGNys_min⟩⟩

/-- **Theorem 5.2 — Concrete `EuclideanSpace ℝ (Fin 2)` Spawn & Differentiation Witness.**
For `u = e₀`, `w = e₁`, `a = 3`, `b = 4`, local field `v = 3 u + 4 w` has `‖v‖ = 5`, consensus
`z⋆ = ![3/5, 4/5]` is unit-norm, drops energy from `-3` to `-5` (global argmin on `S¹`), and
separates from `u` with exact squared chord `‖z⋆ - u‖² = 4 / 5 > 0`. -/
theorem witness_sphere_spawn_and_differentiation_fin2 :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
    let v : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • u + (4 : ℝ) • w
    let zstar : EuclideanSpace ℝ (Fin 2) := (‖v‖⁻¹ : ℝ) • v
    ‖u‖ = 1 ∧
    ‖w‖ = 1 ∧
    inner ℝ u w = 0 ∧
    ‖v‖ = 5 ∧
    ‖zstar‖ = 1 ∧
    zstar = WithLp.toLp 2 (![3 / 5, 4 / 5] : Fin 2 → ℝ) ∧
    sphereSpawnEnergy (![3, 4] : Fin 2 → ℝ) (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) u = -3 ∧
    sphereSpawnEnergy (![3, 4] : Fin 2 → ℝ) (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) zstar =
      -5 ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ = 1 →
      -5 ≤ sphereSpawnEnergy (![3, 4] : Fin 2 → ℝ)
        (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) z) ∧
    ‖zstar - u‖ ^ 2 = 4 / 5 ∧
    zstar ≠ u ∧
    sphereSpawnEnergy (![3, 4] : Fin 2 → ℝ) (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) zstar <
      sphereSpawnEnergy (![3, 4] : Fin 2 → ℝ) (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) u := by
  intro u w v zstar
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [u, Fin.sum_univ_two]
    nlinarith [norm_nonneg u]
  have hw : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [w, Fin.sum_univ_two]
    nlinarith [norm_nonneg w]
  have huw : inner ℝ u w = 0 := by
    rw [PiLp.inner_apply]
    simp [u, w, Fin.sum_univ_two]
  have hv_norm : ‖v‖ = 5 := by
    have hsq : ‖v‖ ^ 2 = 25 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [v, u, w, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg v]
  have hzstar_eq : zstar = WithLp.toLp 2 (![3 / 5, 4 / 5] : Fin 2 → ℝ) := by
    ext k
    fin_cases k <;> (simp [zstar, v, u, w, hv_norm]; norm_num)
  have hDiff := sphere_differentiation_separates_collided_pair u w hu hw
    (by rw [huw]; norm_num) (by rw [huw]; norm_num) 3 4 (by norm_num) (by norm_num)
  have hSum :
      ∑ j : Fin 2, (![3, 4] : Fin 2 → ℝ) j • (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) j =
        v := by
    simp [Fin.sum_univ_two, v]
  have hArg := sphere_spawn_consensus_is_global_argmin
    (![3, 4] : Fin 2 → ℝ) (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) (by rw [hSum]; exact hDiff.1)
  have hEz :
      sphereSpawnEnergy (![3, 4] : Fin 2 → ℝ) (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) zstar =
        -5 := by
    have h := hArg.2.1
    simp only [hSum] at h
    rw [← hv_norm]
    exact h
  have hEu :
      sphereSpawnEnergy (![3, 4] : Fin 2 → ℝ)
        (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) u = -3 := by
    unfold sphereSpawnEnergy
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_self_eq_norm_sq, hu, huw]
    norm_num
  have hMin : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ = 1 →
      -5 ≤ sphereSpawnEnergy (![3, 4] : Fin 2 → ℝ)
        (![u, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) z := by
    intro z hz
    have h := (hArg.2.2.2.1 z hz).1
    simp only [hSum] at h
    rw [← hEz]
    exact h
  have hChord : ‖zstar - u‖ ^ 2 = 4 / 5 := by
    have h : ‖zstar - u‖ ^ 2 = 2 * (1 - (3 + 4 * inner ℝ u w) / ‖v‖) := hDiff.2.2.1
    rw [h, huw, hv_norm]
    norm_num
  exact ⟨hu, hw, huw, hv_norm, hDiff.2.1, hzstar_eq, hEu, hEz, hMin, hChord,
    hDiff.2.2.2.2.2.1, hDiff.2.2.2.2.2.2⟩

/-- **Theorem 5.3 — Concrete Zero-Work 2-Step Thermodynamic Sherman–Morrison Ledger Witness.**
Combines `witness_shermanMorrison_and_detLemma_fin2` (`ε₀ = 1/2`, `z 0 = ![1, 0]`,
`z 1 = ![3/5, 4/5]`, `S₂ := causalGramSum (1/2) z 2`) with `CoherenceCapitalThermodynamics` at zero
mechanical work (`W ≡ 0`), `scale = 1`, `beta = 1`, and tight saturated capital trajectory
`C 0 = 0`, `C 1 = log 3`, `C 2 = log 3 + log (63/25)`:
1. Both steps satisfy `IsCapitalNegentropyConversion` and `IsOpenSystemResourceLedger` at `W = 0`;
2. `shermanMorrison_cumulative_thermodynamic_capital_ledger` yields nonnegative cumulative entropy
   production and is saturated with exact equality:
   `C 2 - C 0 = log det(S₂) - 2 log (1/2) = log 3 + log (63/25) > 0`;
3. Both steps are `CapitalLegal` with strictly positive production. -/
theorem witness_thermodynamic_shermanMorrison_ledger_fin2 :
    let ε₀ : ℝ := 1 / 2
    let z : ℕ → Fin 2 → ℝ := fun
      | 0 => ![1, 0]
      | 1 => ![3 / 5, 4 / 5]
      | _ + 2 => 0
    let C : ℕ → ℝ := fun
      | 0 => 0
      | 1 => Real.log 3
      | _ + 2 => Real.log 3 + Real.log (63 / 25)
    let W : ℕ → ℝ := fun _ => 0
    (∀ t < 2, IsCapitalNegentropyConversion 1 (C (t + 1) - C t) (C (t + 1) - C t)) ∧
    (∀ t < 2, IsOpenSystemResourceLedger 1 (W t)
      (Real.log (1 + dotProduct (z t) ((causalGramSum ε₀ z t)⁻¹.mulVec (z t))))
      (C (t + 1) - C t)) ∧
    0 ≤ ∑ t ∈ Finset.range 2,
      generalizedCapitalEntropyProduction 1 1 (W t)
        (Real.log (1 + dotProduct (z t) ((causalGramSum ε₀ z t)⁻¹.mulVec (z t))))
        (C (t + 1) - C t) ∧
    C 2 - C 0 = Real.log (Matrix.det (causalGramSum ε₀ z 2)) - (2 : ℝ) * Real.log ε₀ ∧
    C 2 - C 0 = Real.log 3 + Real.log (63 / 25) ∧
    0 < C 1 - C 0 ∧
    0 < C 2 - C 1 ∧
    0 < C 2 - C 0 ∧
    CapitalLegal C 0 1 ∧
    CapitalLegal C 1 2 := by
  intro ε₀ z C W
  have hWit := witness_shermanMorrison_and_detLemma_fin2
  have hd0 : 1 + dotProduct (z 0) ((causalGramSum ε₀ z 0)⁻¹.mulVec (z 0)) = 3 :=
    hWit.2.2.2.2.2.2.2.2.2.2.1
  have hd1 : 1 + dotProduct (z 1) ((causalGramSum ε₀ z 1)⁻¹.mulVec (z 1)) = 63 / 25 :=
    hWit.2.2.2.2.2.2.2.2.2.2.2.1
  have hTele : Real.log (Matrix.det (causalGramSum ε₀ z 2)) - (2 : ℝ) * Real.log ε₀ =
      Real.log 3 + Real.log (63 / 25) := hWit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlog3 : 0 < Real.log 3 := hWit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlog63 : 0 < Real.log (63 / 25) := hWit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hConv : ∀ t < 2, IsCapitalNegentropyConversion 1 (C (t + 1) - C t) (C (t + 1) - C t) := by
    intro t _
    unfold IsCapitalNegentropyConversion
    exact ⟨one_pos, by ring_nf; exact le_rfl⟩
  have hLed : ∀ t < 2, IsOpenSystemResourceLedger 1 (W t)
      (Real.log (1 + dotProduct (z t) ((causalGramSum ε₀ z t)⁻¹.mulVec (z t))))
      (C (t + 1) - C t) := by
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · unfold IsOpenSystemResourceLedger thermodynamicWaste suppliedResource
      rw [hd0]
      simp only [W, C, mul_zero, zero_add, sub_zero, sub_self, le_rfl]
    · unfold IsOpenSystemResourceLedger thermodynamicWaste suppliedResource
      rw [hd1]
      simp only [W, C, mul_zero, zero_add]
      linarith
  have hLedger := shermanMorrison_cumulative_thermodynamic_capital_ledger
    (by norm_num : (0 : ℝ) < ε₀) z 2 1 1 W C C hConv hLed
  have hEP_nn :
      0 ≤ ∑ t ∈ Finset.range 2,
        generalizedCapitalEntropyProduction 1 1 (W t)
          (Real.log (1 + dotProduct (z t) ((causalGramSum ε₀ z t)⁻¹.mulVec (z t))))
          (C (t + 1) - C t) := hLedger.1
  have hBound :
      C 2 - C 0 ≤ Real.log (Matrix.det (causalGramSum ε₀ z 2)) - (2 : ℝ) * Real.log ε₀ := by
    have h := hLedger.2.2 (fun _ _ => rfl)
    simpa using h
  have hEq2 : C 2 - C 0 = Real.log 3 + Real.log (63 / 25) := by simp [C]
  have hEqDet :
      C 2 - C 0 = Real.log (Matrix.det (causalGramSum ε₀ z 2)) - (2 : ℝ) * Real.log ε₀ :=
    le_antisymm hBound (by rw [hEq2, hTele])
  have hPos01 : 0 < C 1 - C 0 := by simpa [C] using hlog3
  have hPos12 : 0 < C 2 - C 1 := by simp [C]; exact hlog63
  have hPos02 : 0 < C 2 - C 0 := by linarith
  have hLeg01 : CapitalLegal C 0 1 := by unfold CapitalLegal; linarith
  have hLeg12 : CapitalLegal C 1 2 := by unfold CapitalLegal; linarith
  exact ⟨hConv, hLed, hEP_nn, hEqDet, hEq2, hPos01, hPos12, hPos02, hLeg01, hLeg12⟩

end Family5

/-! ## Registered Foundation Nodes (19 Headline Theorems — 1-to-1 `NodeMeta`) -/

section RegisteredNodes

-- Family 1 (7 nodes: all `.mathematics`)
def node_coherenceCapital_PR_both_required_and_pos : NodeMeta :=
  { decl := ``coherenceCapital_PR_both_required_and_pos, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "MULTIPLICATIVE COHERENCE CAPITAL BOTH-REQUIRED, POSITIVITY & BOUNDS: " ++
      "instantiates capital_both_required and capital_le_of_le on C_p := capital I_φ (PR^p); " ++
      "selfTuningGamma identities (0 < N, and unit-sphere PR form), plus under 0 < N, unit " ++
      "sphere, and 0 < I_φ: positivity, log split, and bounds I_φ ≤ C_p ≤ I_φ D^p, I_φ N^p " ++
      "(0 ≤ p)",
    paper := "Foundation/Rung0_Substrate/{Capital,SpectralLoheNystromDuality}.lean" }

def node_coherenceCapital_PR_scale_invariance : NodeMeta :=
  { decl := ``coherenceCapital_PR_scale_invariance, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "EXACT K-SCALE INVARIANCE OF COHERENCE CAPITAL: for 0 < c, alignmentObservable, " ++
      "spectralCoherenceCapital, and selfTuningGamma scale linearly in c; under 0 < N, unit " ++
      "sphere, and 0 < alignmentObservable K z, log C_p shifts by log c and its sitewise " ++
      "directional derivative at 0 is invariant under K ↦ c • K",
    paper := "Foundation/Rung0_Substrate/{Capital,SpectralLoheNystromDuality}.lean" }

def node_coherenceCapital_PR_sitewise_directional_deriv_eq_selfTuning_nematic : NodeMeta :=
  { decl := ``coherenceCapital_PR_sitewise_directional_deriv_eq_selfTuning_nematic, rung := 0,
    kind := .proven, root := .mathematics, imports := [],
    title := "COHERENCE CAPITAL GRADIENT ≡ SELF-TUNING NEMATIC LOHE: for unit-sphere z, " ++
      "0 < I_φ, row-i₀-symmetric K, and any p, exact ambient HasDerivAt of log C_p equals " ++
      "-(2/I_φ) times nematicLoheEnergy K γ_auto derivative on tangent directions, with " ++
      "tangProj (z i₀) g_cap = (2/I_φ) • tangProj (z i₀) g_nem at γ_auto := selfTuningGamma",
    paper := "Foundation/Rung0_Substrate/{Capital,SpectralLoheNystromDuality}.lean" }

def node_coherenceCapital_PR_stationary_iff_selfTuning_nematic : NodeMeta :=
  { decl := ``coherenceCapital_PR_stationary_iff_selfTuning_nematic, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "COHERENCE CAPITAL STATIONARITY ↔ SELF-TUNING NEMATIC LOHE: for unit-sphere z, " ++
      "0 < I_φ, row-i₀-symmetric K, and any p, four-way equivalence between spherical " ++
      "stationarity of log C_p, literal C_p, nematicLoheEnergy K γ_auto, and vanishing Nematic " ++
      "Lohe tangent force at γ_auto := selfTuningGamma p K z",
    paper := "Foundation/Rung0_Substrate/{Capital,SpectralLoheNystromDuality}.lean" }

def node_coherenceCapital_PR_nystrom_selfTuning_fixedPoint : NodeMeta :=
  { decl := ``coherenceCapital_PR_nystrom_selfTuning_fixedPoint, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "DIFFUSION NYSTRÖM EXACT p = 1/2 SELF-TUNING FIXED POINT: for 0 < N and Hermitian " ++
      "K with γ_Nys := diffusionNystromTrace hK > 0, G_Nys := (N/γ_Nys) • " ++
      "diffusionNystromHalfGram hK satisfies G_Nys.PosSemidef, G_Nys.trace = N, " ++
      "matrixSelfTuningGamma p K G_Nys = 2 p γ_Nys (γ_Nys at p = 1/2), and uniquely minimizes " ++
      "matrixNematicLoheEnergy K γ_Nys on {G | G.PosSemidef ∧ G.trace = N}",
    paper := "Foundation/Rung0_Substrate/{Capital,SpectralLoheNystromDuality}.lean" }

def node_coherenceCapital_PR_fiedler_instability : NodeMeta :=
  { decl := ``coherenceCapital_PR_fiedler_instability, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "DIMENSIONLESS FIEDLER INSTABILITY OF RANK-1 COLLAPSE UNDER COHERENCE CAPITAL: " ++
      "for 0 < N, symmetric d-regular K (0 < d), orthonormal u, v, and centered nonzero w " ++
      "(∑ w_i = 0, 0 < normSq w, Rayleigh quotient lam₂), exact second variation " ++
      "(2 normSq w / N)(2p - (d-lam₂)/d) proves destabilization for (d-lam₂)/d < 2p " ++
      "(in particular every -d < lam₂ at p = 1, zero γ tuning)",
    paper := "Foundation/Rung0_Substrate/{Capital,SpectralLoheNystromDuality}.lean" }

def node_coherenceCapital_Burg_log_eq_neg_burgEnergy : NodeMeta :=
  { decl := ``coherenceCapital_Burg_log_eq_neg_burgEnergy, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "BURG LOG-DET COHERENCE CAPITAL BRIDGE: for 0 < ε, S := uncenteredScatter z + " ++
      "ε • 1 is PosDef and log (capital (exp (β I_φ)) ((det S)^α)) = -burgLogDetFreeEnergy " ++
      "= β I_φ + α log det S, bridging uncenteredScatter to N • nematicCov z (0 < N) and " ++
      "causalGramSum",
    paper := "Foundation/Rung0_Substrate/{Capital,SpectralLoheNystromDuality," ++
      "CausalBurgShermanMorrison}.lean" }

-- Family 2 (4 nodes: 2 `.mathematics`, 2 `.rooted`)
def node_gradientFlow_energyReserve_capital_ascent_and_legal : NodeMeta :=
  { decl := ``gradientFlow_energyReserve_capital_ascent_and_legal, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "UNIFIED LYAPUNOV FOLDING (dH/dt ≤ 0 ⟹ dC/dt ≥ 0): on a real Hilbert space F, " ++
      "along gradient descent φ̇ = -∇H, energy descends at -‖∇H‖², reserve capital ascends at " ++
      "ρ ‖∇H‖² (≥ 0 when 0 ≤ ρ), and on [t₀, t₁] (t₀ ≤ t₁, 0 ≤ ρ) satisfies H(φ t₁) ≤ H(φ t₀), " ++
      "CapitalLegal, nonnegative production, and legalityGate acceptance",
    paper := "Foundation/Rung0_Substrate/{Ascent,Capital,CertifiedCoherenceGrowth}.lean" }

def node_su2_lohe_capital_ascent_rate_and_spine_bridge : NodeMeta :=
  { decl := ``su2_lohe_capital_ascent_rate_and_spine_bridge, rung := 0, kind := .proven,
    root := .rooted, imports := [],
    title := "SPINE-ROOTED MOTHER-SPINE / SU(2) CAPITAL ASCENT BRIDGE: for row-i₀-symmetric " ++
      "K and unit q : Fin N → ℍ, links MotherSpine.su2TwistedEnergy (R ≡ 1) with " ++
      "SpineSU2.su2Energy and SpineSU2.su2Flow (= toMatrixℂ (2 • v)); any single-site " ++
      "unit-sphere curve γ with γ 0 = q i₀ and HasDerivAt γ v 0 has s = 0 derivatives " ++
      "-4 ‖v‖² (energy) and +4 ρ ‖v‖² (reserve capital, ≥ 0 when 0 ≤ ρ); existence certified",
    paper := "Foundation/Rung0_Substrate/{MotherSpine,SpineSU2,BridgeLohe,Capital}.lean" }

def node_coherenceCapital_PR_quat_ascent_eq_su2Flow_add_nematic : NodeMeta :=
  { decl := ``coherenceCapital_PR_quat_ascent_eq_su2Flow_add_nematic, rung := 0, kind := .proven,
    root := .rooted, imports := [],
    title := "SPINE-ROOTED MULTIPLICATIVE COHERENCE CAPITAL ON SU(2) ≅ S³: for unit q, " ++
      "row-i₀-symmetric K, 0 < I_φ, and any p, C_p = capital (-SpineSU2.su2Energy/2) (PR^p) " ++
      "and unique constrained spherical gradient t of log C_p maps via toMatrixℂ (2 • t) to " ++
      "(2/I_φ) • (SpineSU2.su2Flow + toMatrixℂ (2 • loheRHS (q i₀) (γ_auto • " ++
      "innerCovApply q (q i₀))))",
    paper := "Foundation/Rung0_Substrate/{SpineSU2,BridgeLohe,Capital," ++
      "SpectralLoheNystromDuality}.lean" }

def node_discrete_capital_ascent_certified_trace : NodeMeta :=
  { decl := ``discrete_capital_ascent_certified_trace, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "CERTIFIED DISCRETE CAPITAL ASCENT TRACE & GATED TELESCOPING: monotone discrete " ++
      "traces satisfy CapitalLegal, CertifiedStep, legalityGate preservation, and telescoping " ++
      "production; legalityGate-filtered streams (gatedTrace) are unconditionally monotone",
    paper := "Foundation/Rung0_Substrate/{Capital,CertifiedCoherenceGrowth}.lean" }

-- Family 3 (2 nodes: all `.mathematics`)
def node_shermanMorrison_infoGain_step_thermodynamic_bound : NodeMeta :=
  { decl := ``shermanMorrison_infoGain_step_thermodynamic_bound, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "ONE-STEP SHERMAN–MORRISON THERMODYNAMIC CAPITAL BOUND: for S.PosDef, " ++
      "nonnegative rank-1 log-det innovation I_sm := log (1 + z ⬝ᵥ S⁻¹ *ᵥ z) instantiates " ++
      "suppliedResource to bound scale * ΔC ≤ beta * W + I_sm under explicit " ++
      "IsCapitalNegentropyConversion and IsOpenSystemResourceLedger premises",
    paper := "Foundation/Rung0_Substrate/{CoherenceCapitalThermodynamics," ++
      "CausalBurgShermanMorrison}.lean" }

def node_shermanMorrison_cumulative_thermodynamic_capital_ledger : NodeMeta :=
  { decl := ``shermanMorrison_cumulative_thermodynamic_capital_ledger, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "CUMULATIVE THERMODYNAMIC CAPITAL LEDGER VIA CAUSAL LOG-DET TELESCOPING: " ++
      "for 0 < ε₀, telescoping stepwise IsCapitalNegentropyConversion and " ++
      "IsOpenSystemResourceLedger premises across t < T yields " ++
      "scale * (C T - C 0) ≤ beta * ∑_{t < T} W t + (log det(causalGramSum ε₀ z T) - D log ε₀)",
    paper := "Foundation/Rung0_Substrate/{CoherenceCapitalThermodynamics," ++
      "CausalBurgShermanMorrison}.lean" }

-- Family 4 (3 nodes: all `.mathematics`)
def node_rank1_collapse_coherent_bond_and_npd_zero : NodeMeta :=
  { decl := ``rank1_collapse_coherent_bond_and_npd_zero, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "RANK-1 COLLAPSE ⟹ COHERENT BONDS, NON-SPLITTING & npd comp N = 0: rank-1 " ++
      "unit-sphere consensus on connected graph (and unique spectrahedron minimizer " ++
      "waterfillGram hK γ (d - γ) for connected d-regular 0 < γ ≤ μ_F) satisfies CoherentBond " ++
      "and ¬ Splits for τ ≤ 1, plus npd comp N = 0 via npd_eq_zero_iff for any comp with " ++
      "comp N < 2",
    paper := "Foundation/Rung0_Substrate/{NestedDepth,SpectralLoheNystromDuality}.lean" }

def node_sphere_spawn_consensus_is_global_argmin : NodeMeta :=
  { decl := ``sphere_spawn_consensus_is_global_argmin, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "HIGH-DIMENSIONAL S(E) SPAWN-IS-DESCENT (ANALOGUE OF Growth.lean): for local " ++
      "field v := ∑ k_j • Z_j ≠ 0 in any real inner-product space E, z⋆ := ‖v‖⁻¹ • v is the " ++
      "unique unit-sphere global minimizer of sphereSpawnEnergy k Z (value -‖v‖ < 0) and " ++
      "satisfies tangentProj z⋆ v = 0",
    paper := "Foundation/Rung0_Substrate/CoherenceCapitalPlatonicLohe.lean " ++
      "(S(E) analogue of Growth.lean)" }

def node_sphere_differentiation_separates_collided_pair : NodeMeta :=
  { decl := ``sphere_differentiation_separates_collided_pair, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "HIGH-DIMENSIONAL S(E) DIFFERENTIATION (ANALOGUE OF Growth.lean): for unit " ++
      "u, w with -1 < ⟪u, w⟫ < 1 and 0 < a, b, consensus z₁⋆ := ‖a • u + b • w‖⁻¹ • " ++
      "(a • u + b • w) strictly separates from u (0 < ‖z₁⋆ - u‖, 0 < ‖z₁⋆ - u‖², z₁⋆ ≠ u) " ++
      "and strictly lowers sphereSpawnEnergy below u",
    paper := "Foundation/Rung0_Substrate/CoherenceCapitalPlatonicLohe.lean " ++
      "(S(E) analogue of Growth.lean)" }

-- Family 5 (3 concrete non-vacuity witness nodes: all `.mathematics`)
def node_witness_coherenceCapital_PR_fin2 : NodeMeta :=
  { decl := ``witness_coherenceCapital_PR_fin2, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "CONCRETE K₂ COHERENCE CAPITAL WITNESS: for K := !![2, 1; 1, 2], C₁ rises " ++
      "6 → 8 (PR 1 → 2, γ_auto 6 → 8), verifies c = 3 scale invariance and second variation " ++
      "8/3 > 0, and kernel-certifies K.PosDef, diffusionNystromTrace hK = 4, " ++
      "((2:ℝ)/4) • diffusionNystromHalfGram hK = G_Nys, and Theorem 1.5 p = 1/2 fixed point " ++
      "matrixSelfTuningGamma (1/2) K G_Nys = 4 with unique spectrahedron minimality",
    paper := "Foundation/Rung0_Substrate/CoherenceCapitalPlatonicLohe.lean (K₂ witness)" }

def node_witness_sphere_spawn_and_differentiation_fin2 : NodeMeta :=
  { decl := ``witness_sphere_spawn_and_differentiation_fin2, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "CONCRETE D = 2 SPHERE SPAWN & DIFFERENTIATION WITNESS: for a = 3, b = 4, " ++
      "u = e₀, w = e₁ in EuclideanSpace ℝ (Fin 2), ‖v‖ = 5, z⋆ = ![3/5, 4/5], energy drops " ++
      "-3 → -5 (global S¹ argmin), and squared chord separation is ‖z⋆ - u‖² = 4/5",
    paper := "Foundation/Rung0_Substrate/CoherenceCapitalPlatonicLohe.lean (D = 2 witness)" }

def node_witness_thermodynamic_shermanMorrison_ledger_fin2 : NodeMeta :=
  { decl := ``witness_thermodynamic_shermanMorrison_ledger_fin2, rung := 0, kind := .proven,
    root := .mathematics, imports := [],
    title := "CONCRETE ZERO-WORK 2-STEP THERMODYNAMIC SHERMAN–MORRISON WITNESS: for ε₀ = 1/2, " ++
      "z 0 = ![1, 0], z 1 = ![3/5, 4/5], W ≡ 0, instantiates cumulative thermodynamic ledger " ++
      "with nonnegative entropy production and exact saturation " ++
      "C 2 - C 0 = log det(causalGramSum (1/2) z 2) - 2 log (1/2) = log 3 + log (63/25) > 0",
    paper := "Foundation/Rung0_Substrate/{CoherenceCapitalThermodynamics," ++
      "CausalBurgShermanMorrison}.lean" }

end RegisteredNodes

end Foundation.Rung0.CoherenceCapitalLohe
