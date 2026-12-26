/-
Rung 0 (substrate) — FOLDCORE COLD-BLOCK REPRESENTATION, NON-COMMUTATIVE AFFINE GAUGE FOLDING,
COHERENCE-CAPITAL COLD-INDEX RADAR, AND KNIFE-EDGE / BINARY-FRONTIER BRIDGE (Module 23).

Connects and extends already-certified Rung-0 modules (`root := .mathematics`, `rung := 0`,
zero substrate-spine objects):
  - `FoldCoreVirtualMemoryLaws` (Module 22: `bHot`, `sHot`, `blockAligned_causal_partition_and_hot_bounds`,
    `attnUnfold`, `attnFold`, `monoid_fold_unfold_conservation_and_block_deriv`, `blockCeiling`),
  - `FlatFoldRuntime` (`FlatFoldNode`, `FoldArchive`, `meanSummary`, `BinaryFoldFrontier`,
    `occupied_bin_count_le`, `live_flat_frontier_le`),
  - `CoherenceCapitalPlatonicLohe` (plus its upstream namespaces `ZeroNNFrontier`, `SpectralLoheNystrom`,
    `UniversalCouplingManifold`: `alignmentObservable`, `spectralCoherenceCapital`, `selfTuningGamma`,
    `coherenceCapital_PR_both_required_and_pos`, `coherenceCapital_PR_stationary_iff_selfTuning_nematic`,
    `coherenceCapital_PR_fiedler_instability`),
  - `ChiralStrategyAndGaugeComposition` (`gaugeRot01`, `gaugeRot12`), `SemanticManifoldBridge`
    (`relChain`), and `PlatonicProcrustes` (`IsOrthogonal`).

Pure finite-dimensional real analysis, discrete index arithmetic, matrix algebra, and exact
calculus. Zero `sorry`, zero warnings, standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

WHAT IS PROVEN (5 registered headline theorems with `NodeMeta` declarations):
1. **Part 1 — Concrete `FoldCore → FlatFoldRuntime` Cold-Block Construction & Collision Obstruction
   (`foldCore_flatFoldRuntime_correspondence_and_collision_obstruction`):**
   - Constructs a concrete right-linear `FlatFoldNode` (`foldColdBlock`) over the `B` unit-mass token
     positions of any cold block `b < bHot B W_blks t` (`0 < B`, `0 < W_blks`), proving:
     (a) `mass = B`, exact contiguous ordered leaf list `coveredLeaves = List.range' (b * B) B`
         (hence length `B` and `List.Nodup`), `coldArchive.leaves = coveredLeaves`, `sHot B W_blks t ≤ t`,
         every archived position `j ∈ coldArchive.leaves` lies in `[b * B, sHot B W_blks t)`,
         and `meanSummary = (B : ℝ)⁻¹ * ∑ o : Fin B, v o`;
     (b) **Constant-block conservation link:** whenever `∀ o : Fin B, v o = v_b`,
         `node.meanSummary = v_b`, `∀ o : Fin B, v o = node.meanSummary`, and transporting Module 22's
         `monoid_fold_unfold_conservation_and_block_deriv` along `meanSummary = v_b` gives
         `attnUnfold s_ctx v_ctx B s_b (fun _ : Fin D => v_b) = attnFold s_ctx v_ctx B s_b (fun _ : Fin D => node.meanSummary)`
         (where scalar `v_b` is broadcast across the `Fin D` output coordinates);
     (c) **Merge-order blindness & averaged-payload non-reconstruction:** for ANY `m > 0` and ANY
         `v₁, v₂ : ℝ`, merging two equal-mass singleton `FlatFoldNode`s in swapped merge order
         `(v₁, v₂)` vs `(v₂, v₁)` or replacing both payloads by `(v₁ + v₂) / 2` produces identical
         `(mass, summaryMoment, meanSummary)`, while `coldArchive.leaves` preserves `[1, 2]` vs
         `[2, 1]` (and `[1, 2]` for the averaged node).
2. **Part 2 — Non-Commutative Affine Gauge Fold Monoid `Mat_D(ℝ) ⋉ ℝ^D`, `O(D)` Submonoid & Involution Parity
   (`noncommutative_affine_gauge_fold_monoid_and_parity`):**
   - Upgrades commutative block averaging to the affine semi-direct product monoid
     `GaugeFoldState D` (`Mat_D(ℝ) ⋉ ℝ^D`, carrying no baked-in orthogonality constraint; `O(D)`
     submonoid closure — both identity and composition — is proved separately via `IsOrthogonal`)
     with `gaugeFoldComp (R₂, z₂) (R₁, z₁) = (R₂ * R₁, R₂ *ᵥ z₁ + z₂)`:
     (a) Left/right identity, strict associativity, exact monoid action (`gaugeFoldAction` identity
         and composition laws), `O(D)` submonoid identity & composition closure (`IsOrthogonal`),
         exact matrix-product compatibility `(gaugeFoldList (w.map ...)).R = relChain R w` (for any
         `Tok : Type`), and exact prefix–clause–suffix associative factorization;
     (b) Commutative vector mean has zero order-reversal gap for all `x, y`, whereas for EVERY `3 ≤ D`
         the orthogonal packets `s₁ = (gaugeRot01 D, e₁)` and `s₂ = (gaugeRot12 D, e₁)` (`e₁` = 0-based
         coordinate 1) satisfy `IsOrthogonal s₁.R`, `IsOrthogonal s₂.R`, matrix non-commutativity
         `(s₁.R * s₂.R) ⟨0, _⟩ ⟨2, _⟩ = 1 ≠ 0 = (s₂.R * s₁.R) ⟨0, _⟩ ⟨2, _⟩`, and affine coordinate-2
         separation `(gaugeFoldComp s₁ s₂).z ⟨2, _⟩ = 0 ≠ 1 = (gaugeFoldComp s₂ s₁).z ⟨2, _⟩`;
     (c) Concrete `O(D)` involution witness `-(1 : Matrix (Fin D) (Fin D) ℝ)` (`IsOrthogonal (-1)` and
         `(-1) * (-1) = 1`) plus the general matrix involution parity law: for ANY `R_neg` with
         `R_neg * R_neg = 1`, `R_neg ^ (2 * n) = 1` and `R_neg ^ (2 * n + 1) = R_neg` for every `n : ℕ`.
3. **Part 3 — Cold-Block Radar Index Coherence Capital Law
   (`foldCore_cold_index_coherence_capital_radar_law`):**
   - Operates on an abstract `M`-tuple (`0 < M`) of unit-sphere centroids `Z : Fin M → Fin D → ℝ`:
     (a) Rank-1 collapse (`∀ b, Z b = u`) yields `PR(gramMatrix Z) = 1`, exact zero radar margin
         `dot q (Z b₁) - dot q (Z b₂) = 0` for EVERY query `q`, and (re-exporting
         `coherenceCapital_PR_fiedler_instability`, non-vacuous for `2 ≤ M` and `2 ≤ D`) makes rank-1
         collapse a strict local minimum of `spectralCoherenceCapital 1 K` along every unit-sphere
         perturbation curve `(u, v, w)` with symmetric `d`-regular `K` (`0 < d`), `v ⟂ u`, centered
         `w ≠ 0`, and Rayleigh quotient `> -d`;
     (b) Per-block `b₀` first-order tangent-line `deriv = 0` condition of `spectralCoherenceCapital p K`
         (`0 < I_φ`, row-`b₀`-symmetric `K`, arbitrary `p : ℝ`, re-exporting
         `coherenceCapital_PR_stationary_iff_selfTuning_nematic`) holds iff `Z` satisfies Nematic Lohe
         tangent stationarity at `b₀` with coefficient `γ_auto = (2 * p * I_φ * PR) / M`;
     (c) Universal upper bound `participationRatio (gramMatrix Z) ≤ M` for EVERY unit-sphere `Z`,
         attained (`gramMatrix Z = 1`, `PR(gramMatrix Z) = M`) by any
         orthonormal family (as an unformalized linear-algebra remark, such families exist iff `M ≤ D`), where target query `q = Z bStar` yields exact
         radar margin `β` against every distractor `b ≠ bStar`, exact softmax target probability
         `coldRadarTargetProb M β = 1 / (1 + ((M - 1 : ℕ) : ℝ) * exp (-β))` for all `β : ℝ`, and
         strict concentration `1 / M < coldRadarTargetProb M β` whenever `0 < β` and `2 ≤ M`.
4. **Part 4 — Two-Fact Knife-Edge Collision Error Identity & Certified Binary-Frontier Cold-Tier Bound
   (`knifeEdge_twoFact_collision_error_and_nested_frontier_law`):**
   - (a) Ties `twoFactFoldMean v₁ v₂ = (v₁ + v₂) / 2` directly to `FlatFoldNode.meanSummary` of two
         equal-mass singletons, and proves the exact closed-form discrepancy between local 2-fact
         softmax unfolding `twoFactUnfoldMean s₁ s₂ v₁ v₂` and `twoFactFoldMean v₁ v₂`:
         `err = ((exp s₁ - exp s₂) / (2 * (exp s₁ + exp s₂))) * (v₁ - v₂) = (1/2) * Real.tanh ((s₁ - s₂)/2) * (v₁ - v₂)`,
         vanishing iff `s₁ = s₂ ∨ v₁ = v₂`, with strict absolute-error bounds
         `0 < |err| ∧ |err| < |v₁ - v₂| / 2` whenever `s₁ ≠ s₂ ∧ v₁ ≠ v₂`;
   - (b) Re-exports `BinaryFoldFrontier.occupied_bin_count_le` (`occupiedLevels.card ≤ Nat.log 2 T + 1`)
         and `BinaryFoldFrontier.live_flat_frontier_le` (`recent.length + occupiedLevels.card ≤ W + (Nat.log 2 T + 1)`),
         and bridges them directly to Module 22's `blockCeiling 16`: for EVERY power-of-2 length
         `T = 2^k` with `8 ≤ k` (`T ≥ 256`) and EVERY certified `frontier : BinaryFoldFrontier Leaf (2^k) W`,
         `frontier.occupiedLevels.card ≤ Nat.log 2 (2^k) + 1 < blockCeiling 16 (2^k)` (hot window `W` excluded).
5. **Part 5 — Concrete Non-Vacuity Witness (`module23_nonvacuity_witness`):**
   - Kernel-checks concrete finite witnesses discharging key hypotheses of Theorems 1–4 (`b < bHot`,
     `3 ≤ D`, involution, Fiedler side-conditions, `0 < I_φ`, orthonormality, `s₁ ≠ s₂ ∧ v₁ ≠ v₂`,
     and `BinaryFoldFrontier` inhabitation):
     (1) Theorem 1 at `B = 16, W_blks = 4, t = 85, b = 1` (`mass = 16`, `coveredLeaves = List.range' 16 16`,
         `meanSummary = 3`, archived leaves in `[16, 32)`) plus merge-order swap `(1, -1)` vs `(-1, 1)`
         sharing `(mass = 2, summaryMoment = 0, meanSummary = 0)` with leaves `[1, 2]` vs `[2, 1]`;
     (2) Theorem 2 at `D = 3`: `IsOrthogonal (gaugeRot01 3)`, `IsOrthogonal (gaugeRot12 3)`, matrix
         non-commutativity `(R01 * R12) 0 2 = 1 ≠ 0 = (R12 * R01) 0 2`, affine coordinate-2 separation
         `0 ≠ 1`, and `(-1)^2 = 1`, `(-1)^3 = -1`;
     (3) Theorem 3 at `M = 2, D = 2, K = 1` (identity matrix): rank-1 `PR = 1` AND strict local
         minimum witness along `(u = e₀, v = e₁, w = ![1, -1], d = 1)`, hypothesis-discharge witness
         for 3(b) at `b₀ = 0` evaluating `selfTuningGamma 1 1 Z = 4`, AND orthonormal `PR = 2`
         with explicit softmax target probability `9/10 > 1/2` at `β = Real.log 9`;
     (4) Theorem 4(a) at `(Real.log 3, 0, 1, -1)`: exact `twoFactUnfoldMean = 1/2`, `twoFactFoldMean = 0`,
         `(1/2) * tanh((log 3 - 0)/2) * (1 - (-1)) = 1/2`, and `0 < |err| < |1 - (-1)| / 2`;
     (5) Theorem 4(b) with an explicit `BinaryFoldFrontier ℕ (2 ^ 8) 64` inhabitant (1 level-8 bin
         covering the 256 distinct leaves `List.range' 0 256`, `occupiedLevels.card = 1 < 16 = blockCeiling 16 256`)
         plus `T = 16,384 = 2^14` cold-tier level bound `15 < 1024` (hot window `W` excluded).

HARD BOUNDARY (do not round up):
- (i) Pure finite-dimensional mathematics (`root := .mathematics`). No PyTorch autograd tape, no
      learned parameter convergence, no empirical WikiText NLL, and no empirical retrieval accuracy
      are formalized here. `NodeMeta.imports := []` follows `Foundation.Meta` (external carried
      results only; Lean-level module dependencies are extracted automatically by `Tools/GenViews.lean`).
- (ii) Theorem 1 is a one-way construction of a right-linear `FlatFoldNode` over a single scalar
       payload channel (`v : Fin B → ℝ`, reusing `start` as merge node ids); in 1(b), Module 22's
       `attnUnfold` already takes a single shared scalar logit `s_b` across all `B` tokens, scalar
       `v_b` is broadcast across `Fin D` output coordinates, and the equality is Module 22's identity
       transported along `meanSummary = v_b`. It does not formalize multi-channel GPU memory layouts
       or untrusted external runtime receipts beyond `FlatFoldRuntime`'s existing predicates.
- (iii) `GaugeFoldState D` in Theorem 2 is the full affine monoid `Mat_D(ℝ) ⋉ ℝ^D` (no orthogonality
        field is bundled into the structure); closure of the orthogonal-linear submonoid `O(D) ⋉ ℝ^D`
        (`IsOrthogonal`) is proved separately. No theorem here links `GaugeFoldState` directly to
        `FlatFoldNode`, `attnFold`, or `meanSummary`. No `det = +1` (`SO(D)`) condition is formalized
        here, the `relChain` clause is quantified over `Tok : Type` (universe 0), and Theorem 2 does
        not claim empirical language syntax reduces to static per-word matrices.
- (iv) Theorem 3 operates on an abstract unit-sphere configuration `Z : Fin M → Fin D → ℝ` with no
       `FoldCore` structure in its statement; 3(a)-Fiedler and 3(b) re-export upstream theorems from
       `CoherenceCapitalPlatonicLohe` (3(a)-Fiedler requires `2 ≤ M` and `2 ≤ D` for non-vacuity and
       certifies strict local minimality along the shared 2-plane curve family
       `i ↦ cos(ε wᵢ) • u + sin(ε wᵢ) • v` — not arbitrary independent tangent directions — without
       formalizing gradient-ascent ODEs; 3(b) states per-block `b₀` first-order tangent-line
       `deriv = 0` equivalence for arbitrary real `p` without exporting ambient differentiability
       directly in this file; in 3(c), `PR ≤ M` holds for all `0 < M` while, as an unformalized
       linear-algebra remark, orthonormal attainment requires `M ≤ D`). As an unformalized
       implementation remark, raw FoldCore cold-block means require explicit spherical normalization
       (`Z_IR(b) / ‖Z_IR(b)‖`, requiring nonzero mean) to lie on `S^{D-1}`.
- (v) Theorem 4(a) compares the local 2-fact scalar softmax `twoFactUnfoldMean` against
      `twoFactFoldMean` (tied explicitly to `FlatFoldNode.meanSummary`, not to `attnUnfold` with
      arbitrary context `s_ctx`). Part 1's right-linear `foldColdBlock` and Part 4(b)'s balanced
      `BinaryFoldFrontier` are independent constructions (no theorem places `foldColdBlock` inside a
      binary frontier bin). Theorem 4(b) certifies `frontier.occupiedLevels.card ≤ Nat.log 2 (2^k) + 1 < blockCeiling 16 (2^k)`
      comparing cold-tier binary bins against the conservative total flat-block ceiling
      `blockCeiling 16 (2^k)` (hot window `W` EXCLUDED and no matched-window comparison against
      `bHot` is proved; as an unformalized arithmetic remark, including `W > 0` requires larger `k`,
      e.g., `k ≥ 11` for `W = 64`), and our Theorem 5 frontier witness uses distinct leaves
      `List.range' 0 256` (reusing `start` as merge node ids). Neither dynamic merge/eviction
      latency nor attention scoring over multi-level binary bins is formalized.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.FoldCoreVirtualMemoryLaws
import Foundation.Rung0_Substrate.FlatFoldRuntime
import Foundation.Rung0_Substrate.CoherenceCapitalPlatonicLohe
import Foundation.Rung0_Substrate.ChiralStrategyAndGaugeComposition

set_option linter.unusedVariables.analyzeTactics true

namespace Foundation.Rung0.FoldCoreGaugeCapitalBridge

open Foundation.Meta
open Foundation.Rung0
open Foundation.Rung0.FoldCoreVirtualMemory
open Foundation.Rung0.CoherenceCapitalLohe
open Foundation.Rung0.SpectralLoheNystrom
open Foundation.Rung0.UniversalCouplingManifold
open Foundation.Rung0.ZeroNNFrontier
open Foundation.Rung0.PlatonicProcrustes
open Foundation.Rung0.SemanticManifoldBridge
open Foundation.Rung0.ChiralStrategyAndGaugeComposition
open scoped BigOperators Matrix

/-! ## Part 1: Concrete `FoldCore → FlatFoldRuntime` Cold-Block Construction & Collision Obstruction -/

section FlatFoldCorrespondence

/-- Build a `FlatFoldNode ℕ ℕ ℕ` folding `n + 1` unit-mass leaves at consecutive token positions
    `start, start + 1, …, start + n` with scalar payloads `f 0, …, f n` (total mass `n + 1`). -/
def foldUnitSlice : (n : ℕ) → (start : ℕ) → (Fin (n + 1) → ℝ) → FlatFoldNode ℕ ℕ ℕ
  | 0, start, f =>
      FlatFoldNode.singleton start start start 1 (f 0) one_pos
  | n + 1, start, f =>
      let left := FlatFoldNode.singleton start start start 1 (f 0) one_pos
      let right := foldUnitSlice n (start + 1) (fun i => f i.succ)
      FlatFoldNode.merge start start left right

private lemma foldUnitSlice_props :
    ∀ (n start : ℕ) (f : Fin (n + 1) → ℝ),
      (foldUnitSlice n start f).mass = ((n + 1 : ℕ) : ℝ) ∧
      (foldUnitSlice n start f).summaryMoment = ∑ i : Fin (n + 1), f i ∧
      (foldUnitSlice n start f).coveredLeaves = List.range' start (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro start f
      refine ⟨?_, ?_, ?_⟩
      · simp [foldUnitSlice, FlatFoldNode.singleton]
      · simp [foldUnitSlice, FlatFoldNode.singleton]
      · simp [foldUnitSlice, FlatFoldNode.singleton]
  | succ n ih =>
      intro start f
      obtain ⟨hm, hs, hleaves⟩ := ih (start + 1) (fun i => f i.succ)
      refine ⟨?_, ?_, ?_⟩
      · simp only [foldUnitSlice, FlatFoldNode.merge_mass, FlatFoldNode.singleton, hm]
        push_cast
        ring
      · simp only [foldUnitSlice, FlatFoldNode.merge_summaryMoment, FlatFoldNode.singleton,
          one_mul, hs, Fin.sum_univ_succ]
      · simp only [foldUnitSlice, FlatFoldNode.merge_leaves, FlatFoldNode.singleton, hleaves,
          List.singleton_append, List.range'_succ]

/-- Concrete `FlatFoldNode` representing cold block `b` of size `B` (`0 < B`) carrying scalar
    payloads `v : Fin B → ℝ`. -/
def foldColdBlock {B : ℕ} (hB : 0 < B) (b : ℕ) (v : Fin B → ℝ) : FlatFoldNode ℕ ℕ ℕ :=
  match B, hB, v with
  | n + 1, _, v => foldUnitSlice n (b * (n + 1)) v

private lemma foldColdBlock_props {B : ℕ} (hB : 0 < B) (b : ℕ) (v : Fin B → ℝ) :
    (foldColdBlock hB b v).mass = (B : ℝ) ∧
    (foldColdBlock hB b v).summaryMoment = ∑ o : Fin B, v o ∧
    (foldColdBlock hB b v).coveredLeaves = List.range' (b * B) B := by
  cases B with
  | zero => exact absurd hB (Nat.lt_irrefl 0)
  | succ n => exact foldUnitSlice_props n (b * (n + 1)) v

/-- **Theorem 1 (Concrete `FoldCore → FlatFoldRuntime` Cold-Block Construction & Collision Obstruction):**
    1. For ANY cold block `b < bHot B W_blks t` (`0 < B`, `0 < W_blks`) with scalar payloads
       `v : Fin B → ℝ`, the archive-backed node `node := foldColdBlock hB b v` satisfies:
       - `node.mass = B`, exact contiguous ordered leaf list `node.coveredLeaves = List.range' (b * B) B`
         (hence `node.coveredLeaves.length = B` and `node.coveredLeaves.Nodup`), and
         `node.coldArchive.leaves = node.coveredLeaves`;
       - `sHot B W_blks t ≤ t` and every archived leaf `j ∈ node.coldArchive.leaves` lies in
         `[b * B, sHot B W_blks t)`;
       - `node.meanSummary = (B : ℝ)⁻¹ * ∑ o : Fin B, v o`.
    2. **Constant-block conservation link:** whenever `∀ o : Fin B, v o = v_b`,
       `node.meanSummary = v_b`, `∀ o : Fin B, v o = node.meanSummary`, and transporting Module 22's
       `monoid_fold_unfold_conservation_and_block_deriv` along `meanSummary = v_b` yields
       `attnUnfold s_ctx v_ctx B s_b (fun _ : Fin D => v_b) = attnFold s_ctx v_ctx B s_b (fun _ : Fin D => node.meanSummary)`
       (scalar `v_b` broadcast across the `Fin D` output coordinates).
    3. **Merge-order blindness & averaged-payload non-reconstruction:** for ANY `m > 0` and ANY
       `v₁, v₂ : ℝ`, merging two equal-mass singleton `FlatFoldNode`s in swapped merge order
       `(v₁, v₂)` vs `(v₂, v₁)` or replacing both payloads by `(v₁ + v₂) / 2` yields identical
       `(mass, summaryMoment, meanSummary)` while `coldArchive.leaves` preserves `[1, 2]` vs
       `[2, 1]` (and `[1, 2]` for `n_avg`). -/
theorem foldCore_flatFoldRuntime_correspondence_and_collision_obstruction
    {B W_blks : ℕ} (hB : 0 < B) (hW : 0 < W_blks) (t b : ℕ) (hb : b < bHot B W_blks t)
    (v : Fin B → ℝ) :
    let node := foldColdBlock hB b v
    (node.mass = (B : ℝ) ∧
     node.coveredLeaves = List.range' (b * B) B ∧
     node.coveredLeaves.length = B ∧
     node.coveredLeaves.Nodup ∧
     node.coldArchive.leaves = node.coveredLeaves ∧
     sHot B W_blks t ≤ t ∧
     (∀ j ∈ node.coldArchive.leaves, b * B ≤ j ∧ j < sHot B W_blks t) ∧
     node.meanSummary = (B : ℝ)⁻¹ * ∑ o : Fin B, v o) ∧
    (∀ (v_b : ℝ), (∀ o : Fin B, v o = v_b) →
      node.meanSummary = v_b ∧
      (∀ o : Fin B, v o = node.meanSummary) ∧
      ∀ {M D : ℕ} (s_ctx : Fin M → ℝ) (v_ctx : Fin M → Fin D → ℝ) (s_b : ℝ),
        attnUnfold s_ctx v_ctx B s_b (fun _ : Fin D => v_b) =
          attnFold s_ctx v_ctx B s_b (fun _ : Fin D => node.meanSummary)) ∧
    (∀ (m : ℝ) (hm : 0 < m) (v₁ v₂ : ℝ),
      let n_ab := FlatFoldNode.merge (0 : ℕ) 0
        (FlatFoldNode.singleton 1 1 (1 : ℕ) m v₁ hm)
        (FlatFoldNode.singleton 2 2 (2 : ℕ) m v₂ hm)
      let n_ba := FlatFoldNode.merge (0 : ℕ) 0
        (FlatFoldNode.singleton 2 2 (2 : ℕ) m v₂ hm)
        (FlatFoldNode.singleton 1 1 (1 : ℕ) m v₁ hm)
      let μ := (v₁ + v₂) / 2
      let n_avg := FlatFoldNode.merge (0 : ℕ) 0
        (FlatFoldNode.singleton 1 1 (1 : ℕ) m μ hm)
        (FlatFoldNode.singleton 2 2 (2 : ℕ) m μ hm)
      n_ab.mass = n_ba.mass ∧ n_ab.summaryMoment = n_ba.summaryMoment ∧
      n_ab.meanSummary = n_ba.meanSummary ∧
      n_ab.mass = n_avg.mass ∧ n_ab.summaryMoment = n_avg.summaryMoment ∧
      n_ab.meanSummary = n_avg.meanSummary ∧
      n_ab.coldArchive.leaves = [1, 2] ∧ n_ba.coldArchive.leaves = [2, 1] ∧
      n_avg.coldArchive.leaves = [1, 2]) := by
  intro node
  obtain ⟨hm, hs, hleaves⟩ := foldColdBlock_props hB b v
  obtain ⟨⟨hsHot_le_t, hcold_lt⟩, _, _⟩ := blockAligned_causal_partition_and_hot_bounds hB hW t
  have hmean : node.meanSummary = (B : ℝ)⁻¹ * ∑ o : Fin B, v o := by
    simp [FlatFoldNode.meanSummary, node, hm, hs]
  have hlen : node.coveredLeaves.length = B := by
    rw [show node.coveredLeaves = List.range' (b * B) B from hleaves, List.length_range']
  have hnodup : node.coveredLeaves.Nodup := by
    rw [show node.coveredLeaves = List.range' (b * B) B from hleaves]
    exact List.nodup_range'
  refine ⟨⟨hm, hleaves, hlen, hnodup, node.archive_exact, hsHot_le_t, ?_, hmean⟩, ?_, ?_⟩
  · intro j hj
    rw [node.archive_exact, show node.coveredLeaves = List.range' (b * B) B from hleaves,
      List.mem_range'] at hj
    obtain ⟨o, ho, rfl⟩ := hj
    simp only [one_mul]
    exact ⟨Nat.le_add_right _ _, hcold_lt b o hb ho⟩
  · intro v_b hunif
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
    have hsum_unif : ∑ o : Fin B, v o = (B : ℝ) * v_b := by
      simp [hunif]
    have hmv : node.meanSummary = v_b := by
      rw [hmean, hsum_unif, ← mul_assoc, inv_mul_cancel₀ hBne, one_mul]
    refine ⟨hmv, fun o => (hunif o).trans hmv.symm, ?_⟩
    intro M D s_ctx v_ctx s_b
    rw [hmv]
    exact (monoid_fold_unfold_conservation_and_block_deriv.1 hB s_ctx v_ctx s_b (fun _ => v_b)).2
  · intro m hm v₁ v₂
    dsimp only
    have hmne : (m + m) ≠ 0 := ne_of_gt (add_pos hm hm)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [FlatFoldNode.merge, FlatFoldNode.singleton]
    · simp [FlatFoldNode.merge, FlatFoldNode.singleton]; ring
    · simp only [FlatFoldNode.merge, FlatFoldNode.singleton, FlatFoldNode.meanSummary]; ring
    · simp [FlatFoldNode.merge, FlatFoldNode.singleton]
    · simp [FlatFoldNode.merge, FlatFoldNode.singleton]; ring
    · simp only [FlatFoldNode.merge, FlatFoldNode.singleton, FlatFoldNode.meanSummary]
      field_simp [hmne]
      ring
    · rfl
    · rfl
    · rfl

end FlatFoldCorrespondence

/-! ## Part 2: Non-Commutative Affine Gauge Fold Monoid (`Mat_D(ℝ) ⋉ ℝ^D`), `O(D)` Submonoid & Parity -/

section NonCommutativeGaugeFold

/-- An affine gauge fold packet `(R, z) ∈ Mat_D(ℝ) ⋉ ℝ^D`:
    `R` is the composed block linear transport matrix and `z` is the accumulated transported state.
    Orthogonality (`IsOrthogonal R`, i.e., `R ∈ O(D)`) is proved separately as a closed submonoid. -/
structure GaugeFoldState (D : ℕ) where
  R : Matrix (Fin D) (Fin D) ℝ
  z : Fin D → ℝ

/-- Identity element `(1, 0)` of the affine gauge fold monoid `Mat_D(ℝ) ⋉ ℝ^D`. -/
def gaugeFoldId (D : ℕ) : GaugeFoldState D :=
  ⟨1, 0⟩

/-- Associative non-commutative semi-direct product composition
    `(R₂, z₂) ∘ (R₁, z₁) = (R₂ * R₁, R₂ *ᵥ z₁ + z₂)`. -/
def gaugeFoldComp {D : ℕ} (a b : GaugeFoldState D) : GaugeFoldState D :=
  ⟨a.R * b.R, a.R *ᵥ b.z + a.z⟩

/-- Exact affine monoid action of a folded gauge packet on an incoming state `x : Fin D → ℝ`. -/
def gaugeFoldAction {D : ℕ} (s : GaugeFoldState D) (x : Fin D → ℝ) : Fin D → ℝ :=
  s.R *ᵥ x + s.z

/-- Right-to-left operator-order fold of a list of gauge packets (matching `relChain` order). -/
def gaugeFoldList {D : ℕ} : List (GaugeFoldState D) → GaugeFoldState D
  | [] => gaugeFoldId D
  | s :: rest => gaugeFoldComp s (gaugeFoldList rest)

private lemma gaugeFoldComp_assoc {D : ℕ} (a b c : GaugeFoldState D) :
    gaugeFoldComp a (gaugeFoldComp b c) = gaugeFoldComp (gaugeFoldComp a b) c := by
  cases a with | mk Ra za =>
  cases b with | mk Rb zb =>
  cases c with | mk Rc zc =>
  simp only [gaugeFoldComp, Matrix.mul_assoc, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

private lemma gaugeFoldList_append {D : ℕ} (u v : List (GaugeFoldState D)) :
    gaugeFoldList (u ++ v) = gaugeFoldComp (gaugeFoldList u) (gaugeFoldList v) := by
  induction u with
  | nil =>
      simp only [List.nil_append, gaugeFoldList, gaugeFoldId, gaugeFoldComp, Matrix.one_mul,
        Matrix.one_mulVec, add_zero]
  | cons s rest ih =>
      simp only [List.cons_append, gaugeFoldList, ih, gaugeFoldComp_assoc]

private lemma gaugeFoldList_R_eq_relChain {Tok : Type*} {D : ℕ}
    (R : Tok → Matrix (Fin D) (Fin D) ℝ) (v : Tok → Fin D → ℝ) (w : List Tok) :
    (gaugeFoldList (w.map fun a => ⟨R a, v a⟩)).R = relChain R w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, gaugeFoldList, gaugeFoldComp, relChain, ih]

private lemma isOrthogonal_gaugeRot01 {D : ℕ} (hD : 3 ≤ D) : IsOrthogonal (gaugeRot01 D) := by
  rw [isOrthogonal_iff_transpose_mul_self]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h0 : 0 < D := by omega
  have h1 : 1 < D := by omega
  have hsimp : ∀ k : Fin D, (gaugeRot01 D)ᵀ i k * gaugeRot01 D k j =
      gaugeRot01 D k i * gaugeRot01 D k j := fun _ => rfl
  simp_rw [hsimp]
  by_cases hi0 : i.val = 0
  · have hsum : ∑ k : Fin D, gaugeRot01 D k i * gaugeRot01 D k j =
        gaugeRot01 D ⟨1, h1⟩ i * gaugeRot01 D ⟨1, h1⟩ j := by
      refine Finset.sum_eq_single (⟨1, h1⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro k _ hk
      have hk1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
      have h2k : ¬(2 ≤ k.val ∧ k = i) := by rintro ⟨h, rfl⟩; omega
      simp [gaugeRot01, hi0, hk1, h2k]
    rw [hsum]
    by_cases hj0 : j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      simp [gaugeRot01, hj0, hij]
    · have hij : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
      simp [gaugeRot01, hi0, hj0, hij]
  · by_cases hi1 : i.val = 1
    · have hsum : ∑ k : Fin D, gaugeRot01 D k i * gaugeRot01 D k j =
          gaugeRot01 D ⟨0, h0⟩ i * gaugeRot01 D ⟨0, h0⟩ j := by
        refine Finset.sum_eq_single (⟨0, h0⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        have h2k : ¬(2 ≤ k.val ∧ k = i) := by rintro ⟨h, rfl⟩; omega
        simp [gaugeRot01, hi1, hk0, h2k]
      rw [hsum]
      by_cases hj1 : j.val = 1
      · have hij : i = j := Fin.ext (by omega)
        simp [gaugeRot01, hj1, hij]
      · have hij : i ≠ j := fun h => hj1 (by rw [← h]; exact hi1)
        simp [gaugeRot01, hi1, hj1, hij]
    · have hi2 : i.val ≥ 2 := by omega
      have hsum : ∑ k : Fin D, gaugeRot01 D k i * gaugeRot01 D k j =
          gaugeRot01 D i i * gaugeRot01 D i j := by
        refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro k _ hki
        have h0i : ¬(k.val = 0 ∧ i.val = 1) := by omega
        have h1i : ¬(k.val = 1 ∧ i.val = 0) := by omega
        simp [gaugeRot01, h0i, h1i, hki]
      rw [hsum]
      by_cases hij : i = j
      · subst hij
        simp [gaugeRot01, hi0, hi1, hi2]
      · simp [gaugeRot01, hi0, hi1, hi2, hij]

private lemma isOrthogonal_gaugeRot12 {D : ℕ} (hD : 3 ≤ D) : IsOrthogonal (gaugeRot12 D) := by
  rw [isOrthogonal_iff_transpose_mul_self]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : 1 < D := by omega
  have h2 : 2 < D := by omega
  have hsimp : ∀ k : Fin D, (gaugeRot12 D)ᵀ i k * gaugeRot12 D k j =
      gaugeRot12 D k i * gaugeRot12 D k j := fun _ => rfl
  simp_rw [hsimp]
  by_cases hi1 : i.val = 1
  · have hsum : ∑ k : Fin D, gaugeRot12 D k i * gaugeRot12 D k j =
        gaugeRot12 D ⟨2, h2⟩ i * gaugeRot12 D ⟨2, h2⟩ j := by
      refine Finset.sum_eq_single (⟨2, h2⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro k _ hk
      have hk2 : k.val ≠ 2 := fun h => hk (Fin.ext h)
      have h03 : ¬((k.val = 0 ∨ k.val ≥ 3) ∧ k = i) := by
        rintro ⟨h, rfl⟩; omega
      simp [gaugeRot12, hi1, hk2, h03]
    rw [hsum]
    by_cases hj1 : j.val = 1
    · have hij : i = j := Fin.ext (by omega)
      simp [gaugeRot12, hj1, hij]
    · have hij : i ≠ j := fun h => hj1 (by rw [← h]; exact hi1)
      simp [gaugeRot12, hi1, hj1, hij]
  · by_cases hi2 : i.val = 2
    · have hsum : ∑ k : Fin D, gaugeRot12 D k i * gaugeRot12 D k j =
          gaugeRot12 D ⟨1, h1⟩ i * gaugeRot12 D ⟨1, h1⟩ j := by
        refine Finset.sum_eq_single (⟨1, h1⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro k _ hk
        have hk1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
        have h03 : ¬((k.val = 0 ∨ k.val ≥ 3) ∧ k = i) := by
          rintro ⟨h, rfl⟩; omega
        simp [gaugeRot12, hi2, hk1, h03]
      rw [hsum]
      by_cases hj2 : j.val = 2
      · have hij : i = j := Fin.ext (by omega)
        simp [gaugeRot12, hj2, hij]
      · have hij : i ≠ j := fun h => hj2 (by rw [← h]; exact hi2)
        simp [gaugeRot12, hi2, hj2, hij]
    · have hi03 : i.val = 0 ∨ i.val ≥ 3 := by omega
      have hsum : ∑ k : Fin D, gaugeRot12 D k i * gaugeRot12 D k j =
          gaugeRot12 D i i * gaugeRot12 D i j := by
        refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro k _ hki
        have h1i : ¬(k.val = 1 ∧ i.val = 2) := by omega
        have h2i : ¬(k.val = 2 ∧ i.val = 1) := by omega
        simp [gaugeRot12, h1i, h2i, hki]
      rw [hsum]
      by_cases hij : i = j
      · subst hij
        simp [gaugeRot12, hi1, hi2, hi03]
      · simp [gaugeRot12, hi1, hi2, hi03, hij]

private lemma involution_pow_parity {D : ℕ} {R : Matrix (Fin D) (Fin D) ℝ}
    (hinv : R * R = 1) (n : ℕ) :
    R ^ (2 * n) = 1 ∧ R ^ (2 * n + 1) = R := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h2 : R ^ (2 * (n + 1)) = 1 := by
        have heq : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [heq, pow_add, ih.1, one_mul, pow_two, hinv]
      refine ⟨h2, ?_⟩
      rw [pow_succ, h2, one_mul]

/-- **Theorem 2 (Non-Commutative Affine Gauge Fold Monoid `Mat_D(ℝ) ⋉ ℝ^D`, `O(D)` Submonoid & Involution Parity):**
    1. **Exact Monoid, Monoid Action, `O(D)` Submonoid Closure & `relChain` Compatibility:**
       `GaugeFoldState D` (`Mat_D(ℝ) ⋉ ℝ^D`) satisfies left/right identity, strict associativity,
       exact monoid action laws (`gaugeFoldAction (gaugeFoldId D) x = x` and
       `gaugeFoldAction (gaugeFoldComp a b) x = gaugeFoldAction a (gaugeFoldAction b x)`), `O(D) ⋉ ℝ^D`
       submonoid identity & composition closure (`IsOrthogonal`), exact `relChain` agreement on the
       linear parts `.R` (for any `Tok : Type`), and exact associative prefix–clause–suffix factorization
       `gaugeFoldList (pref ++ clause ++ suff)`.
    2. **Strict Non-Commutative `O(D)` Separation vs. Commutative Mean Blindness:**
       For all vectors `x, y : Fin D → ℝ`, the commutative block mean is strictly order-blind
       (`(2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (y + x)`), whereas for EVERY `3 ≤ D`, the orthogonal
       packets `s₁ = (gaugeRot01 D, e₁)` and `s₂ = (gaugeRot12 D, e₁)` (`e₁` = 0-based coordinate 1)
       satisfy `IsOrthogonal s₁.R`, `IsOrthogonal s₂.R`, matrix non-commutativity
       `(s₁.R * s₂.R) ⟨0, _⟩ ⟨2, _⟩ = 1`, `(s₂.R * s₁.R) ⟨0, _⟩ ⟨2, _⟩ = 0` (`s₁.R * s₂.R ≠ s₂.R * s₁.R`),
       and affine coordinate-2 separation `(gaugeFoldComp s₁ s₂).z ⟨2, _⟩ = 0`,
       `(gaugeFoldComp s₂ s₁).z ⟨2, _⟩ = 1` (`(gaugeFoldComp s₁ s₂).z ≠ (gaugeFoldComp s₂ s₁).z`).
    3. **Arbitrary-Depth Involution Parity Law (with `O(D)` Witness `-1`):**
       `-(1 : Matrix (Fin D) (Fin D) ℝ)` satisfies `IsOrthogonal (-1)` and `(-1) * (-1) = 1`; and
       for ANY matrix `R_neg : Matrix (Fin D) (Fin D) ℝ` with `R_neg * R_neg = 1`,
       `R_neg ^ (2 * n) = 1` and `R_neg ^ (2 * n + 1) = R_neg` for every `n : ℕ`. -/
theorem noncommutative_affine_gauge_fold_monoid_and_parity {D : ℕ} :
    ((∀ s : GaugeFoldState D, gaugeFoldComp (gaugeFoldId D) s = s ∧ gaugeFoldComp s (gaugeFoldId D) = s) ∧
     (∀ a b c : GaugeFoldState D, gaugeFoldComp a (gaugeFoldComp b c) = gaugeFoldComp (gaugeFoldComp a b) c) ∧
     (∀ x : Fin D → ℝ, gaugeFoldAction (gaugeFoldId D) x = x) ∧
     (∀ (a b : GaugeFoldState D) (x : Fin D → ℝ),
       gaugeFoldAction (gaugeFoldComp a b) x = gaugeFoldAction a (gaugeFoldAction b x)) ∧
     IsOrthogonal (gaugeFoldId D).R ∧
     (∀ a b : GaugeFoldState D, IsOrthogonal a.R → IsOrthogonal b.R → IsOrthogonal (gaugeFoldComp a b).R) ∧
     (∀ (pref clause suff : List (GaugeFoldState D)),
       gaugeFoldList (pref ++ clause ++ suff) =
         gaugeFoldComp (gaugeFoldList pref) (gaugeFoldComp (gaugeFoldList clause) (gaugeFoldList suff))) ∧
     (∀ {Tok : Type} (R : Tok → Matrix (Fin D) (Fin D) ℝ) (v : Tok → Fin D → ℝ) (w : List Tok),
       (gaugeFoldList (w.map fun a => ⟨R a, v a⟩)).R = relChain R w)) ∧
    ((∀ x y : Fin D → ℝ, (2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (y + x)) ∧
     (∀ hD : 3 ≤ D,
       let e1 : Fin D → ℝ := fun i => if i.val = 1 then 1 else 0
       let s₁ : GaugeFoldState D := ⟨gaugeRot01 D, e1⟩
       let s₂ : GaugeFoldState D := ⟨gaugeRot12 D, e1⟩
       IsOrthogonal s₁.R ∧ IsOrthogonal s₂.R ∧
       (s₁.R * s₂.R) ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 ∧
       (s₂.R * s₁.R) ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 ∧
       s₁.R * s₂.R ≠ s₂.R * s₁.R ∧
       (gaugeFoldComp s₁ s₂).z ⟨2, by omega⟩ = 0 ∧
       (gaugeFoldComp s₂ s₁).z ⟨2, by omega⟩ = 1 ∧
       (gaugeFoldComp s₁ s₂).z ≠ (gaugeFoldComp s₂ s₁).z)) ∧
    ((IsOrthogonal (-(1 : Matrix (Fin D) (Fin D) ℝ)) ∧
      (-(1 : Matrix (Fin D) (Fin D) ℝ)) * (-(1 : Matrix (Fin D) (Fin D) ℝ)) = 1) ∧
     (∀ (R_neg : Matrix (Fin D) (Fin D) ℝ), R_neg * R_neg = 1 →
       ∀ n : ℕ, R_neg ^ (2 * n) = 1 ∧ R_neg ^ (2 * n + 1) = R_neg)) := by
  refine ⟨⟨?_, gaugeFoldComp_assoc, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro s; cases s; simp [gaugeFoldComp, gaugeFoldId]
  · intro x; simp [gaugeFoldAction, gaugeFoldId]
  · intro a b x
    simp only [gaugeFoldAction, gaugeFoldComp, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  · rw [isOrthogonal_iff_transpose_mul_self]; simp [gaugeFoldId]
  · intro a b ha hb
    rw [isOrthogonal_iff_transpose_mul_self] at ha hb ⊢
    simp only [gaugeFoldComp, Matrix.transpose_mul]
    calc b.Rᵀ * a.Rᵀ * (a.R * b.R)
        = b.Rᵀ * (a.Rᵀ * a.R) * b.R := by simp [Matrix.mul_assoc]
      _ = b.Rᵀ * 1 * b.R := by rw [ha]
      _ = b.Rᵀ * b.R := by simp
      _ = 1 := hb
  · intro pref clause suff
    rw [List.append_assoc, gaugeFoldList_append, gaugeFoldList_append]
  · intro Tok R v w
    exact gaugeFoldList_R_eq_relChain R v w
  · intro x y; rw [add_comm]
  · intro hD
    dsimp only
    have h0 : 0 < D := by omega
    have h1 : 1 < D := by omega
    have h2 : 2 < D := by omega
    let e1 : Fin D → ℝ := fun i => if i.val = 1 then 1 else 0
    let s₁ : GaugeFoldState D := ⟨gaugeRot01 D, e1⟩
    let s₂ : GaugeFoldState D := ⟨gaugeRot12 D, e1⟩
    have hR12 : (s₁.R * s₂.R) ⟨0, h0⟩ ⟨2, h2⟩ = 1 := by
      simp only [s₁, s₂, Matrix.mul_apply]
      have hsum : ∑ k : Fin D, gaugeRot01 D ⟨0, h0⟩ k * gaugeRot12 D k ⟨2, h2⟩ =
          gaugeRot01 D ⟨0, h0⟩ ⟨1, h1⟩ * gaugeRot12 D ⟨1, h1⟩ ⟨2, h2⟩ := by
        refine Finset.sum_eq_single (⟨1, h1⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro k _ hk
        have hk1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
        simp [gaugeRot01, hk1]
      rw [hsum]
      simp [gaugeRot01, gaugeRot12]
    have hR21 : (s₂.R * s₁.R) ⟨0, h0⟩ ⟨2, h2⟩ = 0 := by
      simp only [s₁, s₂, Matrix.mul_apply]
      have hsum : ∑ k : Fin D, gaugeRot12 D ⟨0, h0⟩ k * gaugeRot01 D k ⟨2, h2⟩ =
          gaugeRot12 D ⟨0, h0⟩ ⟨0, h0⟩ * gaugeRot01 D ⟨0, h0⟩ ⟨2, h2⟩ := by
        refine Finset.sum_eq_single (⟨0, h0⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro k _ hk
        have h0k : (⟨0, h0⟩ : Fin D) ≠ k := hk.symm
        simp [gaugeRot12, h0k]
      rw [hsum]
      simp [gaugeRot01, gaugeRot12]
    have hRne : s₁.R * s₂.R ≠ s₂.R * s₁.R := by
      intro heq
      have hval : (s₁.R * s₂.R) ⟨0, h0⟩ ⟨2, h2⟩ = (s₂.R * s₁.R) ⟨0, h0⟩ ⟨2, h2⟩ := by rw [heq]
      linarith
    have hz12 : (gaugeFoldComp s₁ s₂).z ⟨2, h2⟩ = 0 := by
      simp only [s₁, s₂, e1, gaugeFoldComp, Pi.add_apply, Matrix.mulVec, dotProduct]
      have hsum : ∑ j : Fin D, gaugeRot01 D ⟨2, h2⟩ j * (if j.val = 1 then (1 : ℝ) else 0) =
          gaugeRot01 D ⟨2, h2⟩ ⟨1, h1⟩ * 1 := by
        refine Finset.sum_eq_single (⟨1, h1⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro j _ hj
        have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
        simp [hj1]
      rw [hsum]
      simp [gaugeRot01]
    have hz21 : (gaugeFoldComp s₂ s₁).z ⟨2, h2⟩ = 1 := by
      simp only [s₁, s₂, e1, gaugeFoldComp, Pi.add_apply, Matrix.mulVec, dotProduct]
      have hsum : ∑ j : Fin D, gaugeRot12 D ⟨2, h2⟩ j * (if j.val = 1 then (1 : ℝ) else 0) =
          gaugeRot12 D ⟨2, h2⟩ ⟨1, h1⟩ * 1 := by
        refine Finset.sum_eq_single (⟨1, h1⟩ : Fin D) ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro j _ hj
        have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
        simp [hj1]
      rw [hsum]
      simp [gaugeRot12]
    refine ⟨isOrthogonal_gaugeRot01 hD, isOrthogonal_gaugeRot12 hD,
      hR12, hR21, hRne, hz12, hz21, ?_⟩
    intro heq
    have hval := congrFun heq ⟨2, h2⟩
    linarith
  · constructor
    · rw [isOrthogonal_iff_transpose_mul_self]; simp
    · simp
  · intro R_neg hinv n
    exact involution_pow_parity hinv n

end NonCommutativeGaugeFold

/-! ## Part 3: Cold-Block Radar Index Coherence Capital Law -/

section ColdIndexCoherenceCapital

/-- Exact softmax probability assigned to the target cold block `bStar` among `M` orthonormal
    cold-block centroids when queried by `q = Z bStar` at inverse temperature `β`. -/
noncomputable def coldRadarTargetProb (M : ℕ) (β : ℝ) : ℝ :=
  1 / (1 + ((M - 1 : ℕ) : ℝ) * Real.exp (-β))

private lemma rank1_gram_pr_eq_one {M D : ℕ} (hM : 0 < M) (u : Fin D → ℝ) (hu : normSq u = 1) :
    participationRatio (gramMatrix (fun _ : Fin M => u)) = 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hentry : ∀ i j : Fin M, gramMatrix (fun _ : Fin M => u) i j = 1 := by
    intro i j
    change dot u u = 1
    simpa [dot, normSq, pow_two] using hu
  have htr : Matrix.trace (gramMatrix (fun _ : Fin M => u)) = (M : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hentry]
  have hfrob : ZeroNNFrontier.frobSq (gramMatrix (fun _ : Fin M => u)) = (M : ℝ) ^ 2 := by
    unfold ZeroNNFrontier.frobSq
    simp [hentry, pow_two]
  unfold participationRatio
  rw [htr, hfrob]
  exact div_self (pow_ne_zero 2 hMne)

private lemma unit_sphere_gram_pr_le_card {M D : ℕ} (hM : 0 < M)
    (Z : Fin M → Fin D → ℝ) (hZ : ∀ b : Fin M, normSq (Z b) = 1) :
    participationRatio (gramMatrix Z) ≤ (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hdiag : ∀ i : Fin M, gramMatrix Z i i = 1 := by
    intro i
    change dot (Z i) (Z i) = 1
    simpa [dot, normSq, pow_two] using hZ i
  have htr : Matrix.trace (gramMatrix Z) = (M : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hdiag]
  have hfrob_ge : (M : ℝ) ≤ ZeroNNFrontier.frobSq (gramMatrix Z) := by
    unfold ZeroNNFrontier.frobSq
    calc (M : ℝ) = ∑ i : Fin M, (gramMatrix Z i i) ^ 2 := by simp [hdiag]
      _ ≤ ∑ i : Fin M, ∑ j : Fin M, (gramMatrix Z i j) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  unfold participationRatio
  rw [htr]
  calc (M : ℝ) ^ 2 / ZeroNNFrontier.frobSq (gramMatrix Z)
      ≤ (M : ℝ) ^ 2 / (M : ℝ) := div_le_div_of_nonneg_left (sq_nonneg _) hMpos hfrob_ge
    _ = (M : ℝ) := by rw [pow_two, mul_div_cancel_right₀ _ hMne]

private lemma orthonorm_gram_eq_one_and_pr {M D : ℕ} (hM : 0 < M)
    (Z : Fin M → Fin D → ℝ) (horth : ∀ i j : Fin M, dot (Z i) (Z j) = if i = j then 1 else 0) :
    gramMatrix Z = 1 ∧ participationRatio (gramMatrix Z) = (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hG : gramMatrix Z = 1 := by
    ext i j
    simp [gramMatrix, Matrix.one_apply, horth i j]
  refine ⟨hG, ?_⟩
  rw [hG]
  have htr : Matrix.trace (1 : Matrix (Fin M) (Fin M) ℝ) = (M : ℝ) := by
    simp [Matrix.trace]
  have hfrob : ZeroNNFrontier.frobSq (1 : Matrix (Fin M) (Fin M) ℝ) = (M : ℝ) := by
    unfold ZeroNNFrontier.frobSq
    have hinner : ∀ i : Fin M, ∑ j : Fin M, ((1 : Matrix (Fin M) (Fin M) ℝ) i j) ^ 2 = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp [hinner]
  unfold participationRatio
  rw [htr, hfrob, pow_two, mul_div_cancel_right₀ _ hMne]

/-- **Theorem 3 (Cold-Block Radar Index Coherence Capital Law):**
    For an abstract `M`-tuple (`0 < M`) of unit-sphere centroids `Z : Fin M → Fin D → ℝ`:
    1. **Rank-1 Collapse → Zero Radar Margin & Strict Local Minimality of `C₁`:**
       If `∀ b, Z b = u` (`normSq u = 1`), then `PR(gramMatrix Z) = 1`, every query `q` assigns
       exact zero radar margin `dot q (Z b₁) - dot q (Z b₂) = 0` across all indices `b₁, b₂`,
       and (re-exporting `coherenceCapital_PR_fiedler_instability`, non-vacuous when `2 ≤ M` and
       `2 ≤ D`) on any symmetric `d`-regular affinity `K` (`0 < d`), rank-1 collapse is a strict
       local minimum of `spectralCoherenceCapital 1 K` along every unit-sphere perturbation curve
       `(u, v, w)` with `v ⟂ u`, centered `w ≠ 0`, and Rayleigh quotient `> -d`.
    2. **Per-Block `b₀` Capital `deriv = 0` Condition ↔ Self-Tuning Nematic Lohe Equilibrium:**
       For any `p : ℝ`, row-`b₀`-symmetric `K`, and unit-sphere `Z` with `0 < alignmentObservable K Z`,
       the per-block `b₀` first-order tangent-line `deriv = 0` condition of `spectralCoherenceCapital p K`
       holds iff `Z` satisfies Nematic Lohe tangent stationarity at `b₀` with coefficient
       `selfTuningGamma p K Z = (2 * p * alignmentObservable K Z * PR(gramMatrix Z)) / M`
       (re-exporting `coherenceCapital_PR_stationary_iff_selfTuning_nematic`).
    3. **Universal Upper Bound `PR ≤ M`, Orthonormal Attainment `PR = M`, & Sharp Softmax Radar Concentration:**
       For EVERY unit-sphere `Z`, `participationRatio (gramMatrix Z) ≤ M`.
       Whenever `Z` is orthonormal (`∀ b₁ b₂, dot (Z b₁) (Z b₂) = if b₁ = b₂ then 1 else 0`,
       as an unformalized linear-algebra remark, non-vacuous iff `M ≤ D`), `gramMatrix Z = 1`, `PR(gramMatrix Z) = M`, and for target query
       `q = Z bStar` at ANY `β : ℝ`:
       - Every distractor `b ≠ bStar` has exact radar margin `β * dot q (Z bStar) - β * dot q (Z b) = β`;
       - The exact softmax attention probability on `bStar` across all `M` indices equals
         `coldRadarTargetProb M β = 1 / (1 + ((M - 1 : ℕ) : ℝ) * exp (-β))`, strictly exceeding
         uniform chance `1 / M` whenever `0 < β` and `2 ≤ M`. -/
theorem foldCore_cold_index_coherence_capital_radar_law {M D : ℕ} (hM : 0 < M) :
    -- (a) Rank-1 collapse -> PR = 1, zero radar margin, and strict local minimum of C₁
    (∀ (u : Fin D → ℝ), normSq u = 1 →
      let Z_col : Fin M → Fin D → ℝ := fun _ => u
      participationRatio (gramMatrix Z_col) = 1 ∧
      (∀ (q : Fin D → ℝ) (b₁ b₂ : Fin M), dot q (Z_col b₁) - dot q (Z_col b₂) = 0) ∧
      (∀ (d : ℝ), 0 < d → ∀ (K : Matrix (Fin M) (Fin M) ℝ),
        (∀ i j, K i j = K j i) → (∀ i, (∑ j, K i j) = d) →
        ∀ (v : Fin D → ℝ), normSq v = 1 → dot u v = 0 →
        ∀ (w : Fin M → ℝ), (∑ i, w i) = 0 → 0 < normSq w →
          -d < dotProduct w (K.mulVec w) / normSq w →
          ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
            spectralCoherenceCapital 1 K Z_col <
              spectralCoherenceCapital 1 K (fun i => Real.cos (ε * w i) • u + Real.sin (ε * w i) • v))) ∧
    -- (b) Per-block b₀ Coherence Capital deriv=0 <-> Nematic Lohe equilibrium
    (∀ (p : ℝ) (K : Matrix (Fin M) (Fin M) ℝ) (Z : Fin M → Fin D → ℝ),
      (∀ b, normSq (Z b) = 1) → 0 < alignmentObservable K Z →
      ∀ (b₀ : Fin M), (∀ j, K b₀ j = K j b₀) →
        let γ_auto := selfTuningGamma p K Z
        let g_nem : Fin D → ℝ :=
          (∑ j : Fin M, K b₀ j • Z j) - γ_auto • Matrix.mulVec (nematicCov Z) (Z b₀)
        γ_auto = (2 * p * alignmentObservable K Z * participationRatio (gramMatrix Z)) / (M : ℝ) ∧
        ((∀ δ : Fin D → ℝ, dot (Z b₀) δ = 0 →
            deriv (fun ε : ℝ =>
              spectralCoherenceCapital p K (Function.update Z b₀ (Z b₀ + ε • δ))) 0 = 0) ↔
          tangProj (Z b₀) g_nem = 0)) ∧
    -- (c) Universal PR <= M upper bound + orthonormal attainment PR = M & exact softmax concentration
    ((∀ (Z : Fin M → Fin D → ℝ), (∀ b, normSq (Z b) = 1) →
        participationRatio (gramMatrix Z) ≤ (M : ℝ)) ∧
     (∀ (Z : Fin M → Fin D → ℝ),
       (∀ b₁ b₂ : Fin M, dot (Z b₁) (Z b₂) = if b₁ = b₂ then 1 else 0) →
       gramMatrix Z = 1 ∧
       participationRatio (gramMatrix Z) = (M : ℝ) ∧
       ∀ (bStar : Fin M) (β : ℝ),
         (∀ b : Fin M, b ≠ bStar → β * dot (Z bStar) (Z bStar) - β * dot (Z bStar) (Z b) = β) ∧
         Real.exp (β * dot (Z bStar) (Z bStar)) / (∑ b : Fin M, Real.exp (β * dot (Z bStar) (Z b))) =
           coldRadarTargetProb M β ∧
         (0 < β → 2 ≤ M → (1 : ℝ) / (M : ℝ) < coldRadarTargetProb M β))) := by
  refine ⟨?_, ?_, ⟨fun Z hZ => unit_sphere_gram_pr_le_card hM Z hZ, ?_⟩⟩
  · intro u hu
    dsimp only
    refine ⟨rank1_gram_pr_eq_one hM u hu, fun _ _ _ => sub_self _, ?_⟩
    intro d hd K hKsymm hKreg v hv huv w hw_sum hw_pos hlam
    have hfi := coherenceCapital_PR_fiedler_instability hM 1 d hd K hKsymm hKreg u v hu hv huv w hw_sum hw_pos
    have h0 : (fun i : Fin M => Real.cos (0 * w i) • u + Real.sin (0 * w i) • v) = fun _ => u := by
      funext i; simp
    have hinst := hfi.2.2.2.2.2.2.2.2 rfl hlam
    simpa [h0] using hinst
  · intro p K Z hZ hIpos b₀ hKb₀
    dsimp only
    have hγ := (coherenceCapital_PR_both_required_and_pos p K Z).2.2.2.1 hM hZ
    have hstat := coherenceCapital_PR_stationary_iff_selfTuning_nematic p K Z hZ hIpos b₀ hKb₀
    refine ⟨hγ, ?_⟩
    exact (hstat.1.symm.trans hstat.2.1).trans hstat.2.2
  · intro Z horth
    obtain ⟨hG, hPR⟩ := orthonorm_gram_eq_one_and_pr hM Z horth
    refine ⟨hG, hPR, ?_⟩
    intro bStar β
    have hself : dot (Z bStar) (Z bStar) = 1 := by simp [horth]
    have hother : ∀ b : Fin M, b ≠ bStar → dot (Z bStar) (Z b) = 0 := by
      intro b hb; simp [horth, hb.symm]
    have hsum : ∑ b : Fin M, Real.exp (β * dot (Z bStar) (Z b)) =
        Real.exp β + ((M - 1 : ℕ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ bStar), hself, mul_one]
      have hrest : ∑ b ∈ Finset.univ.erase bStar, Real.exp (β * dot (Z bStar) (Z b)) =
          ((M - 1 : ℕ) : ℝ) := by
        have hconst : ∀ b ∈ Finset.univ.erase bStar, Real.exp (β * dot (Z bStar) (Z b)) = 1 := by
          intro b hb
          have hne : b ≠ bStar := (Finset.mem_erase.mp hb).1
          rw [hother b hne, mul_zero, Real.exp_zero]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ bStar), Finset.card_univ, Fintype.card_fin]
      rw [hrest]
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      rw [hself, hother b hb]; ring
    · rw [hself, mul_one, hsum]
      unfold coldRadarTargetProb
      have hdenom_pos : 0 < Real.exp β + ((M - 1 : ℕ) : ℝ) := by positivity
      have hdenom2_pos : 0 < 1 + ((M - 1 : ℕ) : ℝ) * Real.exp (-β) := by positivity
      rw [div_eq_div_iff (ne_of_gt hdenom_pos) (ne_of_gt hdenom2_pos)]
      have hmul : Real.exp β * Real.exp (-β) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp β * (1 + ((M - 1 : ℕ) : ℝ) * Real.exp (-β))
          = Real.exp β + ((M - 1 : ℕ) : ℝ) * (Real.exp β * Real.exp (-β)) := by ring
        _ = Real.exp β + ((M - 1 : ℕ) : ℝ) := by rw [hmul, mul_one]
        _ = 1 * (Real.exp β + ((M - 1 : ℕ) : ℝ)) := (one_mul _).symm
    · intro hβ hM2
      unfold coldRadarTargetProb
      have hexp_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
      have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
        have : 0 < M - 1 := by omega
        exact Nat.cast_pos.mpr this
      have hM_split : (1 : ℝ) + ((M - 1 : ℕ) : ℝ) = (M : ℝ) := by
        have : 1 + (M - 1) = M := by omega
        exact_mod_cast this
      have hden_lt : 1 + ((M - 1 : ℕ) : ℝ) * Real.exp (-β) < (M : ℝ) := by
        calc 1 + ((M - 1 : ℕ) : ℝ) * Real.exp (-β)
            < 1 + ((M - 1 : ℕ) : ℝ) * 1 := by nlinarith
          _ = (M : ℝ) := by linarith
      have hden_pos : 0 < 1 + ((M - 1 : ℕ) : ℝ) * Real.exp (-β) := by positivity
      exact one_div_lt_one_div_of_lt hden_pos hden_lt

end ColdIndexCoherenceCapital

/-! ## Part 4: Two-Fact Knife-Edge Collision Error Identity & Certified Binary-Frontier Cold-Tier Bound -/

section KnifeEdgeAndNestedFrontier

/-- Exact local 2-fact softmax output over a balanced 2-fact block with logits `s₁, s₂`
    and scalar values `v₁, v₂`. -/
noncomputable def twoFactUnfoldMean (s₁ s₂ v₁ v₂ : ℝ) : ℝ :=
  (Real.exp s₁ * v₁ + Real.exp s₂ * v₂) / (Real.exp s₁ + Real.exp s₂)

/-- Equal-weight coarse mean-folded summary of the same balanced 2-fact block. -/
noncomputable def twoFactFoldMean (v₁ v₂ : ℝ) : ℝ :=
  (v₁ + v₂) / 2

private lemma two_pow_ge_linear_offset : ∀ k : ℕ, 8 ≤ k → 16 * (k + 1) < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
      omega

/-- **Theorem 4 (Two-Fact Knife-Edge Collision Error Identity & Certified Binary-Frontier Cold-Tier Bound):**
    1. **Exact Knife-Edge Collision Discrepancy Law & `FlatFoldNode` Link:** for ALL `s₁, s₂, v₁, v₂ : ℝ`:
       - For any `m > 0`, merging two equal-mass singletons `(m, v₁)` and `(m, v₂)` satisfies
         `meanSummary = twoFactFoldMean v₁ v₂`;
       - `twoFactUnfoldMean s₁ s₂ v₁ v₂ - twoFactFoldMean v₁ v₂ = ((exp s₁ - exp s₂) / (2 * (exp s₁ + exp s₂))) * (v₁ - v₂) = (1 / 2) * Real.tanh ((s₁ - s₂) / 2) * (v₁ - v₂)`;
       - Exact zero-error characterization: `twoFactUnfoldMean s₁ s₂ v₁ v₂ = twoFactFoldMean v₁ v₂ ↔ s₁ = s₂ ∨ v₁ = v₂`;
       - Strict Knife-Edge absolute-error bounds whenever selective (`s₁ ≠ s₂`) and collided (`v₁ ≠ v₂`):
         `0 < |twoFactUnfoldMean s₁ s₂ v₁ v₂ - twoFactFoldMean v₁ v₂| ∧ |twoFactUnfoldMean s₁ s₂ v₁ v₂ - twoFactFoldMean v₁ v₂| < |v₁ - v₂| / 2`.
    2. **Certified `BinaryFoldFrontier` Cold-Tier Bound vs. Flat `blockCeiling 16` (`W` Excluded):**
       - Re-exports `BinaryFoldFrontier.occupied_bin_count_le` (`frontier.occupiedLevels.card ≤ Nat.log 2 T + 1`)
         and `BinaryFoldFrontier.live_flat_frontier_le` (`frontier.recent.length + frontier.occupiedLevels.card ≤ W + (Nat.log 2 T + 1)`);
       - For every `k` with `8 ≤ k` (`T = 2^k ≥ 256`), `Nat.log 2 (2^k) + 1 < blockCeiling 16 (2^k)`,
         and consequently for EVERY certified `frontier : BinaryFoldFrontier Leaf (2^k) W`,
         `frontier.occupiedLevels.card < blockCeiling 16 (2^k)` (cold-tier historical bins only;
         hot window `W` excluded). -/
theorem knifeEdge_twoFact_collision_error_and_nested_frontier_law :
    (∀ s₁ s₂ v₁ v₂ : ℝ,
      let err := twoFactUnfoldMean s₁ s₂ v₁ v₂ - twoFactFoldMean v₁ v₂
      (∀ (m : ℝ) (hm : 0 < m),
        (FlatFoldNode.merge (0 : ℕ) 0
          (FlatFoldNode.singleton 1 1 (1 : ℕ) m v₁ hm)
          (FlatFoldNode.singleton 2 2 (2 : ℕ) m v₂ hm)).meanSummary = twoFactFoldMean v₁ v₂) ∧
      err = ((Real.exp s₁ - Real.exp s₂) / (2 * (Real.exp s₁ + Real.exp s₂))) * (v₁ - v₂) ∧
      err = (1 / 2 : ℝ) * Real.tanh ((s₁ - s₂) / 2) * (v₁ - v₂) ∧
      (twoFactUnfoldMean s₁ s₂ v₁ v₂ = twoFactFoldMean v₁ v₂ ↔ s₁ = s₂ ∨ v₁ = v₂) ∧
      (s₁ ≠ s₂ → v₁ ≠ v₂ → 0 < |err| ∧ |err| < |v₁ - v₂| / 2)) ∧
    ((∀ {Leaf : Type*} {T W : ℕ} (frontier : BinaryFoldFrontier Leaf T W),
       frontier.occupiedLevels.card ≤ Nat.log 2 T + 1 ∧
       frontier.recent.length + frontier.occupiedLevels.card ≤ W + (Nat.log 2 T + 1)) ∧
     (∀ k : ℕ, 8 ≤ k → Nat.log 2 (2 ^ k) + 1 < blockCeiling 16 (2 ^ k)) ∧
     (∀ {Leaf : Type*} {k W : ℕ} (hk : 8 ≤ k) (frontier : BinaryFoldFrontier Leaf (2 ^ k) W),
       frontier.occupiedLevels.card < blockCeiling 16 (2 ^ k))) := by
  have hlog_lt : ∀ k : ℕ, 8 ≤ k → Nat.log 2 (2 ^ k) + 1 < blockCeiling 16 (2 ^ k) := by
    intro k hk
    have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
    rw [hlog]
    have hlin := two_pow_ge_linear_offset k hk
    unfold blockCeiling
    omega
  refine ⟨?_, ⟨fun frontier => ⟨frontier.occupied_bin_count_le, frontier.live_flat_frontier_le⟩,
    hlog_lt, fun hk frontier => lt_of_le_of_lt frontier.occupied_bin_count_le (hlog_lt _ hk)⟩⟩
  intro s₁ s₂ v₁ v₂
  dsimp only
  have hmean_ff : ∀ (m : ℝ) (hm : 0 < m),
      (FlatFoldNode.merge (0 : ℕ) 0
        (FlatFoldNode.singleton 1 1 (1 : ℕ) m v₁ hm)
        (FlatFoldNode.singleton 2 2 (2 : ℕ) m v₂ hm)).meanSummary = twoFactFoldMean v₁ v₂ := by
    intro m hm
    have hmne : m + m ≠ 0 := ne_of_gt (add_pos hm hm)
    simp only [FlatFoldNode.merge, FlatFoldNode.singleton, FlatFoldNode.meanSummary, twoFactFoldMean]
    field_simp [hmne]
    ring
  have he1 : 0 < Real.exp s₁ := Real.exp_pos s₁
  have he2 : 0 < Real.exp s₂ := Real.exp_pos s₂
  have hsum_pos : 0 < Real.exp s₁ + Real.exp s₂ := add_pos he1 he2
  have hsum_ne : Real.exp s₁ + Real.exp s₂ ≠ 0 := ne_of_gt hsum_pos
  have herr_alg : twoFactUnfoldMean s₁ s₂ v₁ v₂ - twoFactFoldMean v₁ v₂ =
      ((Real.exp s₁ - Real.exp s₂) / (2 * (Real.exp s₁ + Real.exp s₂))) * (v₁ - v₂) := by
    unfold twoFactUnfoldMean twoFactFoldMean
    field_simp [hsum_ne]
    ring
  have htanh_eq : (Real.exp s₁ - Real.exp s₂) / (Real.exp s₁ + Real.exp s₂) =
      Real.tanh ((s₁ - s₂) / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    set a := (s₁ - s₂) / 2
    set m := (s₁ + s₂) / 2
    have hm_pos : 0 < Real.exp m := Real.exp_pos m
    have hs1 : s₁ = m + a := by dsimp [a, m]; ring
    have hs2 : s₂ = m + (-a) := by dsimp [a, m]; ring
    have hnum : Real.exp s₁ - Real.exp s₂ = Real.exp m * (Real.exp a - Real.exp (-a)) := by
      rw [hs1, hs2, Real.exp_add, Real.exp_add]; ring
    have hden : Real.exp s₁ + Real.exp s₂ = Real.exp m * (Real.exp a + Real.exp (-a)) := by
      rw [hs1, hs2, Real.exp_add, Real.exp_add]; ring
    have hden_a : Real.exp a + Real.exp (-a) ≠ 0 := ne_of_gt (add_pos (Real.exp_pos a) (Real.exp_pos (-a)))
    rw [hnum, hden]
    field_simp [ne_of_gt hm_pos, hden_a]
  have herr_tanh : twoFactUnfoldMean s₁ s₂ v₁ v₂ - twoFactFoldMean v₁ v₂ =
      (1 / 2 : ℝ) * Real.tanh ((s₁ - s₂) / 2) * (v₁ - v₂) := by
    rw [herr_alg, ← htanh_eq]
    field_simp [hsum_ne]
  have hiff : twoFactUnfoldMean s₁ s₂ v₁ v₂ = twoFactFoldMean v₁ v₂ ↔ s₁ = s₂ ∨ v₁ = v₂ := by
    rw [← sub_eq_zero, herr_alg, mul_eq_zero, div_eq_zero_iff]
    have h2sum_ne : 2 * (Real.exp s₁ + Real.exp s₂) ≠ 0 := by positivity
    simp only [h2sum_ne, or_false, sub_eq_zero, Real.exp_eq_exp]
  refine ⟨hmean_ff, herr_alg, herr_tanh, hiff, ?_⟩
  intro hs hv
  have hsub_e_ne : Real.exp s₁ - Real.exp s₂ ≠ 0 := by
    intro h0
    exact hs (Real.exp_injective (sub_eq_zero.mp h0))
  have hsub_v_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hv
  have hratio_pos : 0 < |Real.exp s₁ - Real.exp s₂| / (2 * (Real.exp s₁ + Real.exp s₂)) :=
    div_pos (abs_pos.mpr hsub_e_ne) (by positivity)
  have hratio_lt : |Real.exp s₁ - Real.exp s₂| / (2 * (Real.exp s₁ + Real.exp s₂)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have habs_lt : |Real.exp s₁ - Real.exp s₂| < Real.exp s₁ + Real.exp s₂ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have habs_err : |twoFactUnfoldMean s₁ s₂ v₁ v₂ - twoFactFoldMean v₁ v₂| =
      (|Real.exp s₁ - Real.exp s₂| / (2 * (Real.exp s₁ + Real.exp s₂))) * |v₁ - v₂| := by
    rw [herr_alg, abs_mul, abs_div, abs_of_pos (show 0 < 2 * (Real.exp s₁ + Real.exp s₂) by positivity)]
  rw [habs_err]
  have hv_pos : 0 < |v₁ - v₂| := abs_pos.mpr hsub_v_ne
  refine ⟨mul_pos hratio_pos hv_pos, ?_⟩
  calc (|Real.exp s₁ - Real.exp s₂| / (2 * (Real.exp s₁ + Real.exp s₂))) * |v₁ - v₂|
      < (1 / 2 : ℝ) * |v₁ - v₂| := mul_lt_mul_of_pos_right hratio_lt hv_pos
    _ = |v₁ - v₂| / 2 := by ring

end KnifeEdgeAndNestedFrontier

/-! ## Part 5: Concrete Finite Non-Vacuity Witness Across All Four Theorems -/

section NonVacuityWitness

/-- Balanced binary `FlatFoldNode` of level `l` covering the `2^l` distinct consecutive leaves
    `List.range' start (2^l)` (reusing `start` as merge node ids; used to witness a non-degenerate
    `BinaryFoldFrontier` inhabitant). -/
private def foldPow2 : ℕ → ℕ → FlatFoldNode ℕ ℕ ℕ
  | 0, start => FlatFoldNode.singleton start start start 1 0 one_pos
  | l + 1, start =>
      FlatFoldNode.merge start start (foldPow2 l start) (foldPow2 l (start + 2 ^ l))

private lemma foldPow2_props (l start : ℕ) :
    (foldPow2 l start).capacityClass = l ∧
    (foldPow2 l start).coveredLeaves = List.range' start (2 ^ l) := by
  induction l generalizing start with
  | zero => simp [foldPow2, FlatFoldNode.singleton]
  | succ l ih =>
      obtain ⟨hc1, hl1⟩ := ih start
      obtain ⟨hc2, hl2⟩ := ih (start + 2 ^ l)
      refine ⟨?_, ?_⟩
      · simp [foldPow2, FlatFoldNode.merge, hc1, hc2]
      · simp only [foldPow2, FlatFoldNode.merge_leaves, hl1, hl2, pow_succ, mul_two]
        rw [show start + 2 ^ l = start + 1 * 2 ^ l by omega, ← List.range'_append]

/-- Concrete certified `BinaryFoldFrontier ℕ (2 ^ 8) 64` holding one level-8 bin over the `256`
    distinct leaves `List.range' 0 256` (zero recent leaves). -/
private def witnessBinaryFrontier256 : BinaryFoldFrontier ℕ (2 ^ 8) 64 where
  recent := []
  historicalBins :=
    [⟨8, foldPow2 8 0, (foldPow2_props 8 0).1, by rw [(foldPow2_props 8 0).2, List.length_range']⟩]
  levels_nodup := by simp
  levels_strict := by simp
  recent_bound := by simp
  occupied_level_bound := by
    intro bin hbin
    simp only [List.mem_singleton] at hbin
    subst hbin
    dsimp only
    rw [Nat.log_pow (by norm_num) 8]
  total_accounting := by
    simp [binaryHistoricalMass, (foldPow2_props 8 0).2]

/-- **Theorem 5 (Module 23 Concrete Non-Vacuity Witness):**
    Concrete kernel-verified instantiation discharging key hypotheses of Theorems 1–4 (`b < bHot`,
    `3 ≤ D`, involution, Fiedler side-conditions, `0 < I_φ`, orthonormality, `s₁ ≠ s₂ ∧ v₁ ≠ v₂`,
    and `BinaryFoldFrontier` inhabitation):
    1. Theorem 1 (`B = 16, W_blks = 4, t = 85, b = 1`): `foldColdBlock` has `mass = 16`,
       `coveredLeaves = List.range' 16 16`, `meanSummary = 3`, archived leaves in `[16, 32)`, and
       swapped-merge-order `(1, -1)` vs `(-1, 1)` singleton merges share `(mass = 2, summaryMoment = 0,
       meanSummary = 0)` with `coldArchive.leaves = [1, 2]` vs `[2, 1]`;
    2. Theorem 2 (`D = 3`): `IsOrthogonal (gaugeRot01 3)`, `IsOrthogonal (gaugeRot12 3)`,
       `(R01 * R12) 0 2 = 1 ≠ 0 = (R12 * R01) 0 2`, `(s₁ ∘ s₂).z 2 = 0 ≠ 1 = (s₂ ∘ s₁).z 2`, and
       `(-1 : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 = 1`, `(-1) ^ 3 = -1`;
    3. Theorem 3 (`M = 2, D = 2, K = 1` identity matrix): rank-1 collapse gives `PR = 1` AND
       is a strict local minimum of `spectralCoherenceCapital 1 1` along `(u = e₀, v = e₁, w = ![1, -1])`;
       hypothesis-discharge witness for 3(b) at `b₀ = 0` evaluating `selfTuningGamma 1 1 Z = 4`; AND
       orthonormal `Z` satisfies Theorem 3(c) with `PR = 2` and explicit softmax target probability
       `9/10 > 1/2` at `β = Real.log 9`;
    4. Theorem 4(a) (`s₁ = Real.log 3, s₂ = 0, v₁ = 1, v₂ = -1`): `twoFactUnfoldMean = 1/2`,
       `twoFactFoldMean = 0`, `(1/2) * tanh((log 3 - 0)/2) * (1 - (-1)) = 1/2`, and
       `0 < |twoFactUnfoldMean - twoFactFoldMean| < |1 - (-1)| / 2`;
    5. Theorem 4(b): exhibits an actual certified `BinaryFoldFrontier ℕ (2 ^ 8) 64` inhabitant
       (1 level-8 bin over the 256 distinct leaves `List.range' 0 256`) with
       `occupiedLevels.card = 1 < 16 = blockCeiling 16 (2 ^ 8)`, plus `T = 16,384 = 2^14`
       cold-tier level bound `Nat.log 2 16384 + 1 = 15 < 1024 = blockCeiling 16 16384` (hot window `W` excluded). -/
theorem module23_nonvacuity_witness :
    -- (1) Theorem 1 witness at B=16, W_blks=4, t=85, b=1 + swapped (1,-1)/(-1,1) collision
    (let node := foldColdBlock (show 0 < 16 by omega) 1 (fun _ : Fin 16 => (3 : ℝ))
     let n_ab := FlatFoldNode.merge (0 : ℕ) 0
       (FlatFoldNode.singleton 1 1 (1 : ℕ) 1 1 one_pos)
       (FlatFoldNode.singleton 2 2 (2 : ℕ) 1 (-1) one_pos)
     let n_ba := FlatFoldNode.merge (0 : ℕ) 0
       (FlatFoldNode.singleton 2 2 (2 : ℕ) 1 (-1) one_pos)
       (FlatFoldNode.singleton 1 1 (1 : ℕ) 1 1 one_pos)
     node.mass = 16 ∧ node.coveredLeaves = List.range' 16 16 ∧ node.meanSummary = 3 ∧
     (∀ j ∈ node.coldArchive.leaves, 16 ≤ j ∧ j < 32) ∧
     n_ab.mass = 2 ∧ n_ba.mass = 2 ∧
     n_ab.summaryMoment = 0 ∧ n_ba.summaryMoment = 0 ∧
     n_ab.meanSummary = 0 ∧ n_ba.meanSummary = 0 ∧
     n_ab.coldArchive.leaves = [1, 2] ∧ n_ba.coldArchive.leaves = [2, 1]) ∧
    -- (2) Theorem 2 witness: O(3) orthogonality, matrix/affine non-commutativity + (-1)^2 / (-1)^3 parity
    (IsOrthogonal (gaugeRot01 3) ∧ IsOrthogonal (gaugeRot12 3) ∧
     (gaugeRot01 3 * gaugeRot12 3) ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 ∧
     (gaugeRot12 3 * gaugeRot01 3) ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 ∧
     (gaugeFoldComp ⟨gaugeRot01 3, fun i => if i.val = 1 then 1 else 0⟩
        ⟨gaugeRot12 3, fun i => if i.val = 1 then 1 else 0⟩).z ⟨2, by omega⟩ = 0 ∧
     (gaugeFoldComp ⟨gaugeRot12 3, fun i => if i.val = 1 then 1 else 0⟩
        ⟨gaugeRot01 3, fun i => if i.val = 1 then 1 else 0⟩).z ⟨2, by omega⟩ = 1 ∧
     (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 = 1 ∧
     (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 = -(1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    -- (3) Theorem 3(a, a-Fiedler, b, c) witness at M=2, D=2, K=1
    (let u : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else 0
     let v : Fin 2 → ℝ := fun i => if i.val = 1 then 1 else 0
     let w : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else -1
     let Z : Fin 2 → Fin 2 → ℝ := fun b i => if b = i then 1 else 0
     let K : Matrix (Fin 2) (Fin 2) ℝ := 1
     participationRatio (gramMatrix (fun _ : Fin 2 => u)) = 1 ∧
     (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
       spectralCoherenceCapital 1 K (fun _ => u) <
         spectralCoherenceCapital 1 K (fun i => Real.cos (ε * w i) • u + Real.sin (ε * w i) • v)) ∧
     alignmentObservable K Z = 2 ∧
     selfTuningGamma 1 K Z = 4 ∧
     participationRatio (gramMatrix Z) = 2 ∧
     Real.exp (Real.log 9 * dot (Z 0) (Z 0)) /
       (∑ b : Fin 2, Real.exp (Real.log 9 * dot (Z 0) (Z b))) = 9 / 10 ∧
     (1 / 2 : ℝ) < coldRadarTargetProb 2 (Real.log 9)) ∧
    -- (4) Theorem 4(a) witness: Knife-Edge 2-fact collision (log 3, 0, 1, -1)
    (twoFactUnfoldMean (Real.log 3) 0 1 (-1) = 1 / 2 ∧
     twoFactFoldMean 1 (-1) = 0 ∧
     (1 / 2 : ℝ) * Real.tanh ((Real.log 3 - 0) / 2) * (1 - (-1)) = 1 / 2 ∧
     0 < |twoFactUnfoldMean (Real.log 3) 0 1 (-1) - twoFactFoldMean 1 (-1)| ∧
     |twoFactUnfoldMean (Real.log 3) 0 1 (-1) - twoFactFoldMean 1 (-1)| < |(1 : ℝ) - (-1)| / 2) ∧
    -- (5) Theorem 4(b) witness: concrete distinct-leaf BinaryFoldFrontier ℕ (2^8) 64 + T=16384 cold-tier level bound
    ((∃ frontier : BinaryFoldFrontier ℕ (2 ^ 8) 64,
        frontier.recent = [] ∧
        (∀ bin ∈ frontier.historicalBins,
          bin.node.coveredLeaves = List.range' 0 256 ∧ bin.node.coveredLeaves.Nodup) ∧
        frontier.occupiedLevels.card = 1 ∧
        blockCeiling 16 (2 ^ 8) = 16 ∧
        frontier.occupiedLevels.card < blockCeiling 16 (2 ^ 8)) ∧
     Nat.log 2 16384 + 1 = 15 ∧ blockCeiling 16 16384 = 1024 ∧
     Nat.log 2 16384 + 1 < blockCeiling 16 16384) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have h1 := foldCore_flatFoldRuntime_correspondence_and_collision_obstruction
      (B := 16) (W_blks := 4) (by omega) (by omega) 85 1 (by decide) (fun _ => (3 : ℝ))
    have hsHot32 : sHot 16 4 85 = 32 := by decide
    have hcol := h1.2.2 1 one_pos 1 (-1)
    have hmass_ab : (FlatFoldNode.merge (0 : ℕ) 0
        (FlatFoldNode.singleton 1 1 (1 : ℕ) 1 1 one_pos)
        (FlatFoldNode.singleton 2 2 (2 : ℕ) 1 (-1) one_pos)).mass = 2 := by
      simp [FlatFoldNode.merge, FlatFoldNode.singleton]; norm_num
    have hsum_ab : (FlatFoldNode.merge (0 : ℕ) 0
        (FlatFoldNode.singleton 1 1 (1 : ℕ) 1 1 one_pos)
        (FlatFoldNode.singleton 2 2 (2 : ℕ) 1 (-1) one_pos)).summaryMoment = 0 := by
      simp [FlatFoldNode.merge, FlatFoldNode.singleton]
    have hmean_ab : (FlatFoldNode.merge (0 : ℕ) 0
        (FlatFoldNode.singleton 1 1 (1 : ℕ) 1 1 one_pos)
        (FlatFoldNode.singleton 2 2 (2 : ℕ) 1 (-1) one_pos)).meanSummary = 0 := by
      simp [FlatFoldNode.merge, FlatFoldNode.singleton, FlatFoldNode.meanSummary]
    refine ⟨h1.1.1, by simpa using h1.1.2.1, (h1.2.1 3 (fun _ => rfl)).1, ?_,
      hmass_ab, hcol.1.symm.trans hmass_ab,
      hsum_ab, hcol.2.1.symm.trans hsum_ab,
      hmean_ab, hcol.2.2.1.symm.trans hmean_ab,
      hcol.2.2.2.2.2.2.1, hcol.2.2.2.2.2.2.2.1⟩
    intro j hj
    have hjb := h1.1.2.2.2.2.2.2.1 j hj
    refine ⟨by simpa using hjb.1, ?_⟩
    have hlt := hjb.2
    rwa [hsHot32] at hlt
  · have h2 := noncommutative_affine_gauge_fold_monoid_and_parity (D := 3)
    have hsep := h2.2.1.2 (by omega)
    have hneg23 := h2.2.2.2 (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) h2.2.2.1.2 1
    refine ⟨hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2.2.1, hsep.2.2.2.2.2.2.1, ?_, ?_⟩
    · simp [hneg23.1]
    · simpa using hneg23.2
  · dsimp only
    let u : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else 0
    let v : Fin 2 → ℝ := fun i => if i.val = 1 then 1 else 0
    let w : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else -1
    let Z : Fin 2 → Fin 2 → ℝ := fun b i => if b = i then 1 else 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hu : normSq u = 1 := by simp [u, normSq, dot]
    have hv : normSq v = 1 := by simp [v, normSq, dot]
    have huv : dot u v = 0 := by simp [u, v, dot]
    have hw_sum : (∑ i : Fin 2, w i) = 0 := by simp [w]
    have hw_norm : normSq w = 2 := by simp [w, normSq, dot]; norm_num
    have hw_pos : 0 < normSq w := by rw [hw_norm]; norm_num
    have hKsymm : ∀ i j : Fin 2, K i j = K j i := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [K]
    have hKreg : ∀ i : Fin 2, (∑ j : Fin 2, K i j) = 1 := by
      intro i; fin_cases i <;> simp [K]
    have hray : -(1 : ℝ) < dotProduct w (K.mulVec w) / normSq w := by
      have hww : dotProduct w (K.mulVec w) = 2 := by
        simp [K, w, dotProduct]
        norm_num
      rw [hww, hw_norm]; norm_num
    have h3 := foldCore_cold_index_coherence_capital_radar_law (M := 2) (D := 2) (by omega)
    have h3a := h3.1 u hu
    have hfiedler := h3a.2.2 1 one_pos K hKsymm hKreg v hv huv w hw_sum hw_pos hray
    have horth : ∀ b₁ b₂ : Fin 2, dot (Z b₁) (Z b₂) = if b₁ = b₂ then 1 else 0 := by
      intro b₁ b₂
      fin_cases b₁ <;> fin_cases b₂ <;> simp [Z, dot]
    have hZnorm : ∀ b : Fin 2, normSq (Z b) = 1 := by
      intro b; fin_cases b <;> simp [Z, normSq, dot]
    have h3c := h3.2.2.2 Z horth
    have hIval : alignmentObservable K Z = 2 := by
      unfold alignmentObservable
      rw [h3c.1]
      simp [K, frobInner]
      norm_num
    have hIpos : 0 < alignmentObservable K Z := by rw [hIval]; norm_num
    have h3b := h3.2.1 1 K Z hZnorm hIpos 0 (fun j => hKsymm 0 j)
    have hgamma4 : selfTuningGamma 1 K Z = 4 := by
      rw [h3b.1, hIval, h3c.2.1]
      norm_num
    have hlog9_pos : (0 : ℝ) < Real.log 9 := Real.log_pos (by norm_num)
    have hprob : coldRadarTargetProb 2 (Real.log 9) = 9 / 10 := by
      unfold coldRadarTargetProb
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 9)]
      norm_num
    have hsoft := (h3c.2.2 0 (Real.log 9)).2.1.trans hprob
    have hgt := (h3c.2.2 0 (Real.log 9)).2.2 hlog9_pos (by omega)
    refine ⟨h3a.1, hfiedler, hIval, hgamma4, h3c.2.1, hsoft, by simpa using hgt⟩
  · have h4a := knifeEdge_twoFact_collision_error_and_nested_frontier_law.{0, 0}.1 (Real.log 3) 0 1 (-1)
    have hlog3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num : (0 : ℝ) < 3)
    have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hunf : twoFactUnfoldMean (Real.log 3) 0 1 (-1) = 1 / 2 := by
      unfold twoFactUnfoldMean
      rw [hlog3, Real.exp_zero]
      norm_num
    have hfold : twoFactFoldMean 1 (-1) = 0 := by
      unfold twoFactFoldMean; norm_num
    have htanh : (1 / 2 : ℝ) * Real.tanh ((Real.log 3 - 0) / 2) * (1 - (-1)) = 1 / 2 := by
      rw [← h4a.2.2.1, hunf, hfold]; norm_num
    have hbounds := h4a.2.2.2.2 hlog3_ne (by norm_num)
    exact ⟨hunf, hfold, htanh, hbounds.1, hbounds.2⟩
  · have h4b := knifeEdge_twoFact_collision_error_and_nested_frontier_law.{0, 0}.2
    have hcard : witnessBinaryFrontier256.occupiedLevels.card = 1 := by
      simp [witnessBinaryFrontier256, BinaryFoldFrontier.occupiedLevels]
    have hbins : ∀ bin ∈ witnessBinaryFrontier256.historicalBins,
        bin.node.coveredLeaves = List.range' 0 256 ∧ bin.node.coveredLeaves.Nodup := by
      intro bin hbin
      simp only [witnessBinaryFrontier256, List.mem_singleton] at hbin
      subst hbin
      have hleaves : (foldPow2 8 0).coveredLeaves = List.range' 0 256 := by
        simpa using (foldPow2_props 8 0).2
      exact ⟨hleaves, by rw [hleaves]; exact List.nodup_range'⟩
    have hceil256 : blockCeiling 16 (2 ^ 8) = 16 := by decide
    have hfront_lt := h4b.2.2 (by omega : 8 ≤ 8) witnessBinaryFrontier256
    have hpow : (16384 : ℕ) = 2 ^ 14 := by norm_num
    have hlog : Nat.log 2 16384 = 14 := by rw [hpow]; exact Nat.log_pow (by norm_num) 14
    have hceil : blockCeiling 16 16384 = 1024 := by decide
    have hlt := h4b.2.1 14 (by omega)
    rw [← hpow] at hlt
    exact ⟨⟨witnessBinaryFrontier256, rfl, hbins, hcard, hceil256, hfront_lt⟩, by omega, hceil, hlt⟩

end NonVacuityWitness

/-! ## Foundation NodeMeta Declarations (Module 23 — 5 Kernel-Checked Theorems, `root := .mathematics`) -/

section RegisteredNodes

def node_foldCore_flatFoldRuntime_correspondence_and_collision_obstruction : NodeMeta :=
  { decl := ``foldCore_flatFoldRuntime_correspondence_and_collision_obstruction,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "CONCRETE FOLDCORE -> FLATFOLDRUNTIME COLD-BLOCK CONSTRUCTION & COLLISION OBSTRUCTION: builds B-token cold-block FlatFoldNode with exact mass B, ordered leaf list List.range' (b*B) B (length B, Nodup), strict containment [b*B, sHot) with sHot ≤ t, Module 22 conservation for constant-payload blocks (∀ o, v o = v_b) transported along meanSummary = v_b (scalar v_b broadcast across Fin D), and exact (mass, summaryMoment, meanSummary) indistinguishability for two equal-mass singletons under swapped merge order or averaged payload (v₁+v₂)/2",
    paper := "Foundation/Rung0_Substrate/FoldCoreGaugeCapitalBridge.lean (Module 23, Part 1)" }

def node_noncommutative_affine_gauge_fold_monoid_and_parity : NodeMeta :=
  { decl := ``noncommutative_affine_gauge_fold_monoid_and_parity,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "NON-COMMUTATIVE AFFINE GAUGE FOLD MONOID Mat_D(ℝ) ⋉ ℝ^D, O(D) ⋉ ℝ^D SUBMONOID & INVOLUTION PARITY: semi-direct product Mat_D(ℝ) ⋉ ℝ^D satisfies identity, associativity, monoid action, O(D) ⋉ ℝ^D identity/composition closure, relChain compatibility on .R (Tok : Type), strict O(D) matrix and coordinate-2 state separation vs commutative mean symmetry for all D ≥ 3, and exact parity R_neg^(2n) = 1, R_neg^(2n+1) = R_neg for any R_neg^2 = 1 (witnessed by -1 ∈ O(D))",
    paper := "Foundation/Rung0_Substrate/FoldCoreGaugeCapitalBridge.lean (Module 23, Part 2)" }

def node_foldCore_cold_index_coherence_capital_radar_law : NodeMeta :=
  { decl := ``foldCore_cold_index_coherence_capital_radar_law,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "COLD-INDEX COHERENCE CAPITAL RADAR LAW (UNIT-SPHERE CENTROIDS Z): rank-1 collapse gives PR = 1, zero radar margin, and (re-exporting CoherenceCapitalPlatonicLohe) strict local minimality of C₁ along shared 2-plane cos(ε wᵢ)u + sin(ε wᵢ)v curves with centered Rayleigh > -d on symmetric d-regular K (d > 0); for 0 < I_φ and row-b₀-symmetric K, re-exports per-block b₀ tangent-line deriv=0 of spectralCoherenceCapital <-> Nematic Lohe stationarity (γ_auto = 2 p I_φ PR / M); proves universal PR ≤ M attained by any orthonormal Z with target query q = Z bStar giving margin β and softmax prob 1/(1+(M-1)exp(-β)) > 1/M for β > 0, M ≥ 2",
    paper := "Foundation/Rung0_Substrate/FoldCoreGaugeCapitalBridge.lean (Module 23, Part 3)" }

def node_knifeEdge_twoFact_collision_error_and_nested_frontier_law : NodeMeta :=
  { decl := ``knifeEdge_twoFact_collision_error_and_nested_frontier_law,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "TWO-FACT KNIFE-EDGE COLLISION ERROR IDENTITY & CERTIFIED BINARYFOLDFRONTIER COLD-TIER BOUND (W EXCLUDED): ties twoFactFoldMean to FlatFoldNode.meanSummary, proves err = (1/2) tanh((s1 - s2)/2) (v1 - v2) with 0 < |err| < |v1 - v2|/2 when s1 ≠ s2 and v1 ≠ v2, re-exports occupied_bin_count_le and live_flat_frontier_le, and proves frontier.occupiedLevels.card ≤ log2(2^k) + 1 < blockCeiling 16 (2^k) (hot window W excluded) for every k ≥ 8",
    paper := "Foundation/Rung0_Substrate/FoldCoreGaugeCapitalBridge.lean (Module 23, Part 4)" }

def node_module23_nonvacuity_witness : NodeMeta :=
  { decl := ``module23_nonvacuity_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "MODULE 23 CONCRETE NON-VACUITY WITNESS (KEY HYPOTHESES OF THEOREMS 1–4): discharges b < bHot (B=16/t=85 cold FlatFoldNode) & merge-order swap (1,-1)/(-1,1), D=3 O(3) orthogonality/non-commutativity & (-1)^2/(-1)^3 parity, M=2/D=2 K=1 (identity) rank-1 PR=1 + Fiedler strict local minimum + 3(b) hypothesis discharge (γ_auto=4) + orthonormal PR=2 & softmax 9/10 > 1/2 at β=log 9, Knife-Edge (log 3, 0, 1, -1) tanh & |err| bounds, and distinct-leaf BinaryFoldFrontier ℕ (2^8) 64 (List.range' 0 256, 1 < 16) + T=16384 bound 15 < 1024 (W excluded)",
    paper := "Foundation/Rung0_Substrate/FoldCoreGaugeCapitalBridge.lean (Module 23, Part 5)" }

end RegisteredNodes

end Foundation.Rung0.FoldCoreGaugeCapitalBridge

#print axioms Foundation.Rung0.FoldCoreGaugeCapitalBridge.foldCore_flatFoldRuntime_correspondence_and_collision_obstruction
#print axioms Foundation.Rung0.FoldCoreGaugeCapitalBridge.noncommutative_affine_gauge_fold_monoid_and_parity
#print axioms Foundation.Rung0.FoldCoreGaugeCapitalBridge.foldCore_cold_index_coherence_capital_radar_law
#print axioms Foundation.Rung0.FoldCoreGaugeCapitalBridge.knifeEdge_twoFact_collision_error_and_nested_frontier_law
#print axioms Foundation.Rung0.FoldCoreGaugeCapitalBridge.module23_nonvacuity_witness
