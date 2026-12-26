/-
Rung 0 (substrate) — COHERENCE-LLM PLUG-AND-PLAY ALGEBRAIC LAWS:
STATIC MEAN-BIAS HEAD-FOLDING PYTHAGOREAN OPTIMALITY,
RoPE U(1) INVERTIBILITY, CLEAN MASKED QUANTIZATION & NYQUIST BLOCK-AVERAGING ATTENUATION,
CLOSED-FORM RIDGE TUNING-FORK OPTIMALITY, MASK PRESERVATION & ZERO-DRIFT EQUILIBRIUM,
SPLIT-UV ROW-PARTITION IR EXACTNESS & PARAMETER-REDUCTION CRITERION,
AND TOP-K LUMPED-TAIL CHORD-KL NON-NEGATIVITY & ZERO-DRIFT EQUILIBRIUM.

Pure finite-dimensional real analysis, linear algebra, and elementary information theory
(`root := .mathematics`, `rung := 0`, zero substrate-spine objects; imports only `Mathlib`,
`Foundation.Meta`, and Module 20's `RingBufferRoPEKVShareLaws` to reuse `rope2D` directly).
Zero `sorry`, zero warnings, standard axioms only (each theorem's axiom basis is a subset
of `[propext, Classical.choice, Quot.sound]`).

WHAT IS PROVEN (6 headline theorems with `NodeMeta` declarations for registry extraction):
1. **Part 1 — Static Mean-Bias Head-Folding Pythagorean Optimality (`meanBias_folding_pythagorean_optimality`):**
   - For ANY `0 < N`, `D : ℕ`, head output trajectory `w : Fin N → (Fin D → ℝ)`, and static replacement
     `c : Fin D → ℝ`, with sample mean `wBar w d := (∑ t, w t d) / N` and squared residual energy
     `sse w c := ∑ t, ∑ d, (w t d - c d)^2`:
     (a) Exact Pythagorean identity: `sse w c = sse w (wBar w) + N * ∑ d, (wBar w d - c d)^2`;
     (b) Global unique optimality: `sse w (wBar w) ≤ sse w c`, with equality iff `c = wBar w`;
     (c) Strict superiority over zero-ablation whenever `wBar w ≠ 0`:
         `sse w (fun _ => 0) = sse w (wBar w) + N * ∑ d, (wBar w d)^2`, and `wBar w ≠ 0 → sse w (wBar w) < sse w (fun _ => 0)`;
     (d) Exact zero error on any constant-bias head (`(∀ t, w t = c₀) → wBar w = c₀ ∧ sse w (wBar w) = 0`).
2. **Part 2 — RoPE U(1) Invertibility, Clean Post-Quant Zero-UV-Leak & Nyquist Block-Averaging Attenuation (`rope_invertibility_clean_mask_and_nyquist_attenuation`):**
   - Reusing `rope2D` from Module 20 (`RingBufferRoPEKVShareLaws`):
     (a) Exact `U(1)` additive group law & exact invertibility:
         `rope2D θ₁ (rope2D θ₂ x) = rope2D (θ₁ + θ₂) x`, `rope2D 0 x = x`,
         `rope2D (-θ) (rope2D θ x) = x`, and `rope2D θ (rope2D (-θ) x) = x`;
     (b) Clean post-quantization masked projection (`cleanMaskQuant mask Q x d := if mask d then Q x d else 0`):
         every UV coordinate (`mask d = false`) is identically `0` regardless of `Q`'s asymmetric
         zero-point offset, and every inner product `∑ d, u d * cleanMaskQuant mask Q v d` depends
         solely on IR coordinates (`mask d = true`);
     (c) Exact Dirichlet-kernel block-averaging identity for ANY `0 < B`, angular frequency `ω : ℝ`,
         and constant vector `c : Fin 2 → ℝ`, with `blkMean B ω c i := (∑ j : Fin B, rope2D (j * ω) c i) / B`:
         `((B : ℝ)^2 * (Real.sin (ω / 2))^2) * dotProduct (blkMean B ω c) (blkMean B ω c) = (Real.sin (B * ω / 2))^2 * dotProduct c c`,
         together with `ω = 0` exact IR preservation (`blkMean B 0 c = c`) and the Nyquist
         destructive-cancellation & `1 / (B * sin(ω/2))^2` envelope upper bound whenever `Real.sin (ω / 2) ≠ 0`.
3. **Part 3 — Closed-Form Ridge Tuning-Fork Optimality, Strict Descent, Mask Preservation & Zero-Drift Equilibrium (`ridge_tuning_fork_optimality_and_zero_drift`):**
   - For ANY `N, D_in, D_out : ℕ`, activations `X`, residuals `R`, regularization `0 < lam`, and any
     normal-equation solution `ΔStar` satisfying `NormalEq X R lam ΔStar`:
     (a) Exact quadratic completion & unique global optimality of `ridgeObj X R lam`:
         `ridgeObj X R lam Δ = ridgeObj X R lam ΔStar + predDiffSq X Δ ΔStar + lam * frobDiffSq Δ ΔStar`,
         hence `ridgeObj X R lam ΔStar ≤ ridgeObj X R lam Δ` with equality iff `Δ = ΔStar`;
     (b) Unregularized data-loss descent:
         `dataLoss X R 0 = dataLoss X R ΔStar + predSq X ΔStar + 2 * lam * frobSq ΔStar`,
         so `dataLoss X R ΔStar ≤ dataLoss X R 0` (strictly `<` whenever `ΔStar ≠ 0`);
     (c) Exact zero-drift equilibrium on an undamaged model: if `R = 0`, then `ΔStar = 0` identically;
     (d) Exact pruned-column support preservation: if input column `i` is masked to zero (`∀ n, X n i = 0`),
         then `∀ o, ΔStar o i = 0`.
4. **Part 4 — Split-UV Row-Partition IR Exactness & Strict Parameter-Reduction Criterion (`splitUV_ir_exactness_and_param_criterion`):**
   - For ANY `D_out, D_in, r : ℕ`, matrix `W`, IR row mask `isIR`, and UV factors `(A, B)`:
     (a) Every IR row inner product of `splitUVMat isIR W A B` equals `W` identically (`0` IR error);
     (b) Total squared output error isolates exclusively to UV rows (`isIR o = false`);
     (c) For `n_IR + n_UV = D_out`, `splitUVParams n_IR n_UV D_in r < denseParams D_out D_in ↔ r * (n_UV + D_in) < n_UV * D_in`.
5. **Part 5 — Top-K Lumped-Tail Chord-KL Non-Negativity & Zero-Drift Equilibrium (`topK_chordKL_nonneg_and_zero_drift`):**
   - For ANY `K : ℕ` and positive simplex pairs `(p, p_tail)` and `(q, q_tail)` summing to `1`:
     (a) Non-negativity (Gibbs' inequality): `0 ≤ chordKL p p_tail q q_tail`;
     (b) Exact zero-drift equilibrium: `chordKL p p_tail q q_tail = 0 ↔ (∀ k, q k = p k) ∧ q_tail = p_tail`.
6. **Part 6 — Non-Vacuity Witness (`coherenceLLM_plugAndPlay_nonvacuity_witness`):**
   - Concrete numerical instantiation of all 5 headline theorems, including exact `B = 4, ω = π/2`
     Nyquist cancellation (`blkMean = 0`), concrete masked ridge tuning-fork repair on a pruned input
     channel, Qwen3-4B-dimension Split-UV parameter reduction (`1,507,328 < 2,621,440`), and concrete
     `K = 2` Chord-KL zero-drift & strict-positivity witnesses.

HARD BOUNDARY (do not round up):
- (i) Pure exact real-arithmetic, linear-algebra, and discrete-simplex laws (`root := .mathematics`).
      No floating-point rounding, no GPU kernel timing, no empirical perplexity or needle-retrieval
      accuracy, and no PyTorch autograd dynamics are formalized here.
- (ii) Part 2(c) assumes a constant content vector `c` across the `B` positions of a block; real key
       vectors vary with token content, so the Dirichlet envelope describes the coherent-content
       transfer function of block averaging rather than a worst-case bound over arbitrary alternating keys.
- (iii) Part 3 proves optimality of the closed-form linear ridge normal equation for a single layer's
        projection residual `R`; multi-layer nonlinear interaction across subsequent Transformer blocks
        and empirical held-out KL recovery remain empirical (audited in Gate 4).
- (iv) Part 5 proves non-negativity and exact zero-drift of the Top-K lumped-tail KL functional itself;
       gradient-step convergence and rollback schedules are empirical runtime policies.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.RingBufferRoPEKVShareLaws

set_option linter.unusedVariables.analyzeTactics true

namespace Foundation.Rung0.CoherenceLLMPlugAndPlay

open Foundation.Meta
open Foundation.Rung0.RingBufferRoPEKVShare
open scoped BigOperators

/-! ## Part 1: Static Mean-Bias Head-Folding Pythagorean Optimality -/

section MeanBiasFolding

/-- Empirical mean output vector of a head across `N` calibration tokens. -/
noncomputable def wBar {N D : ℕ} (w : Fin N → Fin D → ℝ) : Fin D → ℝ :=
  fun d => (∑ t : Fin N, w t d) / (N : ℝ)

/-- Total squared residual error when replacing dynamic head trajectory `w` with static bias `c`. -/
def sse {N D : ℕ} (w : Fin N → Fin D → ℝ) (c : Fin D → ℝ) : ℝ :=
  ∑ t : Fin N, ∑ d : Fin D, (w t d - c d) ^ 2

private lemma sum_centered_eq_zero {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    ∑ t : Fin N, (f t - (∑ s : Fin N, f s) / (N : ℝ)) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]
  ring

private lemma sse_pythagorean {N D : ℕ} (hN : 0 < N)
    (w : Fin N → Fin D → ℝ) (c : Fin D → ℝ) :
    sse w c = sse w (wBar w) + (N : ℝ) * ∑ d : Fin D, (wBar w d - c d) ^ 2 := by
  unfold sse wBar
  have hswap1 :
      ∑ t : Fin N, ∑ d : Fin D, (w t d - c d) ^ 2 =
      ∑ d : Fin D, ∑ t : Fin N, (w t d - c d) ^ 2 := Finset.sum_comm
  have hswap2 :
      ∑ t : Fin N, ∑ d : Fin D, (w t d - (∑ s : Fin N, w s d) / (N : ℝ)) ^ 2 =
      ∑ d : Fin D, ∑ t : Fin N, (w t d - (∑ s : Fin N, w s d) / (N : ℝ)) ^ 2 := Finset.sum_comm
  rw [hswap1, hswap2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcross : ∑ t : Fin N, (w t d - (∑ s : Fin N, w s d) / (N : ℝ)) = 0 :=
    sum_centered_eq_zero hN (fun t => w t d)
  have hexp :
      ∑ t : Fin N, (w t d - c d) ^ 2 =
      ∑ t : Fin N, ((w t d - (∑ s : Fin N, w s d) / (N : ℝ)) ^ 2 +
        2 * ((∑ s : Fin N, w s d) / (N : ℝ) - c d) * (w t d - (∑ s : Fin N, w s d) / (N : ℝ)) +
        ((∑ s : Fin N, w s d) / (N : ℝ) - c d) ^ 2) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hmid :
      ∑ t : Fin N, 2 * ((∑ s : Fin N, w s d) / (N : ℝ) - c d) *
          (w t d - (∑ s : Fin N, w s d) / (N : ℝ)) = 0 := by
    rw [← Finset.mul_sum, hcross, mul_zero]
  rw [hmid, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Headline Theorem 1 (Static Mean-Bias Head-Folding Pythagorean Optimality):**
    For any `0 < N`, `D : ℕ`, dynamic trajectory `w`, and static replacement `c`:
    (a) Exact Pythagorean decomposition around `wBar w`;
    (b) `wBar w` is the unique global minimizer of `sse w`;
    (c) `wBar w` strictly beats zero-ablation (`c = 0`) whenever `wBar w ≠ 0`;
    (d) Exact zero residual error on any constant-bias head. -/
theorem meanBias_folding_pythagorean_optimality {N D : ℕ} (hN : 0 < N)
    (w : Fin N → Fin D → ℝ) :
    (∀ c : Fin D → ℝ,
      sse w c = sse w (wBar w) + (N : ℝ) * ∑ d : Fin D, (wBar w d - c d) ^ 2) ∧
    (∀ c : Fin D → ℝ, sse w (wBar w) ≤ sse w c ∧ (sse w c = sse w (wBar w) ↔ c = wBar w)) ∧
    (sse w (fun _ => 0) = sse w (wBar w) + (N : ℝ) * ∑ d : Fin D, (wBar w d) ^ 2 ∧
      (wBar w ≠ (fun _ => 0) → sse w (wBar w) < sse w (fun _ => 0))) ∧
    (∀ c₀ : Fin D → ℝ, (∀ t : Fin N, w t = c₀) → wBar w = c₀ ∧ sse w (wBar w) = 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun c => sse_pythagorean hN w c, ?_, ?_, ?_⟩
  · intro c
    have hpyth := sse_pythagorean hN w c
    have hsq : 0 ≤ ∑ d : Fin D, (wBar w d - c d) ^ 2 :=
      Finset.sum_nonneg fun d _ => sq_nonneg _
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro heq
      have hmul : (N : ℝ) * ∑ d : Fin D, (wBar w d - c d) ^ 2 = 0 := by linarith
      have hsum0 : ∑ d : Fin D, (wBar w d - c d) ^ 2 = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hNpos)
      funext d
      have hd0 : (wBar w d - c d) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hsum0 d (Finset.mem_univ d)
      linarith [sq_eq_zero_iff.mp hd0]
    · intro hc
      rw [hc]
  · have h0 := sse_pythagorean hN w (fun _ => 0)
    have h0' : sse w (fun _ => 0) = sse w (wBar w) + (N : ℝ) * ∑ d : Fin D, (wBar w d) ^ 2 := by
      simpa using h0
    refine ⟨h0', fun hne => ?_⟩
    have hex : ∃ d : Fin D, wBar w d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨d₀, hd₀⟩
    have hpos_term : 0 < (wBar w d₀) ^ 2 := sq_pos_of_ne_zero hd₀
    have hsum_pos : 0 < ∑ d : Fin D, (wBar w d) ^ 2 :=
      lt_of_lt_of_le hpos_term
        (Finset.single_le_sum (fun d _ => sq_nonneg (wBar w d)) (Finset.mem_univ d₀))
    nlinarith
  · intro c₀ hconst
    have hbar : wBar w = c₀ := by
      funext d
      unfold wBar
      have hcongr : ∑ t : Fin N, w t d = ∑ _t : Fin N, c₀ d :=
        Finset.sum_congr rfl fun t _ => congrFun (hconst t) d
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp [hN0]
    refine ⟨hbar, ?_⟩
    rw [hbar]
    unfold sse
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun d _ => ?_
    rw [congrFun (hconst t) d, sub_self, zero_pow (by norm_num)]

end MeanBiasFolding

/-! ## Part 2: RoPE U(1) Invertibility, Clean Post-Quant Zero-UV-Leak & Nyquist Attenuation -/

section RoPECleanMaskNyquist

/-- Clean post-quantization masked projection: applies arbitrary quantizer `Q`, then zeros
    all UV coordinates (`mask d = false`) AFTER dequantization so asymmetric zero-points
    cannot leak into the UV subspace. -/
def cleanMaskQuant {D : ℕ} (mask : Fin D → Bool)
    (Q : (Fin D → ℝ) → (Fin D → ℝ)) (x : Fin D → ℝ) : Fin D → ℝ :=
  fun d => if mask d = true then Q x d else 0

/-- Block-averaged rotary key for a constant content vector `c : Fin 2 → ℝ` across
    `B` consecutive integer positions `0, …, B - 1` at angular frequency `ω`. -/
noncomputable def blkMean (B : ℕ) (ω : ℝ) (c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => (∑ j : Fin B, rope2D ((j.val : ℝ) * ω) c i) / (B : ℝ)

private lemma rope2D_add (θ₁ θ₂ : ℝ) (x : Fin 2 → ℝ) :
    rope2D θ₁ (rope2D θ₂ x) = rope2D (θ₁ + θ₂) x := by
  funext i
  fin_cases i
  · simp [rope2D, Real.cos_add, Real.sin_add]; ring
  · simp [rope2D, Real.cos_add, Real.sin_add]; ring

private lemma rope2D_zero (x : Fin 2 → ℝ) : rope2D 0 x = x := by
  funext i
  fin_cases i <;> simp [rope2D]

private lemma sum_cos_mul_sin_half (B : ℕ) (ω : ℝ) :
    (∑ j : Fin B, Real.cos ((j.val : ℝ) * ω)) * (2 * Real.sin (ω / 2)) =
    Real.sin (((B : ℝ) - 1 / 2) * ω) + Real.sin (ω / 2) := by
  have hrange :
      ∑ j : Fin B, Real.cos ((j.val : ℝ) * ω) * (2 * Real.sin (ω / 2)) =
      ∑ j ∈ Finset.range B, (Real.sin (((j : ℝ) + 1 / 2) * ω) - Real.sin (((j : ℝ) - 1 / 2) * ω)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ((j.val : ℝ) + 1 / 2) * ω = (j.val : ℝ) * ω + ω / 2 := by ring
    have h2 : ((j.val : ℝ) - 1 / 2) * ω = (j.val : ℝ) * ω - ω / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have htel :
      ∀ M : ℕ,
        ∑ j ∈ Finset.range M, (Real.sin (((j : ℝ) + 1 / 2) * ω) - Real.sin (((j : ℝ) - 1 / 2) * ω)) =
        Real.sin (((M : ℝ) - 1 / 2) * ω) - Real.sin ((-(1 / 2 : ℝ)) * ω) := by
    intro M
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring_nf
  rw [Finset.sum_mul, hrange, htel B]
  have hneg : (-(1 / 2 : ℝ)) * ω = -(ω / 2) := by ring
  rw [hneg, Real.sin_neg]
  ring

private lemma sum_sin_mul_sin_half (B : ℕ) (ω : ℝ) :
    (∑ j : Fin B, Real.sin ((j.val : ℝ) * ω)) * (2 * Real.sin (ω / 2)) =
    Real.cos (ω / 2) - Real.cos (((B : ℝ) - 1 / 2) * ω) := by
  have hrange :
      ∑ j : Fin B, Real.sin ((j.val : ℝ) * ω) * (2 * Real.sin (ω / 2)) =
      ∑ j ∈ Finset.range B, (Real.cos (((j : ℝ) - 1 / 2) * ω) - Real.cos (((j : ℝ) + 1 / 2) * ω)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ((j.val : ℝ) + 1 / 2) * ω = (j.val : ℝ) * ω + ω / 2 := by ring
    have h2 : ((j.val : ℝ) - 1 / 2) * ω = (j.val : ℝ) * ω - ω / 2 := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  have htel :
      ∀ M : ℕ,
        ∑ j ∈ Finset.range M, (Real.cos (((j : ℝ) - 1 / 2) * ω) - Real.cos (((j : ℝ) + 1 / 2) * ω)) =
        Real.cos ((-(1 / 2 : ℝ)) * ω) - Real.cos (((M : ℝ) - 1 / 2) * ω) := by
    intro M
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring_nf
  rw [Finset.sum_mul, hrange, htel B]
  have hneg : (-(1 / 2 : ℝ)) * ω = -(ω / 2) := by ring
  rw [hneg, Real.cos_neg]

private lemma dirichlet_sum_normSq (B : ℕ) (ω : ℝ) :
    ((∑ j : Fin B, Real.cos ((j.val : ℝ) * ω)) ^ 2 +
     (∑ j : Fin B, Real.sin ((j.val : ℝ) * ω)) ^ 2) * (Real.sin (ω / 2)) ^ 2 =
    (Real.sin ((B : ℝ) * ω / 2)) ^ 2 := by
  set C := ∑ j : Fin B, Real.cos ((j.val : ℝ) * ω)
  set S := ∑ j : Fin B, Real.sin ((j.val : ℝ) * ω)
  have hC := sum_cos_mul_sin_half B ω
  have hS := sum_sin_mul_sin_half B ω
  have h4 :
      4 * ((C ^ 2 + S ^ 2) * (Real.sin (ω / 2)) ^ 2) =
      (C * (2 * Real.sin (ω / 2))) ^ 2 + (S * (2 * Real.sin (ω / 2))) ^ 2 := by ring
  rw [hC, hS] at h4
  have htrig :
      (Real.sin (((B : ℝ) - 1 / 2) * ω) + Real.sin (ω / 2)) ^ 2 +
      (Real.cos (ω / 2) - Real.cos (((B : ℝ) - 1 / 2) * ω)) ^ 2 =
      4 * (Real.sin ((B : ℝ) * ω / 2)) ^ 2 := by
    have hdiff : ((B : ℝ) - 1 / 2) * ω - (-(ω / 2)) = (B : ℝ) * ω := by ring
    have hcos_sub := Real.cos_sub (((B : ℝ) - 1 / 2) * ω) (-(ω / 2))
    rw [hdiff, Real.cos_neg, Real.sin_neg] at hcos_sub
    have hdouble : Real.cos ((B : ℝ) * ω) = 1 - 2 * (Real.sin ((B : ℝ) * ω / 2)) ^ 2 := by
      have harg : Real.cos ((B : ℝ) * ω) = Real.cos (2 * ((B : ℝ) * ω / 2)) := by ring_nf
      rw [harg, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq ((B : ℝ) * ω / 2)]
    have h1 := Real.sin_sq_add_cos_sq (((B : ℝ) - 1 / 2) * ω)
    have h2 := Real.sin_sq_add_cos_sq (ω / 2)
    nlinarith
  linarith

private lemma blkMean_dirichlet_identity {B : ℕ} (hB : 0 < B) (ω : ℝ) (c : Fin 2 → ℝ) :
    ((B : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 2) * dotProduct (blkMean B ω c) (blkMean B ω c) =
    (Real.sin ((B : ℝ) * ω / 2)) ^ 2 * dotProduct c c := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  set C := ∑ j : Fin B, Real.cos ((j.val : ℝ) * ω)
  set S := ∑ j : Fin B, Real.sin ((j.val : ℝ) * ω)
  have hb0 : blkMean B ω c 0 = (C * c 0 - S * c 1) / (B : ℝ) := by
    unfold blkMean rope2D
    simp only [Matrix.cons_val_zero, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hb1 : blkMean B ω c 1 = (S * c 0 + C * c 1) / (B : ℝ) := by
    unfold blkMean rope2D
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have hdot_blk : dotProduct (blkMean B ω c) (blkMean B ω c) =
      ((C ^ 2 + S ^ 2) * (c 0 * c 0 + c 1 * c 1)) / (B : ℝ) ^ 2 := by
    unfold dotProduct
    rw [Fin.sum_univ_two, hb0, hb1]
    field_simp [hB0]
    ring
  have hdot_c : dotProduct c c = c 0 * c 0 + c 1 * c 1 := by
    unfold dotProduct
    rw [Fin.sum_univ_two]
  rw [hdot_blk, hdot_c]
  have hdir := dirichlet_sum_normSq B ω
  have hcancel :
      ((B : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 2) *
        (((C ^ 2 + S ^ 2) * (c 0 * c 0 + c 1 * c 1)) / (B : ℝ) ^ 2) =
      ((C ^ 2 + S ^ 2) * (Real.sin (ω / 2)) ^ 2) * (c 0 * c 0 + c 1 * c 1) := by
    field_simp [hB0]
  rw [hcancel, hdir]

/-- **Headline Theorem 2 (RoPE U(1) Invertibility, Clean Post-Quant Zero-UV-Leak & Nyquist Attenuation):**
    (a) Exact `U(1)` additive composition and exact left/right invertibility of `rope2D`;
    (b) Clean post-quantization masking enforces identically `0` on every UV coordinate and
        restricts inner products strictly to IR coordinates;
    (c) Exact Dirichlet-kernel block-averaging attenuation identity, exact `ω = 0` IR preservation,
        and the `1 / (B * sin(ω/2))^2` envelope upper bound whenever `sin(ω/2) ≠ 0`. -/
theorem rope_invertibility_clean_mask_and_nyquist_attenuation :
    (∀ (θ₁ θ₂ : ℝ) (x : Fin 2 → ℝ),
      rope2D θ₁ (rope2D θ₂ x) = rope2D (θ₁ + θ₂) x ∧
      rope2D 0 x = x ∧
      rope2D (-θ₁) (rope2D θ₁ x) = x ∧
      rope2D θ₁ (rope2D (-θ₁) x) = x) ∧
    (∀ {D : ℕ} (mask : Fin D → Bool) (Q : (Fin D → ℝ) → (Fin D → ℝ)) (u v : Fin D → ℝ),
      (∀ d : Fin D, mask d = false → cleanMaskQuant mask Q v d = 0) ∧
      (∑ d : Fin D, u d * cleanMaskQuant mask Q v d =
       ∑ d ∈ Finset.univ.filter (fun d => mask d = true), u d * Q v d)) ∧
    (∀ {B : ℕ}, 0 < B → ∀ (ω : ℝ) (c : Fin 2 → ℝ),
      ((B : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 2) * dotProduct (blkMean B ω c) (blkMean B ω c) =
        (Real.sin ((B : ℝ) * ω / 2)) ^ 2 * dotProduct c c ∧
      blkMean B 0 c = c ∧
      (Real.sin (ω / 2) ≠ 0 →
        dotProduct (blkMean B ω c) (blkMean B ω c) ≤
          (1 / ((B : ℝ) * Real.sin (ω / 2)) ^ 2) * dotProduct c c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ₁ θ₂ x
    refine ⟨rope2D_add θ₁ θ₂ x, rope2D_zero x, ?_, ?_⟩
    · rw [rope2D_add, neg_add_cancel, rope2D_zero]
    · rw [rope2D_add, add_neg_cancel, rope2D_zero]
  · intro D mask Q u v
    constructor
    · intro d hfalse
      simp [cleanMaskQuant, hfalse]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold cleanMaskQuant
      by_cases hm : mask d = true <;> simp [hm]
  · intro B hB ω c
    have hdir := blkMean_dirichlet_identity hB ω c
    have hzero : blkMean B 0 c = c := by
      funext i
      unfold blkMean
      have hconst : ∑ j : Fin B, rope2D ((j.val : ℝ) * 0) c i = ∑ _j : Fin B, c i :=
        Finset.sum_congr rfl fun j _ => by rw [mul_zero, rope2D_zero]
      rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
      field_simp [hB0]
    refine ⟨hdir, hzero, fun hsin => ?_⟩
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hden_pos : 0 < ((B : ℝ) * Real.sin (ω / 2)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hBpos) hsin)
    have hden_eq : (B : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 2 = ((B : ℝ) * Real.sin (ω / 2)) ^ 2 := by
      ring
    have hsin_le : (Real.sin ((B : ℝ) * ω / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hdot_nn : 0 ≤ dotProduct c c := by
      unfold dotProduct
      rw [Fin.sum_univ_two]
      nlinarith
    have hmul_le :
        ((B : ℝ) * Real.sin (ω / 2)) ^ 2 * dotProduct (blkMean B ω c) (blkMean B ω c) ≤
        1 * dotProduct c c := by
      rw [← hden_eq, hdir]
      exact mul_le_mul_of_nonneg_right hsin_le hdot_nn
    have hdiv := (le_div_iff₀' hden_pos).mpr (by simpa using hmul_le)
    simpa [div_eq_mul_inv, one_div, mul_comm] using hdiv

end RoPECleanMaskNyquist

/-! ## Part 3: Closed-Form Ridge Tuning-Fork Optimality, Mask Preservation & Zero-Drift -/

section RidgeTuningFork

/-- Squared Frobenius norm of a weight-update matrix `Δ : Fin D_out → Fin D_in → ℝ`. -/
def frobSq {D_out D_in : ℕ} (Δ : Fin D_out → Fin D_in → ℝ) : ℝ :=
  ∑ o : Fin D_out, ∑ i : Fin D_in, (Δ o i) ^ 2

/-- Unregularized residual squared loss `‖X Δᵀ - R‖_F^2`. -/
def dataLoss {N D_in D_out : ℕ}
    (X : Fin N → Fin D_in → ℝ) (R : Fin N → Fin D_out → ℝ)
    (Δ : Fin D_out → Fin D_in → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ o : Fin D_out, ((∑ i : Fin D_in, X n i * Δ o i) - R n o) ^ 2

/-- Regularized ridge tuning-fork objective `‖X Δᵀ - R‖_F^2 + λ ‖Δ‖_F^2`. -/
def ridgeObj {N D_in D_out : ℕ}
    (X : Fin N → Fin D_in → ℝ) (R : Fin N → Fin D_out → ℝ)
    (lam : ℝ) (Δ : Fin D_out → Fin D_in → ℝ) : ℝ :=
  dataLoss X R Δ + lam * frobSq Δ

/-- Normal-equation predicate `(Xᵀ X + λ I) ΔStarᵀ = Xᵀ R`. -/
def NormalEq {N D_in D_out : ℕ}
    (X : Fin N → Fin D_in → ℝ) (R : Fin N → Fin D_out → ℝ)
    (lam : ℝ) (ΔStar : Fin D_out → Fin D_in → ℝ) : Prop :=
  ∀ o : Fin D_out, ∀ i : Fin D_in,
    (∑ n : Fin N, X n i * (∑ j : Fin D_in, X n j * ΔStar o j)) + lam * ΔStar o i =
    ∑ n : Fin N, X n i * R n o

private lemma ridgeObj_completion {N D_in D_out : ℕ}
    (X : Fin N → Fin D_in → ℝ) (R : Fin N → Fin D_out → ℝ)
    (lam : ℝ) (ΔStar Δ : Fin D_out → Fin D_in → ℝ)
    (hNE : NormalEq X R lam ΔStar) :
    ridgeObj X R lam Δ =
      ridgeObj X R lam ΔStar +
      (∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * (Δ o i - ΔStar o i)) ^ 2) +
      lam * (∑ o : Fin D_out, ∑ i : Fin D_in, (Δ o i - ΔStar o i) ^ 2) := by
  unfold ridgeObj dataLoss frobSq
  -- Express Δ = ΔStar + δ where δ = Δ - ΔStar
  set δ : Fin D_out → Fin D_in → ℝ := fun o i => Δ o i - ΔStar o i
  have hdata :
      ∑ n : Fin N, ∑ o : Fin D_out, ((∑ i : Fin D_in, X n i * Δ o i) - R n o) ^ 2 =
      (∑ n : Fin N, ∑ o : Fin D_out, ((∑ i : Fin D_in, X n i * ΔStar o i) - R n o) ^ 2) +
      2 * (∑ n : Fin N, ∑ o : Fin D_out,
            ((∑ i : Fin D_in, X n i * ΔStar o i) - R n o) * (∑ i : Fin D_in, X n i * δ o i)) +
      (∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * δ o i) ^ 2) := by
    have hpt : ∀ n o,
        ((∑ i : Fin D_in, X n i * Δ o i) - R n o) ^ 2 =
        ((∑ i : Fin D_in, X n i * ΔStar o i) - R n o) ^ 2 +
        2 * (((∑ i : Fin D_in, X n i * ΔStar o i) - R n o) * (∑ i : Fin D_in, X n i * δ o i)) +
        (∑ i : Fin D_in, X n i * δ o i) ^ 2 := by
      intro n o
      have hlin : ∑ i : Fin D_in, X n i * Δ o i =
          (∑ i : Fin D_in, X n i * ΔStar o i) + (∑ i : Fin D_in, X n i * δ o i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [δ]; ring
      rw [hlin]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfrob :
      ∑ o : Fin D_out, ∑ i : Fin D_in, (Δ o i) ^ 2 =
      (∑ o : Fin D_out, ∑ i : Fin D_in, (ΔStar o i) ^ 2) +
      2 * (∑ o : Fin D_out, ∑ i : Fin D_in, ΔStar o i * δ o i) +
      (∑ o : Fin D_out, ∑ i : Fin D_in, (δ o i) ^ 2) := by
    have hpt : ∀ o i,
        (Δ o i) ^ 2 = (ΔStar o i) ^ 2 + 2 * (ΔStar o i * δ o i) + (δ o i) ^ 2 := by
      intro o i
      have hΔ : Δ o i = ΔStar o i + δ o i := by simp only [δ]; ring
      rw [hΔ]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Cross term vanishes identically by NormalEq
  have hcross :
      (∑ n : Fin N, ∑ o : Fin D_out,
          ((∑ j : Fin D_in, X n j * ΔStar o j) - R n o) * (∑ i : Fin D_in, X n i * δ o i)) +
      lam * (∑ o : Fin D_out, ∑ i : Fin D_in, ΔStar o i * δ o i) = 0 := by
    have hreord :
        ∑ n : Fin N, ∑ o : Fin D_out,
            ((∑ j : Fin D_in, X n j * ΔStar o j) - R n o) * (∑ i : Fin D_in, X n i * δ o i) =
        ∑ o : Fin D_out, ∑ i : Fin D_in,
            ((∑ n : Fin N, X n i * (∑ j : Fin D_in, X n j * ΔStar o j)) -
             (∑ n : Fin N, X n i * R n o)) * δ o i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ => ?_
      have h1 :
          ∑ n : Fin N, ((∑ j : Fin D_in, X n j * ΔStar o j) - R n o) * (∑ i : Fin D_in, X n i * δ o i) =
          ∑ n : Fin N, ∑ i : Fin D_in,
            (((∑ j : Fin D_in, X n j * ΔStar o j) - R n o) * X n i) * δ o i := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hreord, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne := hNE o i
    have hcomb :
        ((∑ n : Fin N, X n i * (∑ j : Fin D_in, X n j * ΔStar o j)) -
         (∑ n : Fin N, X n i * R n o)) * δ o i + lam * (ΔStar o i * δ o i) =
        ((∑ n : Fin N, X n i * (∑ j : Fin D_in, X n j * ΔStar o j)) + lam * ΔStar o i -
         (∑ n : Fin N, X n i * R n o)) * δ o i := by ring
    rw [hcomb, hne, sub_self, zero_mul]
  rw [hdata, hfrob]
  linarith

/-- **Headline Theorem 3 (Closed-Form Ridge Tuning-Fork Optimality, Strict Descent, Mask Preservation & Zero-Drift):**
    For any `0 < lam` and normal-equation solution `ΔStar` (`(Xᵀ X + λ I) ΔStarᵀ = Xᵀ R`):
    (a) Exact quadratic completion and unique global optimality of `ridgeObj X R lam`;
    (b) Exact unregularized residual descent (`dataLoss X R ΔStar ≤ dataLoss X R 0`, strict if `ΔStar ≠ 0`);
    (c) Exact zero-drift equilibrium (`R = 0 → ΔStar = 0`);
    (d) Exact pruned-column support preservation (`(∀ n, X n i = 0) → ∀ o, ΔStar o i = 0`). -/
theorem ridge_tuning_fork_optimality_and_zero_drift {N D_in D_out : ℕ}
    (X : Fin N → Fin D_in → ℝ) (R : Fin N → Fin D_out → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ΔStar : Fin D_out → Fin D_in → ℝ) (hNE : NormalEq X R lam ΔStar) :
    (∀ Δ : Fin D_out → Fin D_in → ℝ,
      ridgeObj X R lam Δ =
        ridgeObj X R lam ΔStar +
        (∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * (Δ o i - ΔStar o i)) ^ 2) +
        lam * (∑ o : Fin D_out, ∑ i : Fin D_in, (Δ o i - ΔStar o i) ^ 2)) ∧
    (∀ Δ : Fin D_out → Fin D_in → ℝ,
      ridgeObj X R lam ΔStar ≤ ridgeObj X R lam Δ ∧
      (ridgeObj X R lam Δ = ridgeObj X R lam ΔStar ↔ Δ = ΔStar)) ∧
    (dataLoss X R (fun _ _ => 0) =
        dataLoss X R ΔStar +
        (∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * ΔStar o i) ^ 2) +
        2 * lam * frobSq ΔStar ∧
      dataLoss X R ΔStar ≤ dataLoss X R (fun _ _ => 0) ∧
      (ΔStar ≠ (fun _ _ => 0) → dataLoss X R ΔStar < dataLoss X R (fun _ _ => 0))) ∧
    ((∀ n o, R n o = 0) → ΔStar = (fun _ _ => 0)) ∧
    (∀ i : Fin D_in, (∀ n : Fin N, X n i = 0) → ∀ o : Fin D_out, ΔStar o i = 0) := by
  refine ⟨fun Δ => ridgeObj_completion X R lam ΔStar Δ hNE, ?_, ?_, ?_, ?_⟩
  · intro Δ
    have hcomp := ridgeObj_completion X R lam ΔStar Δ hNE
    have hpred_nn : 0 ≤ ∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * (Δ o i - ΔStar o i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfrob_nn : 0 ≤ ∑ o : Fin D_out, ∑ i : Fin D_in, (Δ o i - ΔStar o i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro heq
      have hfrob0 : ∑ o : Fin D_out, ∑ i : Fin D_in, (Δ o i - ΔStar o i) ^ 2 = 0 := by nlinarith
      funext o i
      have ho0 : ∑ j : Fin D_in, (Δ o j - ΔStar o j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hfrob0 o (Finset.mem_univ o)
      have hi0 : (Δ o i - ΔStar o i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ho0 i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hi0]
    · intro hEq; rw [hEq]
  · have hcomp0 := ridgeObj_completion X R lam ΔStar (fun _ _ => 0) hNE
    have hr0 : ridgeObj X R lam (fun _ _ => 0) = dataLoss X R (fun _ _ => 0) := by
      unfold ridgeObj frobSq
      simp
    have hpred_eq :
        (∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * ((0 : ℝ) - ΔStar o i)) ^ 2) =
        (∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * ΔStar o i) ^ 2) := by
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun o _ => ?_
      have hneg : (∑ i : Fin D_in, X n i * ((0 : ℝ) - ΔStar o i)) =
          -(∑ i : Fin D_in, X n i * ΔStar o i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hneg, neg_sq]
    have hfrob_eq :
        (∑ o : Fin D_out, ∑ i : Fin D_in, ((0 : ℝ) - ΔStar o i) ^ 2) = frobSq ΔStar := by
      unfold frobSq
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun i _ => by ring
    have hdesc :
        dataLoss X R (fun _ _ => 0) =
        dataLoss X R ΔStar +
        (∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * ΔStar o i) ^ 2) +
        2 * lam * frobSq ΔStar := by
      rw [hr0] at hcomp0
      unfold ridgeObj at hcomp0
      rw [hpred_eq, hfrob_eq] at hcomp0
      linarith
    have hpred_nn : 0 ≤ ∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * ΔStar o i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfrob_nn : 0 ≤ frobSq ΔStar :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨hdesc, by nlinarith, fun hne => ?_⟩
    have hex : ∃ o i, ΔStar o i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext fun o => funext fun i => hall o i)
    rcases hex with ⟨o₀, i₀, hnz⟩
    have hterm_pos : 0 < (ΔStar o₀ i₀) ^ 2 := sq_pos_of_ne_zero hnz
    have hrow_pos : 0 < ∑ i : Fin D_in, (ΔStar o₀ i) ^ 2 :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun i _ => sq_nonneg (ΔStar o₀ i)) (Finset.mem_univ i₀))
    have hfrob_pos : 0 < frobSq ΔStar :=
      lt_of_lt_of_le hrow_pos
        (Finset.single_le_sum (fun o _ => Finset.sum_nonneg fun i _ => sq_nonneg (ΔStar o i))
          (Finset.mem_univ o₀))
    nlinarith
  · intro hR0
    have hcomp0 := ridgeObj_completion X R lam ΔStar (fun _ _ => 0) hNE
    have hzero_obj : ridgeObj X R lam (fun _ _ => 0) = 0 := by
      unfold ridgeObj dataLoss frobSq
      simp [hR0]
    have hstar_nn : 0 ≤ ridgeObj X R lam ΔStar := by
      unfold ridgeObj dataLoss frobSq
      have h1 : 0 ≤ ∑ n : Fin N, ∑ o : Fin D_out, ((∑ i : Fin D_in, X n i * ΔStar o i) - R n o) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∑ o : Fin D_out, ∑ i : Fin D_in, (ΔStar o i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hpred_nn : 0 ≤ ∑ n : Fin N, ∑ o : Fin D_out, (∑ i : Fin D_in, X n i * ((0 : ℝ) - ΔStar o i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfrob_nn : 0 ≤ ∑ o : Fin D_out, ∑ i : Fin D_in, ((0 : ℝ) - ΔStar o i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfrob0 : ∑ o : Fin D_out, ∑ i : Fin D_in, ((0 : ℝ) - ΔStar o i) ^ 2 = 0 := by nlinarith
    funext o i
    have ho0 : ∑ j : Fin D_in, ((0 : ℝ) - ΔStar o j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hfrob0 o (Finset.mem_univ o)
    have hi0 : ((0 : ℝ) - ΔStar o i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ho0 i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi0]
  · intro i hX0 o
    have hne := hNE o i
    simp only [hX0, zero_mul, Finset.sum_const_zero, zero_add] at hne
    exact (mul_eq_zero.mp hne).resolve_left (ne_of_gt hlam)

end RidgeTuningFork

/-! ## Part 4: Split-UV Row-Partition IR Exactness & Parameter-Reduction Criterion -/

section SplitUVPartition

/-- Row-partitioned Split-UV linear operator: exact dense weights `W` on IR rows (`isIR o = true`)
    and low-rank factor product `A * B` on UV rows (`isIR o = false`). -/
def splitUVMat {D_out D_in r : ℕ}
    (isIR : Fin D_out → Bool) (W : Fin D_out → Fin D_in → ℝ)
    (A : Fin D_out → Fin r → ℝ) (B : Fin r → Fin D_in → ℝ) :
    Fin D_out → Fin D_in → ℝ :=
  fun o i => if isIR o = true then W o i else ∑ k : Fin r, A o k * B k i

/-- Dense linear projection parameter count `D_out * D_in`. -/
def denseParams (D_out D_in : ℕ) : ℕ := D_out * D_in

/-- Split-UV factored linear projection parameter count `n_IR * D_in + r * (n_UV + D_in)`. -/
def splitUVParams (n_IR n_UV D_in r : ℕ) : ℕ := n_IR * D_in + r * (n_UV + D_in)

/-- **Headline Theorem 4 (Split-UV Row-Partition IR Exactness & Parameter-Reduction Criterion):**
    (a) Exact IR-subspace preservation: every IR row inner product matches `W` identically (`0` IR error);
    (b) Total squared projection error isolates exclusively to UV rows (`isIR o = false`);
    (c) For `n_IR + n_UV = D_out`, `splitUVParams < denseParams ↔ r * (n_UV + D_in) < n_UV * D_in`. -/
theorem splitUV_ir_exactness_and_param_criterion {D_out D_in r : ℕ}
    (isIR : Fin D_out → Bool) (W : Fin D_out → Fin D_in → ℝ)
    (A : Fin D_out → Fin r → ℝ) (B : Fin r → Fin D_in → ℝ) :
    (∀ (x : Fin D_in → ℝ) (o : Fin D_out), isIR o = true →
      ∑ i : Fin D_in, splitUVMat isIR W A B o i * x i = ∑ i : Fin D_in, W o i * x i) ∧
    (∀ x : Fin D_in → ℝ,
      ∑ o ∈ Finset.univ.filter (fun o => isIR o = true),
        ((∑ i : Fin D_in, splitUVMat isIR W A B o i * x i) - (∑ i : Fin D_in, W o i * x i)) ^ 2 = 0) ∧
    (∀ x : Fin D_in → ℝ,
      ∑ o : Fin D_out,
        ((∑ i : Fin D_in, splitUVMat isIR W A B o i * x i) - (∑ i : Fin D_in, W o i * x i)) ^ 2 =
      ∑ o ∈ Finset.univ.filter (fun o => isIR o = false),
        ((∑ i : Fin D_in, (∑ k : Fin r, A o k * B k i) * x i) - (∑ i : Fin D_in, W o i * x i)) ^ 2) ∧
    (∀ n_IR n_UV : ℕ, n_IR + n_UV = D_out →
      (splitUVParams n_IR n_UV D_in r < denseParams D_out D_in ↔
        r * (n_UV + D_in) < n_UV * D_in) ∧
      denseParams D_out D_in - splitUVParams n_IR n_UV D_in r =
        n_UV * D_in - r * (n_UV + D_in)) := by
  have hir : ∀ (x : Fin D_in → ℝ) (o : Fin D_out), isIR o = true →
      ∑ i : Fin D_in, splitUVMat isIR W A B o i * x i = ∑ i : Fin D_in, W o i * x i := by
    intro x o ho
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [splitUVMat, ho]
  refine ⟨hir, ?_, ?_, ?_⟩
  · intro x
    refine Finset.sum_eq_zero fun o ho => ?_
    have htrue : isIR o = true := (Finset.mem_filter.mp ho).2
    rw [hir x o htrue, sub_self, zero_pow (by norm_num)]
  · intro x
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    cases hb : isIR o
    · simp [splitUVMat, hb]
    · simp [splitUVMat, hb]
  · intro n_IR n_UV hpart
    unfold splitUVParams denseParams
    rw [← hpart, Nat.add_mul]
    constructor
    · omega
    · omega

end SplitUVPartition

/-! ## Part 5: Top-K Lumped-Tail Chord-KL Non-Negativity & Zero-Drift Equilibrium -/

section TopKChordKL

/-- Top-K lumped-tail Chord-KL divergence:
    `∑_{k=1}^K p_k log(p_k / q_k) + p_tail log(p_tail / q_tail)`. -/
noncomputable def chordKL {K : ℕ}
    (p : Fin K → ℝ) (p_tail : ℝ) (q : Fin K → ℝ) (q_tail : ℝ) : ℝ :=
  (∑ k : Fin K, p k * Real.log (p k / q k)) + p_tail * Real.log (p_tail / q_tail)

private lemma term_kl_ge_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hinv : Real.log (a / b) = -Real.log (b / a) := by
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
    ring
  rw [hinv]
  have hmul : a * Real.log (b / a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left hlog (le_of_lt ha)
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hrhs : a * (b / a - 1) = b - a := by field_simp [ha0]
  linarith

private lemma term_kl_eq_diff_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (a / b) - (a - b) = 0 ↔ b = a := by
  constructor
  · intro heq
    by_contra hne
    have hdiv_ne : b / a ≠ 1 := by
      intro h1
      exact hne (by have ha0 : a ≠ 0 := ne_of_gt ha; exact (div_eq_one_iff_eq ha0).mp h1)
    have hlt : Real.log (b / a) < b / a - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hb ha) hdiv_ne
    have hinv : Real.log (a / b) = -Real.log (b / a) := by
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
      ring
    have hmul : a * Real.log (b / a) < a * (b / a - 1) := mul_lt_mul_of_pos_left hlt ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hrhs : a * (b / a - 1) = b - a := by field_simp [ha0]
    rw [hinv] at heq
    linarith
  · intro hba
    rw [hba, div_self (ne_of_gt ha), Real.log_one]
    ring

/-- **Headline Theorem 5 (Top-K Lumped-Tail Chord-KL Non-Negativity & Zero-Drift Equilibrium):**
    For any `K : ℕ` and strictly positive top-K + tail simplex pairs `(p, p_tail)` and `(q, q_tail)`:
    (a) `0 ≤ chordKL p p_tail q q_tail`;
    (b) `chordKL p p_tail q q_tail = 0 ↔ (∀ k, q k = p k) ∧ q_tail = p_tail`. -/
theorem topK_chordKL_nonneg_and_zero_drift {K : ℕ}
    (p : Fin K → ℝ) (p_tail : ℝ) (q : Fin K → ℝ) (q_tail : ℝ)
    (hp : ∀ k, 0 < p k) (hp_tail : 0 < p_tail)
    (hq : ∀ k, 0 < q k) (hq_tail : 0 < q_tail)
    (hsum_p : (∑ k : Fin K, p k) + p_tail = 1)
    (hsum_q : (∑ k : Fin K, q k) + q_tail = 1) :
    0 ≤ chordKL p p_tail q q_tail ∧
    (chordKL p p_tail q q_tail = 0 ↔ (∀ k : Fin K, q k = p k) ∧ q_tail = p_tail) := by
  have hdecomp :
      chordKL p p_tail q q_tail =
      (∑ k : Fin K, (p k * Real.log (p k / q k) - (p k - q k))) +
      (p_tail * Real.log (p_tail / q_tail) - (p_tail - q_tail)) := by
    unfold chordKL
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have hk_nn : ∀ k : Fin K, 0 ≤ p k * Real.log (p k / q k) - (p k - q k) :=
    fun k => sub_nonneg.mpr (term_kl_ge_diff (hp k) (hq k))
  have ht_nn : 0 ≤ p_tail * Real.log (p_tail / q_tail) - (p_tail - q_tail) :=
    sub_nonneg.mpr (term_kl_ge_diff hp_tail hq_tail)
  have hsum_nn : 0 ≤ ∑ k : Fin K, (p k * Real.log (p k / q k) - (p k - q k)) :=
    Finset.sum_nonneg fun k _ => hk_nn k
  refine ⟨by rw [hdecomp]; linarith, ?_⟩
  constructor
  · intro hzero
    rw [hdecomp] at hzero
    have hs0 : ∑ k : Fin K, (p k * Real.log (p k / q k) - (p k - q k)) = 0 := by linarith
    have ht0 : p_tail * Real.log (p_tail / q_tail) - (p_tail - q_tail) = 0 := by linarith
    refine ⟨fun k => ?_, (term_kl_eq_diff_iff hp_tail hq_tail).mp ht0⟩
    have hkeq : p k * Real.log (p k / q k) - (p k - q k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hk_nn i).mp hs0 k (Finset.mem_univ k)
    exact (term_kl_eq_diff_iff (hp k) (hq k)).mp hkeq
  · rintro ⟨hq_eq, hqt_eq⟩
    rw [hdecomp]
    have hs0 : ∑ k : Fin K, (p k * Real.log (p k / q k) - (p k - q k)) = 0 :=
      Finset.sum_eq_zero fun k _ => (term_kl_eq_diff_iff (hp k) (hq k)).mpr (hq_eq k)
    have ht0 : p_tail * Real.log (p_tail / q_tail) - (p_tail - q_tail) = 0 :=
      (term_kl_eq_diff_iff hp_tail hq_tail).mpr hqt_eq
    linarith

end TopKChordKL

/-! ## Part 6: Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Headline Theorem 6 (Non-Vacuity Witness):**
    Instantiates all 5 headline theorems on concrete numerical witnesses:
    1. Mean-bias folding strictly beats zero-ablation (`sse = 2 < 12`);
    2. Exact RoPE inversion at `θ = 1`, zero UV leak on clean 4D masked quantizer,
       and exact Nyquist destructive cancellation at `B = 4, ω = π/2` (`blkMean = 0`);
    3. Concrete ridge tuning-fork update `ΔStar = ![![12/5, 0]]` on a pruned column (`X · 1 = 0`)
       with strict residual descent (`(6/5)^2 < 36`) and exact zero-drift at `R = 0`;
    4. Qwen3-4B Split-UV parameter reduction (`1,507,328 < 2,621,440`, saving `1,114,112`);
    5. Concrete `K = 2` Chord-KL zero-drift (`= 0` at `q = p`) and strict positivity (`> 0` at perturbed `q`). -/
theorem coherenceLLM_plugAndPlay_nonvacuity_witness :
    -- 1. Mean-bias folding
    (let w : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![1, 1]]
     wBar w = ![2, 1] ∧ sse w (wBar w) = 2 ∧ sse w (fun _ => 0) = 12 ∧
     sse w (wBar w) < sse w (fun _ => 0)) ∧
    -- 2. RoPE invertibility, clean mask zero-UV-leak, and B=4 Nyquist cancellation
    (rope2D (-1) (rope2D 1 ![3, -4]) = ![3, -4] ∧
     (∀ Q : (Fin 4 → ℝ) → (Fin 4 → ℝ), ∀ x : Fin 4 → ℝ,
       cleanMaskQuant ![false, false, true, true] Q x 0 = 0 ∧
       cleanMaskQuant ![false, false, true, true] Q x 1 = 0) ∧
     dotProduct (blkMean 4 (Real.pi / 2) ![1, 0]) (blkMean 4 (Real.pi / 2) ![1, 0]) = 0) ∧
    -- 3. Masked closed-form ridge tuning-fork repair & strict descent
    (let X : Fin 1 → Fin 2 → ℝ := ![![2, 0]]
     let R : Fin 1 → Fin 1 → ℝ := ![![6]]
     let ΔStar : Fin 1 → Fin 2 → ℝ := ![![12 / 5, 0]]
     NormalEq X R 1 ΔStar ∧ ΔStar 0 1 = 0 ∧
     dataLoss X R ΔStar = 36 / 25 ∧ dataLoss X R (fun _ _ => 0) = 36 ∧
     dataLoss X R ΔStar < dataLoss X R (fun _ _ => 0)) ∧
    -- 4. Qwen3-4B Split-UV parameter reduction
    (splitUVParams 512 512 2560 64 = 1507328 ∧
     denseParams 1024 2560 = 2621440 ∧
     splitUVParams 512 512 2560 64 < denseParams 1024 2560 ∧
     denseParams 1024 2560 - splitUVParams 512 512 2560 64 = 1114112) ∧
    -- 5. Top-K Chord-KL zero-drift & strict positivity
    (let p : Fin 2 → ℝ := ![1 / 2, 1 / 4]
     let q : Fin 2 → ℝ := ![1 / 4, 1 / 2]
     chordKL p (1 / 4) p (1 / 4) = 0 ∧ 0 < chordKL p (1 / 4) q (1 / 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Mean-bias folding
    dsimp only
    set w : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![1, 1]]
    have hbar : wBar w = ![2, 1] := by
      funext d
      fin_cases d <;> (unfold wBar; rw [Fin.sum_univ_two]; norm_num [w])
    have hs1 : sse w (wBar w) = 2 := by
      rw [hbar]; unfold sse
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [w]
    have hs0 : sse w (fun _ => 0) = 12 := by
      unfold sse
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [w]
    exact ⟨hbar, hs1, hs0, by linarith⟩
  · -- 2. RoPE + clean mask + B=4 Nyquist cancellation
    have h2 := rope_invertibility_clean_mask_and_nyquist_attenuation
    refine ⟨(h2.1 1 0 ![3, -4]).2.2.1, ?_, ?_⟩
    · intro Q x
      exact ⟨(h2.2.1 ![false, false, true, true] Q x x).1 0 rfl,
             (h2.2.1 ![false, false, true, true] Q x x).1 1 rfl⟩
    · have hnyq := (h2.2.2 (B := 4) (by omega) (Real.pi / 2) ![1, 0]).1
      simp only [Nat.cast_ofNat] at hnyq
      have harg1 : (4 : ℝ) * (Real.pi / 2) / 2 = Real.pi := by ring
      have harg2 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
      rw [harg1, harg2, Real.sin_pi, Real.sin_pi_div_four] at hnyq
      have hpos : (0 : ℝ) < (4 : ℝ) ^ 2 * (Real.sqrt 2 / 2) ^ 2 := by positivity
      have h0 : ((4 : ℝ) ^ 2 * (Real.sqrt 2 / 2) ^ 2) *
          dotProduct (blkMean 4 (Real.pi / 2) ![1, 0]) (blkMean 4 (Real.pi / 2) ![1, 0]) = 0 := by
        simpa using hnyq
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hpos)
  · -- 3. Ridge tuning-fork
    dsimp only
    set X : Fin 1 → Fin 2 → ℝ := ![![2, 0]]
    set R : Fin 1 → Fin 1 → ℝ := ![![6]]
    set ΔStar : Fin 1 → Fin 2 → ℝ := ![![12 / 5, 0]]
    have hne : NormalEq X R 1 ΔStar := by
      intro o i
      fin_cases o; fin_cases i
      · simp [X, R, ΔStar, Fin.sum_univ_two]; norm_num
      · simp [X, R, ΔStar, Fin.sum_univ_two]
    have hpruned : ΔStar 0 1 = 0 := by simp [ΔStar]
    have hd1 : dataLoss X R ΔStar = 36 / 25 := by
      unfold dataLoss
      simp [X, R, ΔStar, Fin.sum_univ_two]
      norm_num
    have hd0 : dataLoss X R (fun _ _ => 0) = 36 := by
      unfold dataLoss
      simp [X, R]
      norm_num
    exact ⟨hne, hpruned, hd1, hd0, by linarith⟩
  · -- 4. Split-UV Qwen3-4B dimensions
    unfold splitUVParams denseParams
    norm_num
  · -- 5. Top-K Chord-KL
    dsimp only
    set p : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    set q : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    have hkl_self : chordKL p (1 / 4) p (1 / 4) = 0 := by
      have hp : ∀ k : Fin 2, 0 < p k := by intro k; fin_cases k <;> norm_num [p]
      have hsp : (∑ k : Fin 2, p k) + (1 / 4 : ℝ) = 1 := by
        rw [Fin.sum_univ_two]; norm_num [p]
      exact (topK_chordKL_nonneg_and_zero_drift p (1 / 4) p (1 / 4) hp (by norm_num) hp
        (by norm_num) hsp hsp).2.mpr ⟨fun _ => rfl, rfl⟩
    have hkl_pos : 0 < chordKL p (1 / 4) q (1 / 4) := by
      have hp : ∀ k : Fin 2, 0 < p k := by intro k; fin_cases k <;> norm_num [p]
      have hq : ∀ k : Fin 2, 0 < q k := by intro k; fin_cases k <;> norm_num [q]
      have hsp : (∑ k : Fin 2, p k) + (1 / 4 : ℝ) = 1 := by
        rw [Fin.sum_univ_two]; norm_num [p]
      have hsq : (∑ k : Fin 2, q k) + (1 / 4 : ℝ) = 1 := by
        rw [Fin.sum_univ_two]; norm_num [q]
      have hkl := topK_chordKL_nonneg_and_zero_drift p (1 / 4) q (1 / 4)
        hp (by norm_num) hq (by norm_num) hsp hsq
      rcases lt_or_eq_of_le hkl.1 with hlt | heq
      · exact hlt
      · exfalso
        have hEq := (hkl.2.mp heq.symm).1 0
        norm_num [p, q] at hEq
    exact ⟨hkl_self, hkl_pos⟩

end NonVacuityWitness

/-! ## Foundation NodeMeta Declarations (6 Kernel-Checked Theorems, `root := .mathematics`) -/

section RegisteredNodes

def node_meanBias_folding_pythagorean_optimality : NodeMeta :=
  { decl := ``meanBias_folding_pythagorean_optimality,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "STATIC MEAN-BIAS HEAD-FOLDING PYTHAGOREAN OPTIMALITY: for 0 < N, proves exact Pythagorean decomposition sse(w, c) = sse(w, wBar) + N‖wBar - c‖², unique MSE optimality of wBar over all static biases, strict superiority over zero-ablation whenever wBar ≠ 0, and exactness on constant heads",
    paper := "Foundation/Rung0_Substrate/CoherenceLLMPlugAndPlayLaws.lean (Part 1)" }

def node_rope_invertibility_clean_mask_and_nyquist_attenuation : NodeMeta :=
  { decl := ``rope_invertibility_clean_mask_and_nyquist_attenuation,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "RoPE U(1) INVERTIBILITY, CLEAN POST-QUANT ZERO-UV-LEAK & NYQUIST BLOCK-AVERAGING ATTENUATION: proves exact rope2D composition and inversion, identically-zero UV leakage under post-quantization masking, and exact Dirichlet-kernel block-averaging identity B² sin²(ω/2)‖blkMean‖² = sin²(Bω/2)‖c‖² with ω=0 preservation and 1/(B sin(ω/2))² envelope",
    paper := "Foundation/Rung0_Substrate/CoherenceLLMPlugAndPlayLaws.lean (Part 2)" }

def node_ridge_tuning_fork_optimality_and_zero_drift : NodeMeta :=
  { decl := ``ridge_tuning_fork_optimality_and_zero_drift,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "CLOSED-FORM RIDGE TUNING-FORK OPTIMALITY, MASK PRESERVATION & ZERO-DRIFT EQUILIBRIUM: for λ > 0 and any normal-equation solution (XᵀX + λI)ΔStarᵀ = XᵀR, proves exact quadratic completion & unique optimality, strict unregularized residual descent, exact ΔStar = 0 zero-drift when R = 0, and exact preservation of pruned zero input columns",
    paper := "Foundation/Rung0_Substrate/CoherenceLLMPlugAndPlayLaws.lean (Part 3)" }

def node_splitUV_ir_exactness_and_param_criterion : NodeMeta :=
  { decl := ``splitUV_ir_exactness_and_param_criterion,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SPLIT-UV ROW-PARTITION IR EXACTNESS & PARAMETER-REDUCTION CRITERION: factoring only UV rows leaves every IR row inner product identically exact (0 IR error), isolates total squared error strictly to UV rows, and reduces parameter count iff r(n_UV + D_in) < n_UV D_in",
    paper := "Foundation/Rung0_Substrate/CoherenceLLMPlugAndPlayLaws.lean (Part 4)" }

def node_topK_chordKL_nonneg_and_zero_drift : NodeMeta :=
  { decl := ``topK_chordKL_nonneg_and_zero_drift,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "TOP-K LUMPED-TAIL CHORD-KL NON-NEGATIVITY & ZERO-DRIFT EQUILIBRIUM: proves Gibbs non-negativity 0 ≤ chordKL(p, p_tail; q, q_tail) and exact zero-drift characterization chordKL = 0 iff q matches p on every top-K entry and the lumped tail",
    paper := "Foundation/Rung0_Substrate/CoherenceLLMPlugAndPlayLaws.lean (Part 5)" }

def node_coherenceLLM_plugAndPlay_nonvacuity_witness : NodeMeta :=
  { decl := ``coherenceLLM_plugAndPlay_nonvacuity_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "COHERENCE-LLM PLUG-AND-PLAY NON-VACUITY WITNESS: instantiates all 5 laws on concrete data including mean-bias sse 2 < 12, B=4 ω=π/2 Nyquist destructive cancellation, masked ridge tuning-fork repair with strict descent, Qwen3-4B Split-UV savings (1,507,328 < 2,621,440), and K=2 Chord-KL zero-drift vs positive divergence",
    paper := "Foundation/Rung0_Substrate/CoherenceLLMPlugAndPlayLaws.lean (Part 6)" }

end RegisteredNodes

end Foundation.Rung0.CoherenceLLMPlugAndPlay

#print axioms Foundation.Rung0.CoherenceLLMPlugAndPlay.meanBias_folding_pythagorean_optimality
#print axioms Foundation.Rung0.CoherenceLLMPlugAndPlay.rope_invertibility_clean_mask_and_nyquist_attenuation
#print axioms Foundation.Rung0.CoherenceLLMPlugAndPlay.ridge_tuning_fork_optimality_and_zero_drift
#print axioms Foundation.Rung0.CoherenceLLMPlugAndPlay.splitUV_ir_exactness_and_param_criterion
#print axioms Foundation.Rung0.CoherenceLLMPlugAndPlay.topK_chordKL_nonneg_and_zero_drift
#print axioms Foundation.Rung0.CoherenceLLMPlugAndPlay.coherenceLLM_plugAndPlay_nonvacuity_witness
