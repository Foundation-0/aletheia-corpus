/-
Rung 0 (substrate) — FOLDCORE TWO-TIER VIRTUAL-MEMORY GEOMETRIC LAWS (Module 22):
ZERO-BLIND-SPOT BLOCK-ALIGNED CAUSAL PARTITION,
WINDOW-ANCHORED CONTENT-FRAME RE-BASING & LENGTH-INDEPENDENT BOUNDED ROTARY SPAN,
EXACT UNIFORM-BLOCK FOLD-VS-UNFOLD CONSERVATION & BLOCK-SHIFT LOG-PARTITION DERIVATIVE,
AND TWO-TIER HOT-KV SLOT ACCOUNTING WITH B*(L/L_glob_own) ASYMPTOTIC SLOT-RATIO LAW.

Pure finite-dimensional real analysis, discrete arithmetic, and exact calculus (`root := .mathematics`,
`rung := 0`, zero substrate-spine objects; imports only `Mathlib`, `Foundation.Meta`, and Module 20's
`RingBufferRoPEKVShareLaws` to reuse `rope2D`, `rope2D_inner_product_relative_phase_invariance`, and
`denseSlots` directly). Zero `sorry`, zero warnings, standard axioms only (each theorem's axiom basis
is a subset of `[propext, Classical.choice, Quot.sound]`).

WHAT IS PROVEN (5 headline theorems with `NodeMeta` declarations for registry extraction):
1. **Part 1 — Exact Zero-Blind-Spot Block-Aligned Causal Partition (`blockAligned_causal_partition_and_hot_bounds`):**
   - For ANY block size `0 < B`, hot-window block count `0 < W_blks`, and decode position `t : ℕ`,
     defining `bHot B W_blks t := t / B + 1 - min (t / B + 1) W_blks` and
     `sHot B W_blks t := bHot B W_blks t * B`:
     (a) **Strict cold-block causality & disjointness:** `sHot ≤ t`, and every cold block
         `b < bHot` and intra-block offset `o < B` satisfies `b * B + o < sHot`;
     (b) **Exact zero-blind-spot partition of `{0, …, t}`:** every past position `j ≤ t` satisfies
         EITHER `∃! p : Fin (bHot B W_blks t) × Fin B, p.1.val * B + p.2.val = j` OR `sHot ≤ j`,
         and NEVER both;
     (c) **Bounded active hot-window size:** `1 ≤ t + 1 - sHot ∧ t + 1 - sHot ≤ W_blks * B`, and
         once full (`W_blks * B ≤ t + 1`), `(W_blks - 1) * B + 1 ≤ t + 1 - sHot`.
2. **Part 2 — Window-Anchored Content-Frame Re-Basing & Bounded Rotary Span (`window_anchored_rebasing_bounded_rope_invariance`):**
   - Anchoring the hot window after `k` unfolded blocks (`[0, k*B)`, `0 < B`, `0 < W_blks`), with
     `rebaseQ B W_blks k t := k * B + (t - sHot B W_blks t)`,
     `rebaseHot B W_blks k t j := k * B + (j - sHot B W_blks t)`, and
     `rebaseUnfold B m o := m * B + o`:
     (a) **Exact hot-window relative lag & multi-pair `rope2D` invariance:** for every `j` with
         `sHot ≤ j ≤ t`, `(rebaseQ : ℝ) - (rebaseHot j : ℝ) = (t : ℝ) - (j : ℝ)`, and multi-pair
         `rope2D` inner products (reusing Module 20's `rope2D_inner_product_relative_phase_invariance`)
         at `(rebaseQ, rebaseHot j)` equal exact `(t, j)` inner products;
     (b) **Exact intra-block spacing & strict rank-then-offset ordering:** for all `m`, `o₁ ≤ o₂`,
         `rebaseUnfold B m o₂ - rebaseUnfold B m o₁ = o₂ - o₁`; for `m₁ < m₂`, `o₁ < B`,
         `rebaseUnfold B m₁ o₁ < rebaseUnfold B m₂ o₂`; and for every `m < k`, `o < B`,
         `sHot ≤ j ≤ t`, `rebaseUnfold B m o < rebaseHot B W_blks k t j ≤ rebaseQ B W_blks k t`;
     (c) **Sequence-length-independent bounded rotary span (query, hot keys, unfolded keys):** for
         ALL `t : ℕ`, `rebaseQ B W_blks k t < (W_blks + k) * B`, every `rebaseHot j < (W_blks + k) * B`,
         and every `rebaseUnfold B m o < k * B` (`m < k, o < B`).
3. **Part 3 — Exact Uniform-Block Fold-vs-Unfold Conservation & Block-Shift Log-Partition Derivative (`monoid_fold_unfold_conservation_and_block_deriv`):**
   - (a) **Exact uniform-block conservation:** for ANY `0 < B`, ANY `M, D : ℕ`, context `(s_ctx, v_ctx)`,
         and uniform block `(s_b, v_b)`, replacing `B` identical entries `(s_b, v_b)` by a single
         mass-adjusted slot `(s_b + Real.log B, v_b)` satisfies `zUnfold = zFold` and
         `attnUnfold = attnFold`;
   - (b) **Exact block-shift log-partition derivative:** for ANY `0 < L`, logits `s : Fin L → ℝ`,
         subset `U : Finset (Fin L)`, and EVERY shift `δ : ℝ`:
         `blockShiftLSE s U 0 = Real.log (∑ j : Fin L, Real.exp (s j))`,
         `HasDerivAt (blockShiftLSE s U) (blockShiftMass s U δ) δ`, and
         `0 ≤ blockShiftMass s U δ ∧ blockShiftMass s U δ ≤ 1`.
         (Motivation only, not formalized here: applying a zero-forward-value perturbation at `δ = 0`
         leaves the log-partition unchanged while its local derivative in `δ` is `blockShiftMass s U 0`.)
4. **Part 4 — Two-Tier Hot-KV Slot Accounting & `B * (L / L_glob_own)` Asymptotic Slot Ratio (`twoTier_hot_kv_compression_ratio_and_asymptote`):**
   - Under blanket hypotheses `0 < L_glob_own`, `0 < L_loc`, `L_loc + L_glob_own ≤ L`, `0 < W_loc`,
     `0 < W_hot`, `0 < B`, and unfolded block count `k : ℕ`, defining the conservative block ceiling
     `blockCeiling B T := (T + B - 1) / B` and the total hot-GPU working-set slot formula (including
     the `k * B` unfolded working-set slots per owning global layer):
     `hotKVSlots L_loc L_glob_own W_loc W_hot k B T := L_loc * min T W_loc + L_glob_own * (min T W_hot + k * B + blockCeiling B T)`:
     (a) for every `T` with `max W_loc W_hot ≤ T`, strict sub-asymptotic slot-ratio upper bound:
         `(denseSlots L T : ℝ) / (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ) < ((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ)`;
     (b) exact ε-threshold approach from below to **`((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ)`**:
         for every `ε > 0`, there exists `T₀ : ℕ` with `max W_loc W_hot ≤ T₀` such that for all `T ≥ T₀`,
         `((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ) - ε < (denseSlots L T : ℝ) / (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ)`.
5. **Part 5 — Non-Vacuity Witness (`module22_nonvacuity_witness`):**
   - Concrete instantiation on the illustrative FoldCore parameter tuple (`L = 8, L_loc = 4, L_glob_own = 2, W_loc = 32, W_hot = 64, W_blks = 4, k = 2, B = 16`):
     verifies exact partition at `t = 85` (`bHot = 2, sHot = 32`, `j = 21` uniquely in cold block `(1, 5)`,
     `j = 50` in hot window, active hot length `54 ∈ [49, 64]`), non-identity re-basing at `t = 1_000_000, j = 999_960`
     (`rebaseQ = 80 < 96`, `rebaseHot = 40`, exact lag `80 - 40 = 40`), rank-then-offset separation including
     rank `0`, exact `B = 16` fold-unfold conservation and `δ = 0` log-partition value + derivative, and
     exact `T = 16,384` hot-KV working-set slot ratio `131,072 / 2,368 = 2,048 / 37 ∈ (55, 64)` plus an
     `ε = 1` asymptotic threshold witness approaching `64×`.

HARD BOUNDARY (do not round up):
- (i) Pure exact real-arithmetic, discrete index-algebra, and 1D calculus laws (`root := .mathematics`).
      No PyTorch autograd tape, no straight-through estimator (STE) `stopgrad` object, no discrete Top-k
      non-differentiability, no non-uniform within-block approximation error, and no empirical
      language-modeling NLL or retrieval accuracy are formalized here.
- (ii) Theorem 3(a) assumes a **uniform** block in post-RoPE scalar logit `s_b` and value `v_b` for a
       single query, single head, and single layer (content-identical tokens at different positions are
       not uniform under rotary keys; no general associativity or fold-of-folds monoid law is proved).
       Heterogeneous blocks incur a non-zero folding error outside the scope of Theorem 3(a).
- (iii) Theorem 3(b) proves only the exact value at `δ = 0` and derivative `HasDerivAt` of the scalar
        log-partition function `blockShiftLSE` in `δ`. The derivative of the softmax attention output
        with respect to `δ` is `P_U (1 - P_U)(μ_U - μ_rest)` (not `P_U`), and neither attention-output
        derivatives nor downstream cross-entropy / STE optimization dynamics are formalized here.
- (iv) Theorem 4 counts abstract integer slot formulas (`hotKVSlots` vs `denseSlots`, where the
       `L - (L_loc + L_glob_own)` non-owning layers are assumed by definition to hold zero slots,
       producing the `L / L_glob_own` factor, and `blockCeiling B T = ⌈T/B⌉` is used as a conservative
       ceiling rather than `bHot`; the inequality `bHot ≤ blockCeiling` is not proved here). Translating
       slot ratios to GPU VRAM bytes requires external head/dtype/allocator and cold-tier backing-store
       assumptions outside scope.
- (v) Theorem 2 is stated per fixed decode step `t`. Only query-to-hot-window relative lags `(t - j)`
      are preserved; query-to-unfolded lags are compressed into the local `[0, k*B)` prefix
      `(t - sHot) + (k - m)*B - o` rather than true sequence lag, and reuse/re-rotation of cached keys
      across consecutive slides when `sHot` advances by `B` is not formalized here. No mapping from
      unfolded rank `m` to an original cold block index `b < bHot` and no `k ≤ bHot` constraint are
      formalized, so Part 2(b) proves rank-then-offset ordering only. Folded summary slots carry no
      rotary position in this frame; the bounded rotary span `< (W_blks + k) * B` covers the query,
      hot keys, and unfolded keys only.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.RingBufferRoPEKVShareLaws

set_option linter.unusedVariables.analyzeTactics true

namespace Foundation.Rung0.FoldCoreVirtualMemory

open Foundation.Meta
open Foundation.Rung0.RingBufferRoPEKVShare
open scoped BigOperators

/-! ## Part 1: Exact Zero-Blind-Spot Block-Aligned Causal Partition -/

section BlockAlignedPartition

/-- Number of completed cold blocks strictly preceding the block-aligned hot window at position `t`,
    for block size `B` and hot-window block capacity `W_blks`. -/
def bHot (B W_blks t : ℕ) : ℕ :=
  t / B + 1 - min (t / B + 1) W_blks

/-- Start token index of the block-aligned hot window at position `t`: `bHot B W_blks t * B`. -/
def sHot (B W_blks t : ℕ) : ℕ :=
  bHot B W_blks t * B

/-- **Theorem 1 (Exact Zero-Blind-Spot Block-Aligned Causal Partition & Hot-Window Bounds):**
    For ANY `0 < B`, `0 < W_blks`, and decode position `t : ℕ`:
    1. Strict cold-block causality & disjointness: `sHot B W_blks t ≤ t`, and every cold block
       `b < bHot B W_blks t` and offset `o < B` satisfies `b * B + o < sHot B W_blks t`;
    2. Exact zero-blind-spot partition of `{0, …, t}`: every `j ≤ t` satisfies EITHER
       `∃! p : Fin (bHot B W_blks t) × Fin B, p.1.val * B + p.2.val = j` (iff `j < sHot`) OR
       `sHot B W_blks t ≤ j`, and NEVER both;
    3. Bounded active hot-window length: `1 ≤ t + 1 - sHot B W_blks t ≤ W_blks * B`, and once
       `W_blks * B ≤ t + 1`, `(W_blks - 1) * B + 1 ≤ t + 1 - sHot B W_blks t`. -/
theorem blockAligned_causal_partition_and_hot_bounds
    {B W_blks : ℕ} (hB : 0 < B) (hW : 0 < W_blks) (t : ℕ) :
    (sHot B W_blks t ≤ t ∧
     ∀ (b : ℕ) (o : ℕ), b < bHot B W_blks t → o < B → b * B + o < sHot B W_blks t) ∧
    (∀ j : ℕ, j ≤ t →
      ((∃! p : Fin (bHot B W_blks t) × Fin B, p.1.val * B + p.2.val = j) ∨ sHot B W_blks t ≤ j) ∧
      ¬ ((∃ p : Fin (bHot B W_blks t) × Fin B, p.1.val * B + p.2.val = j) ∧ sHot B W_blks t ≤ j)) ∧
    (1 ≤ t + 1 - sHot B W_blks t ∧
     t + 1 - sHot B W_blks t ≤ W_blks * B ∧
     (W_blks * B ≤ t + 1 → (W_blks - 1) * B + 1 ≤ t + 1 - sHot B W_blks t)) := by
  have hdiv_le : bHot B W_blks t ≤ t / B := by
    unfold bHot
    have hmin : 1 ≤ min (t / B + 1) W_blks := le_min (Nat.succ_pos _) hW
    omega
  have hsHot_le_t : sHot B W_blks t ≤ t := by
    unfold sHot
    calc bHot B W_blks t * B
        ≤ (t / B) * B := Nat.mul_le_mul_right B hdiv_le
      _ ≤ t := Nat.div_mul_le_self t B
  have hcold_lt : ∀ (b o : ℕ), b < bHot B W_blks t → o < B → b * B + o < sHot B W_blks t := by
    intro b o hb ho
    unfold sHot
    have hb1 : b + 1 ≤ bHot B W_blks t := hb
    have hmul : (b + 1) * B ≤ bHot B W_blks t * B := Nat.mul_le_mul_right B hb1
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hpart : ∀ j : ℕ, j ≤ t →
      ((∃! p : Fin (bHot B W_blks t) × Fin B, p.1.val * B + p.2.val = j) ∨ sHot B W_blks t ≤ j) ∧
      ¬ ((∃ p : Fin (bHot B W_blks t) × Fin B, p.1.val * B + p.2.val = j) ∧ sHot B W_blks t ≤ j) := by
    intro j _
    constructor
    · by_cases hj : j < sHot B W_blks t
      · left
        have hjb : j / B < bHot B W_blks t := by
          unfold sHot at hj
          exact (Nat.div_lt_iff_lt_mul hB).mpr hj
        refine ⟨(⟨j / B, hjb⟩, ⟨j % B, Nat.mod_lt j hB⟩), ?_, ?_⟩
        · dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
        · intro p hp
          have hq : p.1.val = j / B := by
            have h1 : (p.1.val * B + p.2.val) / B = j / B := congrArg (· / B) hp
            rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt p.2.isLt, add_zero] at h1
            exact h1
          have hr : p.2.val = j % B := by
            have h2 : (p.1.val * B + p.2.val) % B = j % B := congrArg (· % B) hp
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt] at h2
            exact h2
          exact Prod.ext (Fin.ext hq) (Fin.ext hr)
      · right; omega
    · rintro ⟨⟨p, hp⟩, hge⟩
      have hlt := hcold_lt p.1.val p.2.val p.1.isLt p.2.isLt
      omega
  have hspan_le : t + 1 - sHot B W_blks t ≤ W_blks * B := by
    have hq_sub : t / B + 1 - bHot B W_blks t ≤ W_blks := by
      unfold bHot; omega
    have ht_lt : t < (t / B + 1) * B := by
      have hdm := Nat.div_add_mod t B
      have hml := Nat.mod_lt t hB
      rw [Nat.add_mul, one_mul]
      have hcomm : B * (t / B) = (t / B) * B := Nat.mul_comm _ _
      omega
    have hsub_mul : (t / B + 1) * B - bHot B W_blks t * B ≤ W_blks * B := by
      rw [← Nat.sub_mul]
      exact Nat.mul_le_mul_right B hq_sub
    unfold sHot
    omega
  have hfull_ge : W_blks * B ≤ t + 1 → (W_blks - 1) * B + 1 ≤ t + 1 - sHot B W_blks t := by
    intro hfull
    by_cases hdiv : t / B + 1 ≤ W_blks
    · have hb0 : bHot B W_blks t = 0 := by unfold bHot; omega
      have hs0 : sHot B W_blks t = 0 := by unfold sHot; rw [hb0, zero_mul]
      rw [hs0, Nat.sub_zero]
      have hle : (W_blks - 1) * B + 1 ≤ W_blks * B := by
        have h1 : (W_blks - 1) * B + B = W_blks * B := by
          have := Nat.sub_add_cancel hW
          calc (W_blks - 1) * B + B = (W_blks - 1 + 1) * B := by rw [Nat.add_mul, one_mul]
            _ = W_blks * B := by rw [this]
        omega
      omega
    · have hb_eq : bHot B W_blks t = t / B + 1 - W_blks := by unfold bHot; omega
      have hmul_le : (t / B) * B ≤ t := Nat.div_mul_le_self t B
      have hb_mul_le : bHot B W_blks t * B ≤ (t / B) * B := Nat.mul_le_mul_right B hdiv_le
      have hgap : (W_blks - 1) * B = (t / B) * B - bHot B W_blks t * B := by
        rw [← Nat.sub_mul, hb_eq]
        congr 1; omega
      unfold sHot
      omega
  exact ⟨⟨hsHot_le_t, hcold_lt⟩, hpart, ⟨by omega, hspan_le, hfull_ge⟩⟩

end BlockAlignedPartition

/-! ## Part 2: Window-Anchored Content-Frame Re-Basing & Bounded Rotary Span -/

section WindowAnchoredRebasing

/-- Re-based rotary query position when `k` unfolded blocks occupy `[0, k*B)` ahead of the hot window. -/
def rebaseQ (B W_blks k t : ℕ) : ℕ :=
  k * B + (t - sHot B W_blks t)

/-- Re-based rotary key position for a hot-window token `j ∈ [sHot B W_blks t, t]`. -/
def rebaseHot (B W_blks k t j : ℕ) : ℕ :=
  k * B + (j - sHot B W_blks t)

/-- Re-based rotary key position for unfolded block rank `m` and intra-block offset `o`. -/
def rebaseUnfold (B m o : ℕ) : ℕ :=
  m * B + o

/-- **Theorem 2 (Window-Anchored Content-Frame Re-Basing & Sequence-Length-Independent Rotary Span):**
    For ANY `0 < B`, `0 < W_blks`, `k : ℕ`, and ANY decode step `t : ℕ`:
    1. **Exact hot-window relative lag & RoPE invariance:** for every `j` with `sHot B W_blks t ≤ j ≤ t`,
       `(rebaseQ B W_blks k t : ℝ) - (rebaseHot B W_blks k t j : ℝ) = (t : ℝ) - (j : ℝ)`, and
       multi-pair `rope2D` inner products at `(rebaseQ, rebaseHot j)` equal exact `(t, j)` inner products;
    2. **Exact intra-block spacing & strict rank-then-offset ordering:**
       (a) for all `m`, `o₁ ≤ o₂`, `rebaseUnfold B m o₂ - rebaseUnfold B m o₁ = o₂ - o₁`;
       (b) for all `m₁ < m₂`, `o₁ < B`, `o₂`, `rebaseUnfold B m₁ o₁ < rebaseUnfold B m₂ o₂`;
       (c) for EVERY `m < k`, `o < B`, and `sHot B W_blks t ≤ j ≤ t` (including rank `0` and `k = 1`),
           `rebaseUnfold B m o < rebaseHot B W_blks k t j ∧ rebaseHot B W_blks k t j ≤ rebaseQ B W_blks k t`;
    3. **Length-independent bounded rotary span (query, hot keys, unfolded keys):** for ALL `t : ℕ`,
       `rebaseQ B W_blks k t < (W_blks + k) * B`, every `rebaseHot j < (W_blks + k) * B`, and
       every `rebaseUnfold B m o < k * B` (`m < k, o < B`). -/
theorem window_anchored_rebasing_bounded_rope_invariance
    {B W_blks : ℕ} (hB : 0 < B) (hW : 0 < W_blks) (k t : ℕ) :
    (∀ j : ℕ, sHot B W_blks t ≤ j → j ≤ t →
      (rebaseQ B W_blks k t : ℝ) - (rebaseHot B W_blks k t j : ℝ) = (t : ℝ) - (j : ℝ) ∧
      ∀ {P : ℕ} (ω : Fin P → ℝ) (q kv : Fin P → (Fin 2 → ℝ)),
        ∑ p : Fin P, dotProduct (rope2D ((rebaseQ B W_blks k t : ℝ) * ω p) (q p))
          (rope2D ((rebaseHot B W_blks k t j : ℝ) * ω p) (kv p)) =
        ∑ p : Fin P, dotProduct (rope2D ((t : ℝ) * ω p) (q p))
          (rope2D ((j : ℝ) * ω p) (kv p))) ∧
    ((∀ (m o₁ o₂ : ℕ), o₁ ≤ o₂ → rebaseUnfold B m o₂ - rebaseUnfold B m o₁ = o₂ - o₁) ∧
     (∀ (m₁ m₂ o₁ o₂ : ℕ), m₁ < m₂ → o₁ < B → rebaseUnfold B m₁ o₁ < rebaseUnfold B m₂ o₂) ∧
     (∀ (m o j : ℕ), m < k → o < B → sHot B W_blks t ≤ j → j ≤ t →
       rebaseUnfold B m o < rebaseHot B W_blks k t j ∧
       rebaseHot B W_blks k t j ≤ rebaseQ B W_blks k t)) ∧
    (rebaseQ B W_blks k t < (W_blks + k) * B ∧
     (∀ j : ℕ, sHot B W_blks t ≤ j → j ≤ t → rebaseHot B W_blks k t j < (W_blks + k) * B) ∧
     (∀ (m o : ℕ), m < k → o < B → rebaseUnfold B m o < k * B)) := by
  have h1 := blockAligned_causal_partition_and_hot_bounds hB hW t
  have hlag : ∀ j : ℕ, sHot B W_blks t ≤ j → j ≤ t →
      (rebaseQ B W_blks k t : ℝ) - (rebaseHot B W_blks k t j : ℝ) = (t : ℝ) - (j : ℝ) := by
    intro j hjs hjt
    unfold rebaseQ rebaseHot
    have h1n : j - sHot B W_blks t ≤ t - sHot B W_blks t := Nat.sub_le_sub_right hjt _
    have hnat : (k * B + (t - sHot B W_blks t)) - (k * B + (j - sHot B W_blks t)) = t - j := by
      omega
    have hle_tot : k * B + (j - sHot B W_blks t) ≤ k * B + (t - sHot B W_blks t) := by omega
    have hcast : ((k * B + (t - sHot B W_blks t) : ℕ) : ℝ) -
        ((k * B + (j - sHot B W_blks t) : ℕ) : ℝ) = ((t - j : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hle_tot, hnat]
    rw [hcast, Nat.cast_sub hjt]
  have hrope : ∀ j : ℕ, sHot B W_blks t ≤ j → j ≤ t →
      ∀ {P : ℕ} (ω : Fin P → ℝ) (q kv : Fin P → (Fin 2 → ℝ)),
        ∑ p : Fin P, dotProduct (rope2D ((rebaseQ B W_blks k t : ℝ) * ω p) (q p))
          (rope2D ((rebaseHot B W_blks k t j : ℝ) * ω p) (kv p)) =
        ∑ p : Fin P, dotProduct (rope2D ((t : ℝ) * ω p) (q p))
          (rope2D ((j : ℝ) * ω p) (kv p)) := by
    intro j hjs hjt P ω q kv
    rw [rope2D_inner_product_relative_phase_invariance.2.2 ω (rebaseQ B W_blks k t : ℝ)
        (rebaseHot B W_blks k t j : ℝ) q kv,
        rope2D_inner_product_relative_phase_invariance.2.2 ω (t : ℝ) (j : ℝ) q kv,
        hlag j hjs hjt]
  have hQ_lt : rebaseQ B W_blks k t < (W_blks + k) * B := by
    unfold rebaseQ
    have : sHot B W_blks t ≤ t := h1.1.1
    have : t + 1 - sHot B W_blks t ≤ W_blks * B := h1.2.2.2.1
    rw [Nat.add_mul]
    omega
  have hunfold_lt : ∀ (m o : ℕ), m < k → o < B → rebaseUnfold B m o < k * B := by
    intro m o hm ho
    unfold rebaseUnfold
    have hmul : (m + 1) * B ≤ k * B := Nat.mul_le_mul_right B hm
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hrank_lt : ∀ (m₁ m₂ o₁ o₂ : ℕ), m₁ < m₂ → o₁ < B → rebaseUnfold B m₁ o₁ < rebaseUnfold B m₂ o₂ := by
    intro m₁ m₂ o₁ o₂ hm₁₂ ho₁
    unfold rebaseUnfold
    have hmul : (m₁ + 1) * B ≤ m₂ * B := Nat.mul_le_mul_right B hm₁₂
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hunfold_hot : ∀ (m o j : ℕ), m < k → o < B → sHot B W_blks t ≤ j → j ≤ t →
      rebaseUnfold B m o < rebaseHot B W_blks k t j ∧
      rebaseHot B W_blks k t j ≤ rebaseQ B W_blks k t := by
    intro m o j hm ho hjs hjt
    have hu := hunfold_lt m o hm ho
    unfold rebaseHot rebaseQ
    exact ⟨by omega, by omega⟩
  refine ⟨fun j hjs hjt => ⟨hlag j hjs hjt, fun ω q kv => hrope j hjs hjt ω q kv⟩,
      ⟨fun m o₁ o₂ ho => by unfold rebaseUnfold; omega, hrank_lt, hunfold_hot⟩,
      ⟨hQ_lt, fun j hjs hjt => by unfold rebaseHot rebaseQ at *; omega, hunfold_lt⟩⟩

end WindowAnchoredRebasing

/-! ## Part 3: Exact Uniform-Block Fold-vs-Unfold Conservation & Block-Shift Log-Partition Derivative -/

section MonoidFoldConservation

/-- Exact softmax denominator combining `M` arbitrary context logits `s_ctx` with `B` uniform
    unfolded tokens all having logit `s_b`. -/
noncomputable def zUnfold {M : ℕ} (s_ctx : Fin M → ℝ) (B : ℕ) (s_b : ℝ) : ℝ :=
  (∑ i : Fin M, Real.exp (s_ctx i)) + ∑ _ : Fin B, Real.exp s_b

/-- Exact softmax output vector combining `M` arbitrary context entries `(s_ctx, v_ctx)` with `B`
    uniform unfolded tokens `(s_b, v_b)`. -/
noncomputable def attnUnfold {M D : ℕ} (s_ctx : Fin M → ℝ) (v_ctx : Fin M → (Fin D → ℝ))
    (B : ℕ) (s_b : ℝ) (v_b : Fin D → ℝ) : Fin D → ℝ :=
  fun d =>
    ((∑ i : Fin M, Real.exp (s_ctx i) * v_ctx i d) + ∑ _ : Fin B, Real.exp s_b * v_b d) /
    zUnfold s_ctx B s_b

/-- Exact softmax denominator combining `M` arbitrary context logits `s_ctx` with ONE folded
    summary slot having mass-adjusted logit `s_b + Real.log B`. -/
noncomputable def zFold {M : ℕ} (s_ctx : Fin M → ℝ) (B : ℕ) (s_b : ℝ) : ℝ :=
  (∑ i : Fin M, Real.exp (s_ctx i)) + Real.exp (s_b + Real.log (B : ℝ))

/-- Exact softmax output vector combining `M` arbitrary context entries `(s_ctx, v_ctx)` with ONE
    folded summary slot `(s_b + Real.log B, v_b)`. -/
noncomputable def attnFold {M D : ℕ} (s_ctx : Fin M → ℝ) (v_ctx : Fin M → (Fin D → ℝ))
    (B : ℕ) (s_b : ℝ) (v_b : Fin D → ℝ) : Fin D → ℝ :=
  fun d =>
    ((∑ i : Fin M, Real.exp (s_ctx i) * v_ctx i d) + Real.exp (s_b + Real.log (B : ℝ)) * v_b d) /
    zFold s_ctx B s_b

/-- Log-sum-exp partition function as a function of uniform shift `δ : ℝ` applied to subset `U`. -/
noncomputable def blockShiftLSE {L : ℕ} (s : Fin L → ℝ) (U : Finset (Fin L)) (δ : ℝ) : ℝ :=
  Real.log (∑ j : Fin L, Real.exp (s j + if j ∈ U then δ else 0))

/-- Normalized total softmax probability mass carried by subset `U` at uniform shift `δ : ℝ`. -/
noncomputable def blockShiftMass {L : ℕ} (s : Fin L → ℝ) (U : Finset (Fin L)) (δ : ℝ) : ℝ :=
  (∑ j : Fin L, if j ∈ U then Real.exp (s j + δ) else 0) /
  (∑ j : Fin L, Real.exp (s j + if j ∈ U then δ else 0))

/-- **Theorem 3 (Exact Uniform-Block Fold-vs-Unfold Conservation & Block-Shift Log-Partition Derivative):**
    1. **Exact Uniform-Block Conservation:** for ANY `0 < B`, ANY `M, D : ℕ`, context `(s_ctx, v_ctx)`,
       and uniform block `(s_b, v_b)`:
       `zUnfold s_ctx B s_b = zFold s_ctx B s_b` AND
       `attnUnfold s_ctx v_ctx B s_b v_b = attnFold s_ctx v_ctx B s_b v_b`;
    2. **Exact Block-Shift Log-Partition Value & Derivative:** for ANY `0 < L`, logits `s : Fin L → ℝ`,
       subset `U : Finset (Fin L)`, and EVERY shift `δ : ℝ`:
       `blockShiftLSE s U 0 = Real.log (∑ j : Fin L, Real.exp (s j))`,
       `HasDerivAt (blockShiftLSE s U) (blockShiftMass s U δ) δ`, and
       `0 ≤ blockShiftMass s U δ ∧ blockShiftMass s U δ ≤ 1`.
       (Motivation only, not formalized here: zero-forward-value perturbation at `δ = 0`.) -/
theorem monoid_fold_unfold_conservation_and_block_deriv :
    (∀ {M D B : ℕ}, 0 < B → ∀ (s_ctx : Fin M → ℝ) (v_ctx : Fin M → (Fin D → ℝ))
      (s_b : ℝ) (v_b : Fin D → ℝ),
      zUnfold s_ctx B s_b = zFold s_ctx B s_b ∧
      attnUnfold s_ctx v_ctx B s_b v_b = attnFold s_ctx v_ctx B s_b v_b) ∧
    (∀ {L : ℕ}, 0 < L → ∀ (s : Fin L → ℝ) (U : Finset (Fin L)) (δ : ℝ),
      blockShiftLSE s U 0 = Real.log (∑ j : Fin L, Real.exp (s j)) ∧
      HasDerivAt (blockShiftLSE s U) (blockShiftMass s U δ) δ ∧
      0 ≤ blockShiftMass s U δ ∧ blockShiftMass s U δ ≤ 1) := by
  refine ⟨?_, ?_⟩
  · intro M D B hB s_ctx v_ctx s_b v_b
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hexp_log : Real.exp (s_b + Real.log (B : ℝ)) = (B : ℝ) * Real.exp s_b := by
      rw [Real.exp_add, Real.exp_log hB_pos, mul_comm]
    have hsum_e : ∑ _ : Fin B, Real.exp s_b = Real.exp (s_b + Real.log (B : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_log]
    have hz : zUnfold s_ctx B s_b = zFold s_ctx B s_b := by
      unfold zUnfold zFold; rw [hsum_e]
    refine ⟨hz, ?_⟩
    ext d
    unfold attnUnfold attnFold
    rw [hz]
    have hsum_v : ∑ _ : Fin B, Real.exp s_b * v_b d = Real.exp (s_b + Real.log (B : ℝ)) * v_b d := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_log, mul_assoc]
    rw [hsum_v]
  · intro L hL s U δ
    have hzero : blockShiftLSE s U 0 = Real.log (∑ j : Fin L, Real.exp (s j)) := by
      unfold blockShiftLSE
      simp
    let f : Fin L → ℝ → ℝ := fun j x => Real.exp (s j + if j ∈ U then x else 0)
    let f' : Fin L → ℝ := fun j => if j ∈ U then Real.exp (s j + δ) else 0
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin L)), HasDerivAt (f j) (f' j) δ := by
      intro j _
      by_cases hj : j ∈ U
      · have harg : HasDerivAt (fun x => s j + x) 1 δ :=
          (hasDerivAt_id δ).const_add (s j)
        have hcomp : HasDerivAt (fun x => Real.exp (s j + x)) (Real.exp (s j + δ) * 1) δ :=
          harg.exp
        simpa only [f, f', hj, ↓reduceIte, mul_one] using hcomp
      · have hconst : HasDerivAt (fun _ : ℝ => Real.exp (s j + 0)) 0 δ :=
          hasDerivAt_const δ _
        simpa only [f, f', hj, ↓reduceIte] using hconst
    have hsum_deriv : HasDerivAt (fun x => ∑ j : Fin L, f j x) (∑ j : Fin L, f' j) δ :=
      HasDerivAt.fun_sum hterm
    have hZ_pos : 0 < ∑ j : Fin L, f j δ := by
      refine Finset.sum_pos (fun j _ => Real.exp_pos _) ?_
      exact ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    have hlse : HasDerivAt (blockShiftLSE s U) (blockShiftMass s U δ) δ := by
      unfold blockShiftLSE blockShiftMass
      exact hsum_deriv.log (ne_of_gt hZ_pos)
    have hnum_nonneg : 0 ≤ ∑ j : Fin L, if j ∈ U then Real.exp (s j + δ) else 0 := by
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact le_of_lt (Real.exp_pos _)
      · exact le_refl 0
    have hnum_le_den : (∑ j : Fin L, if j ∈ U then Real.exp (s j + δ) else 0) ≤
        (∑ j : Fin L, Real.exp (s j + if j ∈ U then δ else 0)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_refl _
      · exact le_of_lt (Real.exp_pos _)
    refine ⟨hzero, hlse, div_nonneg hnum_nonneg (le_of_lt hZ_pos), (div_le_one hZ_pos).mpr hnum_le_den⟩

end MonoidFoldConservation

/-! ## Part 4: Two-Tier Hot-KV Working-Set Slot Accounting & `B * (L / L_glob_own)` Asymptote -/

section TwoTierHotKVAccounting

/-- Conservative ceiling count of blocks of size `B` covering length `T`: `(T + B - 1) / B`
    (upper bound on the completed cold block count `bHot`). -/
def blockCeiling (B T : ℕ) : ℕ := (T + B - 1) / B

/-- Two-tier hot-GPU KV-cache working-set slot formula: `L_loc` local ring buffers of width
    `min T W_loc` plus `L_glob_own` global carrier layers holding `min T W_hot` exact hot tokens,
    `k * B` unfolded working-set exact tokens, and `blockCeiling B T` folded summary slots
    (the remaining `L - (L_loc + L_glob_own)` non-owning layers hold zero slots by definition). -/
def hotKVSlots (L_loc L_glob_own W_loc W_hot k B T : ℕ) : ℕ :=
  L_loc * min T W_loc + L_glob_own * (min T W_hot + k * B + blockCeiling B T)

lemma blockCeiling_bounds {B T : ℕ} (hB : 0 < B) :
    (T : ℝ) / (B : ℝ) ≤ (blockCeiling B T : ℝ) ∧
    (blockCeiling B T : ℝ) ≤ (T : ℝ) / (B : ℝ) + 1 := by
  have hB_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  unfold blockCeiling
  have h1 : T ≤ ((T + B - 1) / B) * B := by
    have hdm := Nat.div_add_mod (T + B - 1) B
    have hml := Nat.mod_lt (T + B - 1) hB
    have hcomm : B * ((T + B - 1) / B) = ((T + B - 1) / B) * B := Nat.mul_comm _ _
    omega
  have h2 : ((T + B - 1) / B) * B ≤ T + B := by
    have hle := Nat.div_mul_le_self (T + B - 1) B
    omega
  constructor
  · rw [div_le_iff₀ hB_r]; exact_mod_cast h1
  · have hdiv : (((T + B - 1) / B : ℕ) : ℝ) ≤ ((T : ℝ) + (B : ℝ)) / (B : ℝ) := by
      rw [le_div_iff₀ hB_r]; exact_mod_cast h2
    have hadd : ((T : ℝ) + (B : ℝ)) / (B : ℝ) = (T : ℝ) / (B : ℝ) + 1 := by
      rw [add_div, div_self (ne_of_gt hB_r)]
    linarith

/-- **Theorem 4 (Two-Tier Hot-KV Working-Set Slot Ratio & `B * (L / L_glob_own)` Asymptote):**
    Under blanket hypotheses `0 < L_glob_own`, `0 < L_loc`, `L_loc + L_glob_own ≤ L`,
    `0 < W_loc`, `0 < W_hot`, `0 < B`, and any unfolded block count `k : ℕ`:
    1. Strict sub-asymptotic slot-ratio upper bound for every `max W_loc W_hot ≤ T`:
       `(denseSlots L T : ℝ) / (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ) < ((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ)`;
    2. Exact ε-threshold approach from below to **`((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ)`**:
       for every `ε > 0`, there exists `T₀ : ℕ` with `max W_loc W_hot ≤ T₀` such that for all `T ≥ T₀`,
       `((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ) - ε < (denseSlots L T : ℝ) / (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ)`. -/
theorem twoTier_hot_kv_compression_ratio_and_asymptote
    (L L_loc L_glob_own W_loc W_hot k B : ℕ)
    (hG : 0 < L_glob_own) (hLoc : 0 < L_loc) (hsum : L_loc + L_glob_own ≤ L)
    (hWloc : 0 < W_loc) (hWhot : 0 < W_hot) (hB : 0 < B) :
    (∀ T : ℕ, max W_loc W_hot ≤ T →
      (denseSlots L T : ℝ) / (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ) <
        ((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, max W_loc W_hot ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      ((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ) - ε <
        (denseSlots L T : ℝ) / (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ)) := by
  have hL_pos : 0 < L := by omega
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hG_r : (0 : ℝ) < (L_glob_own : ℝ) := Nat.cast_pos.mpr hG
  have hLoc_r : (0 : ℝ) < (L_loc : ℝ) := Nat.cast_pos.mpr hLoc
  have hWloc_r : (0 : ℝ) < (W_loc : ℝ) := Nat.cast_pos.mpr hWloc
  have hWhot_r : (0 : ℝ) < (W_hot : ℝ) := Nat.cast_pos.mpr hWhot
  have hB_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let C_const : ℝ := (L_loc : ℝ) * (W_loc : ℝ) + (L_glob_own : ℝ) * ((W_hot : ℝ) + (k : ℝ) * (B : ℝ) + 1)
  have hC_pos : 0 < C_const := by dsimp only [C_const]; positivity
  have hhot_eq : ∀ T : ℕ, max W_loc W_hot ≤ T →
      hotKVSlots L_loc L_glob_own W_loc W_hot k B T =
        L_loc * W_loc + L_glob_own * (W_hot + k * B + blockCeiling B T) := by
    intro T hT
    unfold hotKVSlots
    rw [Nat.min_eq_right (le_trans (le_max_left _ _) hT),
        Nat.min_eq_right (le_trans (le_max_right _ _) hT)]
  have hhot_pos : ∀ T : ℕ, max W_loc W_hot ≤ T →
      (0 : ℝ) < (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ) := by
    intro T hT
    rw [hhot_eq T hT]; push_cast; positivity
  refine ⟨?_, ?_⟩
  · intro T hT
    have hcb_lo := (blockCeiling_bounds (T := T) hB).1
    have hkb_nonneg : (0 : ℝ) ≤ (L_glob_own : ℝ) * ((k : ℝ) * (B : ℝ)) := by positivity
    have hhot_gt : (L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ)) <
        (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ) := by
      rw [hhot_eq T hT]; push_cast
      nlinarith [mul_pos hLoc_r hWloc_r, mul_pos hG_r hWhot_r, hkb_nonneg]
    rw [div_lt_div_iff₀ (hhot_pos T hT) hG_r]
    unfold denseSlots; push_cast
    have hmul : (L : ℝ) * (T : ℝ) * (L_glob_own : ℝ) =
        ((L : ℝ) * (B : ℝ)) * ((L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ))) := by
      field_simp [ne_of_gt hB_r]
    rw [hmul]
    exact mul_lt_mul_of_pos_left hhot_gt (mul_pos hL_r hB_r)
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (((L : ℝ) * (B : ℝ) ^ 2 * C_const) / ((L_glob_own : ℝ) ^ 2 * ε))
    refine ⟨max (max W_loc W_hot) (N + 1), le_max_left _ _, ?_⟩
    intro T hT
    have hTmax : max W_loc W_hot ≤ T := le_trans (le_max_left _ _) hT
    have hNT : N < T := lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_right _ _) hT)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by
      have : 0 < T := lt_of_lt_of_le hWloc (le_trans (le_max_left _ _) hTmax)
      exact Nat.cast_pos.mpr this
    have hT_gt : ((L : ℝ) * (B : ℝ) ^ 2 * C_const) / ((L_glob_own : ℝ) ^ 2 * ε) < (T : ℝ) :=
      lt_trans hN (Nat.cast_lt.mpr hNT)
    have hden_pos : 0 < (L_glob_own : ℝ) ^ 2 * ε := by positivity
    have hmulT : (L : ℝ) * (B : ℝ) ^ 2 * C_const < (T : ℝ) * ((L_glob_own : ℝ) ^ 2 * ε) :=
      (div_lt_iff₀ hden_pos).mp hT_gt
    have hcb_hi := (blockCeiling_bounds (T := T) hB).2
    have hhot_le : (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ) ≤
        C_const + (L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ)) := by
      rw [hhot_eq T hTmax]; push_cast; dsimp only [C_const]; nlinarith
    have hU_pos : 0 < C_const + (L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ)) := by positivity
    have hmono : (denseSlots L T : ℝ) / (C_const + (L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ))) ≤
        (denseSlots L T : ℝ) / (hotKVSlots L_loc L_glob_own W_loc W_hot k B T : ℝ) :=
      div_le_div_of_nonneg_left (by unfold denseSlots; push_cast; positivity) (hhot_pos T hTmax) hhot_le
    have hgap : ((L : ℝ) * (B : ℝ)) / (L_glob_own : ℝ) -
        (denseSlots L T : ℝ) / (C_const + (L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ))) =
        ((L : ℝ) * (B : ℝ) * C_const) / ((L_glob_own : ℝ) * (C_const + (L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ)))) := by
      unfold denseSlots; push_cast
      field_simp [ne_of_gt hG_r, ne_of_gt hB_r, ne_of_gt hU_pos]
      ring
    have hgap_lt : ((L : ℝ) * (B : ℝ) * C_const) /
        ((L_glob_own : ℝ) * (C_const + (L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ)))) < ε := by
      rw [div_lt_iff₀ (mul_pos hG_r hU_pos)]
      have hterm1 : ((L : ℝ) * (B : ℝ) * C_const) <
          (L_glob_own : ℝ) * ((L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ))) * ε := by
        have hrew : (L_glob_own : ℝ) * ((L_glob_own : ℝ) * ((T : ℝ) / (B : ℝ))) * ε =
            ((T : ℝ) * ((L_glob_own : ℝ) ^ 2 * ε)) / (B : ℝ) := by ring
        rw [hrew, lt_div_iff₀ hB_r]
        nlinarith [hmulT]
      nlinarith [mul_pos hG_r (mul_pos hC_pos hε)]
    linarith

end TwoTierHotKVAccounting

/-! ## Part 5: Non-Vacuity Witness (Illustrative FoldCore Tuple: `L=8, L_loc=4, L_glob_own=2, W_loc=32, W_hot=64, W_blks=4, k=2, B=16`) -/

section NonVacuityWitness

/-- **Theorem 5 (Module 22 Non-Vacuity Witness — Instantiating Theorems 1–4 on an Illustrative FoldCore Tuple):**
    Concrete instantiation on `L = 8, L_loc = 4, L_glob_own = 2, W_loc = 32, W_hot = 64, W_blks = 4, k = 2, B = 16`:
    1. Exact partition at `t = 85` (Theorem 1): `bHot 16 4 85 = 2`, `sHot 16 4 85 = 32`,
       cold token `j = 21` uniquely mapped to `(1, 5)`, hot token `j = 50 ≥ 32`, active hot length `54 ∈ [49, 64]`;
    2. Strictly non-identity re-basing & bounded rotary span (Theorem 2): at `t = 1_000_000, j = 999_960`,
       `rebaseQ 16 4 2 1_000_000 = 80 < 96`, `rebaseHot 16 4 2 1_000_000 999_960 = 40`, exact hot-window
       lag `80 - 40 = 1_000_000 - 999_960`, plus rank-then-offset ordering including rank `0`;
    3. Exact uniform-block conservation at `B = 16` + exact `δ = 0` log-partition value & `HasDerivAt` (Theorem 3);
    4. Exact two-tier hot-KV working-set slot ratio at `T = 16,384` (Theorem 4, including `k * B = 32`
       unfolded working-set slots per owning global layer): `denseSlots 8 16384 = 131,072`,
       `hotKVSlots 4 2 32 64 2 16 16384 = 2,368`, exact slot ratio `2,048 / 37 ∈ (55, 64)`, plus an
       `ε = 1` asymptotic witness approaching `64×`. -/
theorem module22_nonvacuity_witness :
    -- (1) Exact block-aligned partition at B = 16, W_blks = 4, t = 85 (Theorem 1)
    (bHot 16 4 85 = 2 ∧
     sHot 16 4 85 = 32 ∧
     (∃! p : Fin (bHot 16 4 85) × Fin 16, p.1.val * 16 + p.2.val = 21) ∧
     sHot 16 4 85 ≤ 50 ∧
     49 ≤ 85 + 1 - sHot 16 4 85 ∧ 85 + 1 - sHot 16 4 85 ≤ 64) ∧
    -- (2) Non-identity re-basing & bounded rotary span < 96 at t = 1_000_000, j = 999_960 (Theorem 2)
    (rebaseQ 16 4 2 1000000 = 80 ∧
     rebaseHot 16 4 2 1000000 999960 = 40 ∧
     rebaseQ 16 4 2 1000000 < 96 ∧
     (rebaseQ 16 4 2 1000000 : ℝ) - (rebaseHot 16 4 2 1000000 999960 : ℝ) = (1000000 : ℝ) - (999960 : ℝ) ∧
     rebaseUnfold 16 0 15 < rebaseUnfold 16 1 0 ∧
     rebaseUnfold 16 0 0 < rebaseHot 16 4 2 1000000 999960 ∧
     rebaseUnfold 16 1 15 < rebaseHot 16 4 2 1000000 999960) ∧
    -- (3) Exact uniform-block conservation at B = 16 + exact δ = 0 LSE value & HasDerivAt (Theorem 3)
    ((∀ (s_ctx : Fin 4 → ℝ) (v_ctx : Fin 4 → (Fin 2 → ℝ)) (s_b : ℝ) (v_b : Fin 2 → ℝ),
        attnUnfold s_ctx v_ctx 16 s_b v_b = attnFold s_ctx v_ctx 16 s_b v_b) ∧
     (∀ (s : Fin 4 → ℝ) (U : Finset (Fin 4)),
        blockShiftLSE s U 0 = Real.log (∑ j : Fin 4, Real.exp (s j)) ∧
        HasDerivAt (blockShiftLSE s U) (blockShiftMass s U 0) 0)) ∧
    -- (4) Exact two-tier hot-KV working-set slot ratio at T = 16,384: 2048/37 ∈ (55, 64) + ε = 1 asymptote (Theorem 4)
    (denseSlots 8 16384 = 131072 ∧
     hotKVSlots 4 2 32 64 2 16 16384 = 2368 ∧
     (denseSlots 8 16384 : ℝ) / (hotKVSlots 4 2 32 64 2 16 16384 : ℝ) = (2048 : ℝ) / 37 ∧
     (55 : ℝ) < (denseSlots 8 16384 : ℝ) / (hotKVSlots 4 2 32 64 2 16 16384 : ℝ) ∧
     (denseSlots 8 16384 : ℝ) / (hotKVSlots 4 2 32 64 2 16 16384 : ℝ) < 64 ∧
     (∃ T₀ : ℕ, 64 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
       (64 : ℝ) - 1 < (denseSlots 8 T : ℝ) / (hotKVSlots 4 2 32 64 2 16 T : ℝ))) := by
  have h1 := blockAligned_causal_partition_and_hot_bounds (B := 16) (W_blks := 4)
    (by omega) (by omega) 85
  have h2_big := window_anchored_rebasing_bounded_rope_invariance (B := 16) (W_blks := 4)
    (by omega) (by omega) 2 1000000
  have h4 := twoTier_hot_kv_compression_ratio_and_asymptote 8 4 2 32 64 2 16
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : bHot 16 4 85 = 2 := by unfold bHot; decide
    have hs : sHot 16 4 85 = 32 := by unfold sHot; rw [hb]
    have h21 := (h1.2.1 21 (by omega)).1
    have h21u : ∃! p : Fin (bHot 16 4 85) × Fin 16, p.1.val * 16 + p.2.val = 21 := by
      rcases h21 with hu | hge
      · exact hu
      · omega
    exact ⟨hb, hs, h21u, by omega, by omega, by omega⟩
  · have hs_big : sHot 16 4 1000000 = 999952 := by unfold sHot bHot; decide
    have hq_big : rebaseQ 16 4 2 1000000 = 80 := by unfold rebaseQ; rw [hs_big]
    have hh_big : rebaseHot 16 4 2 1000000 999960 = 40 := by unfold rebaseHot; rw [hs_big]
    have hord_rank := h2_big.2.1.2.1 0 1 15 0 (by omega) (by omega)
    have hord_r0 := (h2_big.2.1.2.2 0 0 999960 (by omega) (by omega) (by omega) (by omega)).1
    have hord_r1 := (h2_big.2.1.2.2 1 15 999960 (by omega) (by omega) (by omega) (by omega)).1
    exact ⟨hq_big, hh_big, by have h := h2_big.2.2.1; omega,
           (h2_big.1 999960 (by omega) (by omega)).1,
           hord_rank, hord_r0, hord_r1⟩
  · exact ⟨fun s_ctx v_ctx s_b v_b =>
             (monoid_fold_unfold_conservation_and_block_deriv.1 (by omega) s_ctx v_ctx s_b v_b).2,
           fun s U =>
             let h := monoid_fold_unfold_conservation_and_block_deriv.2 (by omega) s U 0
             ⟨h.1, h.2.1⟩⟩
  · have hd : denseSlots 8 16384 = 131072 := by unfold denseSlots; decide
    have hh : hotKVSlots 4 2 32 64 2 16 16384 = 2368 := by unfold hotKVSlots blockCeiling; decide
    have hr : (denseSlots 8 16384 : ℝ) / (hotKVSlots 4 2 32 64 2 16 16384 : ℝ) = (2048 : ℝ) / 37 := by
      rw [hd, hh]; norm_num
    have hasymp : ∃ T₀ : ℕ, 64 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
        (64 : ℝ) - 1 < (denseSlots 8 T : ℝ) / (hotKVSlots 4 2 32 64 2 16 T : ℝ) := by
      obtain ⟨T₀, hT₀, hbound⟩ := h4.2 1 zero_lt_one
      have hmax : max 32 64 = 64 := by decide
      rw [hmax] at hT₀
      refine ⟨T₀, hT₀, fun T hT => ?_⟩
      have hb := hbound T hT
      have h64 : ((8 : ℝ) * (16 : ℝ)) / (2 : ℝ) = 64 := by norm_num
      simpa only [Nat.cast_ofNat, h64] using hb
    exact ⟨hd, hh, hr, by rw [hr]; norm_num, by rw [hr]; norm_num, hasymp⟩

end NonVacuityWitness

/-! ## Foundation NodeMeta Declarations (Module 22 — 5 Kernel-Checked Theorems, `root := .mathematics`) -/

section RegisteredNodes

def node_blockAligned_causal_partition_and_hot_bounds : NodeMeta :=
  { decl := ``blockAligned_causal_partition_and_hot_bounds,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "ZERO-BLIND-SPOT BLOCK-ALIGNED CAUSAL PARTITION & HOT-WINDOW BOUNDS: for 0 < B, 0 < W_blks, and any t, proves cold blocks b < bHot are strictly causal (< sHot ≤ t), {0..t} partitions uniquely and disjointly into cold blocks and [sHot, t], and active hot length lies in [1, W_blks*B] (and ≥ (W_blks-1)*B + 1 once full)",
    paper := "Foundation/Rung0_Substrate/FoldCoreVirtualMemoryLaws.lean (Module 22, Part 1)" }

def node_window_anchored_rebasing_bounded_rope_invariance : NodeMeta :=
  { decl := ``window_anchored_rebasing_bounded_rope_invariance,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "WINDOW-ANCHORED CONTENT-FRAME RE-BASING & LENGTH-INDEPENDENT BOUNDED ROTARY SPAN: for 0 < B, 0 < W_blks, k, and ANY t, proves exact hot-window lag & multi-pair rope2D invariance, exact intra-block spacing & strict rank-then-offset ordering, and uniform rotary upper bound < (W_blks + k)*B for query, hot keys, and unfolded keys independent of t",
    paper := "Foundation/Rung0_Substrate/FoldCoreVirtualMemoryLaws.lean (Module 22, Part 2)" }

def node_monoid_fold_unfold_conservation_and_block_deriv : NodeMeta :=
  { decl := ``monoid_fold_unfold_conservation_and_block_deriv,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "EXACT UNIFORM-BLOCK FOLD-VS-UNFOLD CONSERVATION & BLOCK-SHIFT LOG-PARTITION DERIVATIVE: for 0 < B, replacing B identical entries (s_b, v_b) by one slot (s_b + log B, v_b) gives zUnfold = zFold and attnUnfold = attnFold; for 0 < L and every δ, blockShiftLSE s U 0 = log (∑ j, exp (s j)) and HasDerivAt (blockShiftLSE s U) (blockShiftMass s U δ) δ with blockShiftMass s U δ ∈ [0, 1]",
    paper := "Foundation/Rung0_Substrate/FoldCoreVirtualMemoryLaws.lean (Module 22, Part 3)" }

def node_twoTier_hot_kv_compression_ratio_and_asymptote : NodeMeta :=
  { decl := ``twoTier_hot_kv_compression_ratio_and_asymptote,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "TWO-TIER HOT-KV WORKING-SET SLOT ACCOUNTING & B*(L/L_glob_own) ASYMPTOTIC SLOT RATIO: for 0 < L_glob_own, 0 < L_loc, L_loc + L_glob_own ≤ L, 0 < W_loc, 0 < W_hot, 0 < B, and any k, proves denseSlots/hotKVSlots < (L*B)/L_glob_own for T ≥ max W_loc W_hot and ε-threshold approach from below to (L*B)/L_glob_own as T → ∞",
    paper := "Foundation/Rung0_Substrate/FoldCoreVirtualMemoryLaws.lean (Module 22, Part 4)" }

def node_module22_nonvacuity_witness : NodeMeta :=
  { decl := ``module22_nonvacuity_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "MODULE 22 NON-VACUITY WITNESS (ILLUSTRATIVE FOLDCORE TUPLE L=8, L_loc=4, L_glob_own=2, W_loc=32, W_hot=64, W_blks=4, k=2, B=16): witnesses t=85 exact partition, non-identity re-basing & bounded rotary span 80 < 96 at t=1_000_000, B=16 fold-unfold conservation & δ=0 LSE value/derivative, and T=16,384 hot-KV working-set slot ratio 2048/37 ∈ (55, 64) with threshold T₀ giving > 63 for all T ≥ T₀",
    paper := "Foundation/Rung0_Substrate/FoldCoreVirtualMemoryLaws.lean (Module 22, Part 5)" }

end RegisteredNodes

end Foundation.Rung0.FoldCoreVirtualMemory

#print axioms Foundation.Rung0.FoldCoreVirtualMemory.blockAligned_causal_partition_and_hot_bounds
#print axioms Foundation.Rung0.FoldCoreVirtualMemory.window_anchored_rebasing_bounded_rope_invariance
#print axioms Foundation.Rung0.FoldCoreVirtualMemory.monoid_fold_unfold_conservation_and_block_deriv
#print axioms Foundation.Rung0.FoldCoreVirtualMemory.twoTier_hot_kv_compression_ratio_and_asymptote
#print axioms Foundation.Rung0.FoldCoreVirtualMemory.module22_nonvacuity_witness
