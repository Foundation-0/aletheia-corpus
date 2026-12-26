/-
Rung 0 (substrate) — RING-BUFFER SLIDING-WINDOW, 2D RoPE RELATIVE-PHASE & HYBRID KV-CACHE
SLOT ACCOUNTING LAWS (Module 20):
EXACT SLIDING-WINDOW RING-BUFFER INDEX BIJECTION & MODULAR COLLISION BOUND,
EXACT 2D / MULTI-PAIR RoPE RELATIVE-PHASE INNER-PRODUCT INVARIANCE,
EXACT SINGLE-READOUT SOFTMAX ATTENTION PERMUTATION INVARIANCE & RING-INDEXED RoPE IDENTITY,
HYBRID LOCAL/GLOBAL KV-CACHE SLOT ACCOUNTING & ASYMPTOTIC COMPRESSION RATIO LAW,
AND SLIDING-WINDOW INDEX EVICTION VS. FULL-PREFIX INDEX COVERAGE SEPARATION.

Pure finite-dimensional real analysis, discrete modular arithmetic, and linear algebra
(`root := .mathematics`, `rung := 0`, zero substrate-spine objects; imports only `Mathlib` and
`Foundation.Meta`). Zero `sorry`, zero warnings, standard axioms only (each theorem's axiom basis
is a subset of `[propext, Classical.choice, Quot.sound]`).

WHAT IS PROVEN (6 headline theorems with `NodeMeta` declarations for registry extraction):
1. **Part 1 — Exact Sliding-Window Ring-Buffer Index Bijection & Modular Collision Bound:**
   - `ringBuffer_window_bijection_and_modular_collision_bound`: for ANY window size `0 < W` and
     decode position `pos : ℕ`, with `winLen W pos := min (pos + 1) W`,
     `winStart W pos := pos + 1 - winLen W pos`, `winPos W pos k := winStart W pos + k.val`, and
     `ringSlot hW pos k := ⟨(winPos W pos k) % winLen W pos, ...⟩`:
     (a) range: every active entry satisfies `winPos W pos k ≤ pos` and `pos - winPos W pos k < W`;
     (b) bijection: `Function.Bijective (ringSlot hW pos)` onto `Fin (winLen W pos)`;
     (c) unique coverage: every position `j` in the causal sliding window (`j ≤ pos ∧ pos - j < W`)
         equals `winPos W pos k` for a unique `k : Fin (winLen W pos)`;
     (d) modulus bridge: `(ringSlot hW pos k).val = winPos W pos k % W` unconditionally (both during
         warm-up `pos + 1 ≤ W` and at full window `W ≤ pos`);
     (e) modular collision lag bound: any strictly earlier index `j < winPos W pos k` colliding on
         the same slot (`j % W = (ringSlot hW pos k).val`) satisfies BOTH
         `j + W ≤ winPos W pos k` AND `j + W ≤ pos`.
2. **Part 2 — Exact 2D & Multi-Pair RoPE Relative-Phase Inner-Product Invariance:**
   - `rope2D_inner_product_relative_phase_invariance`: for
     `rope2D θ x := ![cos θ * x 0 - sin θ * x 1, sin θ * x 0 + cos θ * x 1]`:
     (a) norm preservation: `dotProduct (rope2D θ x) (rope2D θ x) = dotProduct x x`;
     (b) exact 2D relative-phase identity:
         `dotProduct (rope2D θ_q q) (rope2D θ_k k) = dotProduct (rope2D (θ_q - θ_k) q) k`;
     (c) exact multi-pair block-diagonal identity: for ANY `P : ℕ`, frequencies `ω : Fin P → ℝ`,
         and scalar positions `p_q, p_k : ℝ`,
         `∑ p, dotProduct (rope2D (p_q * ω p) (q p)) (rope2D (p_k * ω p) (k p)) =`
         `∑ p, dotProduct (rope2D ((p_q - p_k) * ω p) (q p)) (k p)`.
3. **Part 3 — Exact Single-Readout Softmax Attention Permutation Invariance & Ring-Indexed RoPE Identity:**
   - `softmax_attention_permutation_invariance_and_ring_readout_equiv`: for exact real softmax
     attention `softmaxAttn s v d := (∑ j, exp (s j) * v j d) / (∑ j, exp (s j))`:
     (a) exact shift invariance: `softmaxAttn (fun j => s j + c) v = softmaxAttn s v`;
     (b) exact permutation invariance: for ANY equivalence `π : Fin L ≃ Fin L`,
         `softmaxAttn (s ∘ π) (v ∘ π) = softmaxAttn s v`;
     (c) **Exact Single-Readout Ring-Indexed RoPE Identity:** for ANY `0 < W`, `pos : ℕ`,
         frequencies `ω : Fin P → ℝ`, logit scale `scale : ℝ`, query `q`, and pure functions
         `k_raw, v_raw`, evaluating `softmaxAttn` in ring-slot order via
         `slotToWin := (Equiv.ofBijective (ringSlot hW pos) _).symm` with scaled absolute-phase
         logits `scale * ∑ p, dotProduct (rope2D ((pos : ℝ) * ω p) (q p)) (rope2D ((winPos W pos (slotToWin slot) : ℝ) * ω p) (k_raw ... p))`
         equals chronological-window `softmaxAttn` with scaled relative-phase logits
         `scale * ∑ p, dotProduct (rope2D (((pos : ℝ) - (winPos W pos j : ℝ)) * ω p) (q p)) (k_raw (winPos W pos j) p)`
         identically in exact real arithmetic.
4. **Part 4 — Hybrid Local/Global KV-Cache Slot Accounting & Asymptotic Compression Ratio Law:**
   - `hybrid_kv_cache_compression_ratio_and_asymptote`: under blanket hypotheses
     `0 < L_glob_own`, `0 < L_loc`, `L_loc + L_glob_own ≤ L`, `0 < W`, for
     `kvSlots L_loc L_glob_own W T := L_loc * min T W + L_glob_own * T` (where `min T W = winLen W (T - 1)`
     for `1 ≤ T`, proved in `winLen_pred_eq_min`) and `denseSlots L T := L * T`, and ANY `W ≤ T`:
     (a) exact slot count and upper bound: `kvSlots L_loc L_glob_own W T = L_loc * W + L_glob_own * T`
         and `kvSlots L_loc L_glob_own W T ≤ denseSlots L T`;
     (b) unit lower bound and strict sub-asymptotic upper bound:
         `1 ≤ (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ) < (L : ℝ) / (L_glob_own : ℝ)`;
     (c) strict monotonicity in `T` for `W ≤ T₁ < T₂`;
     (d) ε-threshold asymptotic approach from below to `(L : ℝ) / (L_glob_own : ℝ)`: for every `ε > 0`,
         there exists `T₀ ≥ W` such that for all `T ≥ T₀`,
         `(L : ℝ) / (L_glob_own : ℝ) - ε < (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ)`.
5. **Part 5 — Sliding-Window Index Eviction vs. Full-Prefix Index Coverage Separation:**
   - `sliding_window_eviction_vs_full_prefix_coverage`: for ANY `0 < W` and `W ≤ pos`:
     (a) active window positivity and strict cardinality gap: `0 < winLen W pos` and `winLen W pos < pos + 1`;
     (b) lag-`≥ W` index eviction: every `j` with `j + W ≤ pos` is absent from the range of
         `winPos W pos` (`∀ k : Fin (winLen W pos), winPos W pos k ≠ j`);
     (c) concrete `j = 0` specialization: `∀ k : Fin (winLen W pos), winPos W pos k ≠ 0`;
     (d) full-prefix index coverage: every `j ≤ pos` appears in the range of `Fin.val : Fin (pos + 1) → ℕ`.
6. **Part 6 — Non-Vacuity Witness (`module20_nonvacuity_witness`):**
   - Explicitly instantiates every conjunct of Theorems 1a–5a on concrete data, including a strictly
     non-identity ring wrap-around at `W = 32, pos = 66` (`ringSlot ⟨0, _⟩ = 3 ≠ 0`, `ringSlot ⟨29, _⟩ = 0`),
     concrete collision `j = 3`, concrete `P = 2` multi-pair RoPE, concrete non-identity permutation
     `Equiv.swap 0 1` on `Fin 4`, ring-indexed RoPE readout equivalence with `scale = 1 / 2` at `pos = 66`,
     exact `(L = 8, L_loc = 4, L_glob_own = 2, W = 32)` slot counts (`denseSlots = 2048, 16384`;
     `kvSlots = 640, 4224`; ratios `16 / 5` and `128 / 33 ∈ (387 / 100, 4)`) plus an `ε = 1 / 10`
     asymptotic threshold witness, and `j = 0` window eviction vs. full-prefix coverage at `pos = 66`.

HARD BOUNDARY (do not round up):
- (i) Pure exact real-arithmetic and discrete index-algebra laws (`root := .mathematics`). No mutable
      buffer state, no write-step transition process, no multi-step or multi-layer decode loop, and no
      cross-layer KV-sharing equivalence are formalized here. Theorem 3a(c) is a single-readout identity
      (one query, one head, identical pure functions `k_raw`/`v_raw` on both sides, empty warm-up slots
      excluded by typing `Fin (winLen W pos)`).
- (ii) Theorem 4a counts abstract integer slot formulas (`kvSlots` vs `denseSlots`, where non-owning
       layers are simply the `L - (L_loc + L_glob_own)` slack in `L_loc + L_glob_own ≤ L`). Translating
       slot ratios to hardware memory bytes requires external equal-head/dtype and allocator assumptions
       outside scope.
- (iii) Theorem 5a is a pure discrete index-range comparison between `winPos W pos` and `Fin (pos + 1)`
        (no attention operator is present in Part 5). Any architectural implication for cross-layer
        local-to-global vs. global-to-global KV sharing, as well as finite-precision floating-point
        rounding, wall-clock latency, and empirical language-modeling or retrieval accuracy at any
        context length, is strictly outside the scope of this formal module.
-/
import Mathlib
import Foundation.Meta

set_option linter.unusedVariables.analyzeTactics true

namespace Foundation.Rung0.RingBufferRoPEKVShare

open Foundation.Meta
open scoped BigOperators

/-! ## Part 1: Exact Sliding-Window Ring-Buffer Index Bijection & Modular Collision Bound -/

section RingBufferBijection

/-- Active causal sliding-window length at decode position `pos` for window `W`: `min (pos + 1) W`. -/
def winLen (W pos : ℕ) : ℕ := min (pos + 1) W

/-- First sequence position retained in the causal sliding window at decode step `pos`. -/
def winStart (W pos : ℕ) : ℕ := pos + 1 - winLen W pos

/-- Absolute sequence position corresponding to window offset `k : Fin (winLen W pos)`. -/
def winPos (W pos : ℕ) (k : Fin (winLen W pos)) : ℕ := winStart W pos + k.val

lemma winLen_pos {W : ℕ} (hW : 0 < W) (pos : ℕ) : 0 < winLen W pos := by
  unfold winLen; omega

/-- At sequence length `T ≥ 1`, `winLen W (T - 1)` equals `min T W` (linking Part 1 to Part 4). -/
lemma winLen_pred_eq_min {W T : ℕ} (hT : 1 ≤ T) : winLen W (T - 1) = min T W := by
  unfold winLen
  have h : T - 1 + 1 = T := Nat.sub_add_cancel hT
  rw [h]

/-- Modular ring-buffer slot map `k ↦ (winPos W pos k) % winLen W pos`. -/
def ringSlot {W : ℕ} (hW : 0 < W) (pos : ℕ) (k : Fin (winLen W pos)) : Fin (winLen W pos) :=
  ⟨winPos W pos k % winLen W pos, Nat.mod_lt _ (winLen_pos hW pos)⟩

/-- **Theorem 1a (Exact Sliding-Window Ring-Buffer Index Bijection & Modular Collision Bound):**
    For ANY `0 < W` and decode position `pos : ℕ`:
    1. Range: every active window entry satisfies `winPos W pos k ≤ pos` and `pos - winPos W pos k < W`;
    2. Bijection: `Function.Bijective (ringSlot hW pos)` onto `Fin (winLen W pos)`;
    3. Unique coverage: every position `j` in the causal window (`j ≤ pos ∧ pos - j < W`) appears as
       `winPos W pos k` for a unique `k : Fin (winLen W pos)`;
    4. Exact modulus bridge: `(ringSlot hW pos k).val = winPos W pos k % W` unconditionally (both
       during warm-up `pos + 1 ≤ W` and at full window `W ≤ pos`);
    5. Modular collision lag bound: any strictly earlier index `j < winPos W pos k` satisfying
       `j % W = (ringSlot hW pos k).val` obeys BOTH `j + W ≤ winPos W pos k` and `j + W ≤ pos`. -/
theorem ringBuffer_window_bijection_and_modular_collision_bound {W : ℕ} (hW : 0 < W) (pos : ℕ) :
    (∀ k : Fin (winLen W pos), winPos W pos k ≤ pos ∧ pos - winPos W pos k < W) ∧
    Function.Bijective (ringSlot hW pos) ∧
    (∀ j : ℕ, j ≤ pos → pos - j < W → ∃! k : Fin (winLen W pos), winPos W pos k = j) ∧
    (∀ k : Fin (winLen W pos), (ringSlot hW pos k).val = winPos W pos k % W) ∧
    (∀ (k : Fin (winLen W pos)) (j : ℕ),
      j < winPos W pos k → j % W = (ringSlot hW pos k).val →
      j + W ≤ winPos W pos k ∧ j + W ≤ pos) := by
  have hrange : ∀ k : Fin (winLen W pos), winPos W pos k ≤ pos ∧ pos - winPos W pos k < W := by
    intro k
    unfold winPos winStart winLen at *
    have hk := k.isLt
    omega
  have hinj : Function.Injective (ringSlot hW pos) := by
    intro k₁ k₂ hmod
    have hval : winPos W pos k₁ % winLen W pos = winPos W pos k₂ % winLen W pos :=
      congrArg Fin.val hmod
    have hk₁ := k₁.isLt
    have hk₂ := k₂.isLt
    let L := winLen W pos
    let s := winStart W pos
    have hmod' : (s + k₁.val) % L = (s + k₂.val) % L := hval
    have hq₁ : s + k₁.val = L * ((s + k₁.val) / L) + (s + k₁.val) % L := (Nat.div_add_mod _ _).symm
    have hq₂ : s + k₂.val = L * ((s + k₂.val) / L) + (s + k₂.val) % L := (Nat.div_add_mod _ _).symm
    have hkeq : k₁.val = k₂.val := by
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · exfalso
        have hdiff : k₂.val - k₁.val = L * ((s + k₂.val) / L - (s + k₁.val) / L) := by
          have hsub : L * ((s + k₂.val) / L - (s + k₁.val) / L) =
              L * ((s + k₂.val) / L) - L * ((s + k₁.val) / L) := Nat.mul_sub _ _ _
          omega
        have hqpos : 1 ≤ (s + k₂.val) / L - (s + k₁.val) / L := by
          by_contra h0
          have hz : (s + k₂.val) / L - (s + k₁.val) / L = 0 := by omega
          rw [hz, mul_zero] at hdiff; omega
        have hgeL : L ≤ k₂.val - k₁.val := by
          calc L = L * 1 := (mul_one L).symm
            _ ≤ L * ((s + k₂.val) / L - (s + k₁.val) / L) := Nat.mul_le_mul_left L hqpos
            _ = k₂.val - k₁.val := hdiff.symm
        omega
      · exact heq
      · exfalso
        have hdiff : k₁.val - k₂.val = L * ((s + k₁.val) / L - (s + k₂.val) / L) := by
          have hsub : L * ((s + k₁.val) / L - (s + k₂.val) / L) =
              L * ((s + k₁.val) / L) - L * ((s + k₂.val) / L) := Nat.mul_sub _ _ _
          omega
        have hqpos : 1 ≤ (s + k₁.val) / L - (s + k₂.val) / L := by
          by_contra h0
          have hz : (s + k₁.val) / L - (s + k₂.val) / L = 0 := by omega
          rw [hz, mul_zero] at hdiff; omega
        have hgeL : L ≤ k₁.val - k₂.val := by
          calc L = L * 1 := (mul_one L).symm
            _ ≤ L * ((s + k₁.val) / L - (s + k₂.val) / L) := Nat.mul_le_mul_left L hqpos
            _ = k₁.val - k₂.val := hdiff.symm
        omega
    exact Fin.ext hkeq
  have hbij : Function.Bijective (ringSlot hW pos) :=
    (Finite.injective_iff_bijective).mp hinj
  have hcover : ∀ j : ℕ, j ≤ pos → pos - j < W → ∃! k : Fin (winLen W pos), winPos W pos k = j := by
    intro j hjle hjw
    have hlt : j - winStart W pos < winLen W pos := by unfold winStart winLen; omega
    refine ⟨⟨j - winStart W pos, hlt⟩, ?_, ?_⟩
    · simp only [winPos, winStart, winLen]; omega
    · intro k hk
      apply Fin.ext
      simp only [winPos, winStart, winLen] at hk ⊢
      omega
  have hbridge : ∀ k : Fin (winLen W pos), (ringSlot hW pos k).val = winPos W pos k % W := by
    intro k
    dsimp only [ringSlot]
    by_cases hle : pos + 1 ≤ W
    · have hL : winLen W pos = pos + 1 := by unfold winLen; omega
      have hS : winStart W pos = 0 := by unfold winStart winLen; omega
      have hwp_lt_L : winPos W pos k < winLen W pos := by
        have hk := k.isLt
        unfold winPos
        rw [hS, zero_add]
        exact hk
      have hwp_lt_W : winPos W pos k < W := by omega
      rw [Nat.mod_eq_of_lt hwp_lt_L, Nat.mod_eq_of_lt hwp_lt_W]
    · have hL : winLen W pos = W := by unfold winLen; omega
      rw [hL]
  have hcoll : ∀ (k : Fin (winLen W pos)) (j : ℕ),
      j < winPos W pos k → j % W = (ringSlot hW pos k).val →
      j + W ≤ winPos W pos k ∧ j + W ≤ pos := by
    intro k j hjlt hmod_slot
    have hmod : j % W = winPos W pos k % W := hmod_slot.trans (hbridge k)
    have hq₁ : j = W * (j / W) + j % W := (Nat.div_add_mod j W).symm
    have hq₂ : winPos W pos k = W * (winPos W pos k / W) + winPos W pos k % W :=
      (Nat.div_add_mod _ W).symm
    have hqlt : j / W < winPos W pos k / W := by
      by_contra hge
      have hle : winPos W pos k / W ≤ j / W := by omega
      have hmul := Nat.mul_le_mul_left W hle
      omega
    have hstep : j + W ≤ winPos W pos k := by
      have h1 : j / W + 1 ≤ winPos W pos k / W := by omega
      have hmul : W * (j / W + 1) ≤ W * (winPos W pos k / W) := Nat.mul_le_mul_left W h1
      rw [mul_add, mul_one] at hmul
      omega
    have hwp_le : winPos W pos k ≤ pos := (hrange k).1
    exact ⟨hstep, le_trans hstep hwp_le⟩
  exact ⟨hrange, hbij, hcover, hbridge, hcoll⟩

end RingBufferBijection

/-! ## Part 2: Exact 2D & Multi-Pair RoPE Relative-Phase Inner-Product Invariance -/

section RoPERelativePhase

/-- Exact 2D rotary position embedding rotation `R(θ) x` on `Fin 2 → ℝ`. -/
noncomputable def rope2D (θ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]

/-- **Theorem 2a (Exact 2D & Multi-Pair RoPE Relative-Phase Inner-Product Invariance):**
    1. **Norm preservation:** `dotProduct (rope2D θ x) (rope2D θ x) = dotProduct x x`;
    2. **Exact 2D relative-phase identity:**
       `dotProduct (rope2D θ_q q) (rope2D θ_k k) = dotProduct (rope2D (θ_q - θ_k) q) k`;
    3. **Exact multi-pair block-diagonal identity:** for ANY `P : ℕ`, frequency schedule
       `ω : Fin P → ℝ`, positions `p_q, p_k : ℝ`, and query/key 2D pairs `q, k : Fin P → (Fin 2 → ℝ)`:
       `∑ p, dotProduct (rope2D (p_q * ω p) (q p)) (rope2D (p_k * ω p) (k p)) =`
       `∑ p, dotProduct (rope2D ((p_q - p_k) * ω p) (q p)) (k p)`. -/
theorem rope2D_inner_product_relative_phase_invariance :
    (∀ (θ : ℝ) (x : Fin 2 → ℝ), dotProduct (rope2D θ x) (rope2D θ x) = dotProduct x x) ∧
    (∀ (θ_q θ_k : ℝ) (q k : Fin 2 → ℝ),
      dotProduct (rope2D θ_q q) (rope2D θ_k k) = dotProduct (rope2D (θ_q - θ_k) q) k) ∧
    (∀ {P : ℕ} (ω : Fin P → ℝ) (p_q p_k : ℝ) (q k : Fin P → (Fin 2 → ℝ)),
      ∑ p : Fin P, dotProduct (rope2D (p_q * ω p) (q p)) (rope2D (p_k * ω p) (k p)) =
      ∑ p : Fin P, dotProduct (rope2D ((p_q - p_k) * ω p) (q p)) (k p)) := by
  have hnorm : ∀ (θ : ℝ) (x : Fin 2 → ℝ), dotProduct (rope2D θ x) (rope2D θ x) = dotProduct x x := by
    intro θ x
    simp only [rope2D, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hrel : ∀ (θ_q θ_k : ℝ) (q k : Fin 2 → ℝ),
      dotProduct (rope2D θ_q q) (rope2D θ_k k) = dotProduct (rope2D (θ_q - θ_k) q) k := by
    intro θ_q θ_k q k
    simp only [rope2D, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_sub, Real.sin_sub]
    ring
  refine ⟨hnorm, hrel, ?_⟩
  intro P ω p_q p_k q k
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hrel (p_q * ω p) (p_k * ω p) (q p) (k p)]
  have hsub : p_q * ω p - p_k * ω p = (p_q - p_k) * ω p := by ring
  rw [hsub]

end RoPERelativePhase

/-! ## Part 3: Exact Single-Readout Softmax Attention Permutation Invariance & Ring-Indexed RoPE Identity -/

section SoftmaxRingEquivalence

/-- Exact real-valued softmax attention over `L` key-value slots with logits `s : Fin L → ℝ`
    and values `v : Fin L → (Fin D → ℝ)`. -/
noncomputable def softmaxAttn {L D : ℕ} (s : Fin L → ℝ) (v : Fin L → (Fin D → ℝ)) : Fin D → ℝ :=
  fun d => (∑ j : Fin L, Real.exp (s j) * v j d) / (∑ j : Fin L, Real.exp (s j))

/-- **Theorem 3a (Softmax Shift/Permutation Invariance & Single-Readout Ring-Indexed RoPE Identity):**
    1. **Exact shift invariance:** `softmaxAttn (fun j => s j + c) v = softmaxAttn s v`;
    2. **Exact permutation invariance:** for ANY bijection `π : Fin L ≃ Fin L`,
       `softmaxAttn (s ∘ π) (v ∘ π) = softmaxAttn s v`;
    3. **Exact Single-Readout Ring-Indexed RoPE Identity:** for ANY `0 < W`, `pos : ℕ`,
       frequency schedule `ω : Fin P → ℝ`, logit scale `scale : ℝ`, query pairs
       `q : Fin P → (Fin 2 → ℝ)`, pure key/value functions `k_raw : ℕ → Fin P → (Fin 2 → ℝ)` and
       `v_raw : ℕ → (Fin D → ℝ)`, and inverse ring-slot bijection
       `slotToWin := (Equiv.ofBijective (ringSlot hW pos) _).symm`:
       evaluating `softmaxAttn` in ring-slot order with scaled absolute-phase logits
       `scale * ∑ p, dotProduct (rope2D ((pos : ℝ) * ω p) (q p)) (rope2D ((winPos W pos (slotToWin slot) : ℝ) * ω p) (k_raw (winPos W pos (slotToWin slot)) p))`
       equals chronological-window `softmaxAttn` with scaled relative-phase logits
       `scale * ∑ p, dotProduct (rope2D (((pos : ℝ) - (winPos W pos j : ℝ)) * ω p) (q p)) (k_raw (winPos W pos j) p)`
       identically (single query, single head, same pure `k_raw`/`v_raw`, no buffer write process). -/
theorem softmax_attention_permutation_invariance_and_ring_readout_equiv :
    (∀ {L D : ℕ} (s : Fin L → ℝ) (v : Fin L → (Fin D → ℝ)) (c : ℝ),
      softmaxAttn (fun j => s j + c) v = softmaxAttn s v) ∧
    (∀ {L D : ℕ} (π : Fin L ≃ Fin L) (s : Fin L → ℝ) (v : Fin L → (Fin D → ℝ)),
      softmaxAttn (s ∘ π) (v ∘ π) = softmaxAttn s v) ∧
    (∀ {W P D : ℕ} (hW : 0 < W) (pos : ℕ)
      (ω : Fin P → ℝ) (scale : ℝ)
      (q : Fin P → (Fin 2 → ℝ))
      (k_raw : ℕ → Fin P → (Fin 2 → ℝ))
      (v_raw : ℕ → (Fin D → ℝ)),
      let slotEquiv : Fin (winLen W pos) ≃ Fin (winLen W pos) :=
        Equiv.ofBijective (ringSlot hW pos)
          (ringBuffer_window_bijection_and_modular_collision_bound hW pos).2.1
      let slotToWin : Fin (winLen W pos) ≃ Fin (winLen W pos) := slotEquiv.symm
      -- Ring-slot-indexed single-readout logits using absolute-phase RoPE keys
      let s_ring : Fin (winLen W pos) → ℝ := fun slot =>
        scale * ∑ p : Fin P,
          dotProduct (rope2D ((pos : ℝ) * ω p) (q p))
            (rope2D ((winPos W pos (slotToWin slot) : ℝ) * ω p) (k_raw (winPos W pos (slotToWin slot)) p))
      let v_ring : Fin (winLen W pos) → (Fin D → ℝ) := fun slot =>
        v_raw (winPos W pos (slotToWin slot))
      -- Chronological-window single-readout logits using relative-lag RoPE
      let s_par : Fin (winLen W pos) → ℝ := fun j =>
        scale * ∑ p : Fin P,
          dotProduct (rope2D (((pos : ℝ) - (winPos W pos j : ℝ)) * ω p) (q p))
            (k_raw (winPos W pos j) p)
      let v_par : Fin (winLen W pos) → (Fin D → ℝ) := fun j =>
        v_raw (winPos W pos j)
      softmaxAttn s_ring v_ring = softmaxAttn s_par v_par) := by
  have hshift : ∀ {L D : ℕ} (s : Fin L → ℝ) (v : Fin L → (Fin D → ℝ)) (c : ℝ),
      softmaxAttn (fun j => s j + c) v = softmaxAttn s v := by
    intro L D s v c
    ext d
    unfold softmaxAttn
    have hnum : ∑ j : Fin L, Real.exp (s j + c) * v j d =
        Real.exp c * ∑ j : Fin L, Real.exp (s j) * v j d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.exp_add]; ring
    have hden : ∑ j : Fin L, Real.exp (s j + c) = Real.exp c * ∑ j : Fin L, Real.exp (s j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.exp_add]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos c))]
  have hperm : ∀ {L D : ℕ} (π : Fin L ≃ Fin L) (s : Fin L → ℝ) (v : Fin L → (Fin D → ℝ)),
      softmaxAttn (s ∘ π) (v ∘ π) = softmaxAttn s v := by
    intro L D π s v
    ext d
    unfold softmaxAttn
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp π (fun j => Real.exp (s j) * v j d), Equiv.sum_comp π (fun j => Real.exp (s j))]
  refine ⟨hshift, hperm, ?_⟩
  intro W P D hW pos ω scale q k_raw v_raw slotEquiv slotToWin s_ring v_ring s_par v_par
  have hs_eq : s_ring = s_par ∘ slotToWin := by
    ext slot
    dsimp only [s_ring, s_par, Function.comp_apply]
    congr 1
    exact rope2D_inner_product_relative_phase_invariance.2.2 ω (pos : ℝ)
      (winPos W pos (slotToWin slot) : ℝ) q (k_raw (winPos W pos (slotToWin slot)))
  have hv_eq : v_ring = v_par ∘ slotToWin := rfl
  rw [hs_eq, hv_eq]
  exact hperm slotToWin s_par v_par

end SoftmaxRingEquivalence

/-! ## Part 4: Hybrid Local/Global KV-Cache Slot Accounting & Asymptotic Compression Ratio Law -/

section KVCacheAccounting

/-- Abstract token-layer slot formula for `L_loc` sliding-window layers (window `W`, active count
    `min T W = winLen W (T - 1)` for `1 ≤ T`) and `L_glob_own` full-context slot-owning layers. -/
def kvSlots (L_loc L_glob_own W T : ℕ) : ℕ :=
  L_loc * min T W + L_glob_own * T

/-- Dense baseline token-layer slot formula across `L` full-context layers at length `T`. -/
def denseSlots (L T : ℕ) : ℕ := L * T

/-- **Theorem 4a (Hybrid Local/Global KV-Cache Slot Accounting & Asymptotic Compression Ratio Law):**
    Under the blanket hypotheses `0 < L_glob_own`, `0 < L_loc`, `L_loc + L_glob_own ≤ L`, and `0 < W`:
    1. Exact slot count & dominance: for all `W ≤ T`,
       `kvSlots L_loc L_glob_own W T = L_loc * W + L_glob_own * T` and
       `kvSlots L_loc L_glob_own W T ≤ denseSlots L T`;
    2. Unit lower bound & strict sub-asymptotic upper bound: for all `W ≤ T`,
       `1 ≤ (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ)` and
       `(denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ) < (L : ℝ) / (L_glob_own : ℝ)`;
    3. Strict monotonicity in `T`: for any `W ≤ T₁ < T₂`,
       `(denseSlots L T₁ : ℝ) / (kvSlots L_loc L_glob_own W T₁ : ℝ) <`
       `(denseSlots L T₂ : ℝ) / (kvSlots L_loc L_glob_own W T₂ : ℝ)`;
    4. ε-threshold asymptotic approach from below to `(L : ℝ) / (L_glob_own : ℝ)`: for every `ε > 0`,
       there exists `T₀ : ℕ` with `W ≤ T₀` such that for all `T ≥ T₀`,
       `(L : ℝ) / (L_glob_own : ℝ) - ε < (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ)`. -/
theorem hybrid_kv_cache_compression_ratio_and_asymptote
    (L L_loc L_glob_own W : ℕ)
    (hG : 0 < L_glob_own) (hLoc : 0 < L_loc) (hsum : L_loc + L_glob_own ≤ L) (hW : 0 < W) :
    (∀ T : ℕ, W ≤ T →
      kvSlots L_loc L_glob_own W T = L_loc * W + L_glob_own * T ∧
      kvSlots L_loc L_glob_own W T ≤ denseSlots L T) ∧
    (∀ T : ℕ, W ≤ T →
      (1 : ℝ) ≤ (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ) ∧
      (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ) < (L : ℝ) / (L_glob_own : ℝ)) ∧
    (∀ T₁ T₂ : ℕ, W ≤ T₁ → T₁ < T₂ →
      (denseSlots L T₁ : ℝ) / (kvSlots L_loc L_glob_own W T₁ : ℝ) <
      (denseSlots L T₂ : ℝ) / (kvSlots L_loc L_glob_own W T₂ : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, W ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      (L : ℝ) / (L_glob_own : ℝ) - ε < (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ)) := by
  have hL_pos : 0 < L := by omega
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hG_r : (0 : ℝ) < (L_glob_own : ℝ) := Nat.cast_pos.mpr hG
  have hLoc_r : (0 : ℝ) < (L_loc : ℝ) := Nat.cast_pos.mpr hLoc
  have hW_r : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hslot_eq : ∀ T : ℕ, W ≤ T → kvSlots L_loc L_glob_own W T = L_loc * W + L_glob_own * T := by
    intro T hWT; unfold kvSlots; rw [Nat.min_eq_right hWT]
  have hslot_le : ∀ T : ℕ, W ≤ T → kvSlots L_loc L_glob_own W T ≤ denseSlots L T := by
    intro T hWT
    rw [hslot_eq T hWT]
    unfold denseSlots
    calc L_loc * W + L_glob_own * T
        ≤ L_loc * T + L_glob_own * T := Nat.add_le_add_right (Nat.mul_le_mul_left L_loc hWT) _
      _ = (L_loc + L_glob_own) * T := (Nat.add_mul L_loc L_glob_own T).symm
      _ ≤ L * T := Nat.mul_le_mul_right T hsum
  have hkv_pos : ∀ T : ℕ, W ≤ T → (0 : ℝ) < (kvSlots L_loc L_glob_own W T : ℝ) := by
    intro T hWT
    rw [hslot_eq T hWT]
    push_cast
    have hT_r : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le hW hWT)
    positivity
  have hbounds : ∀ T : ℕ, W ≤ T →
      (1 : ℝ) ≤ (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ) ∧
      (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ) < (L : ℝ) / (L_glob_own : ℝ) := by
    intro T hWT
    refine ⟨?_, ?_⟩
    · rw [one_le_div (hkv_pos T hWT)]
      exact_mod_cast (hslot_le T hWT)
    · rw [div_lt_div_iff₀ (hkv_pos T hWT) hG_r, hslot_eq T hWT]
      unfold denseSlots; push_cast
      nlinarith [mul_pos hL_r (mul_pos hLoc_r hW_r)]
  have hmono : ∀ T₁ T₂ : ℕ, W ≤ T₁ → T₁ < T₂ →
      (denseSlots L T₁ : ℝ) / (kvSlots L_loc L_glob_own W T₁ : ℝ) <
      (denseSlots L T₂ : ℝ) / (kvSlots L_loc L_glob_own W T₂ : ℝ) := by
    intro T₁ T₂ hWT₁ hlt
    have hWT₂ : W ≤ T₂ := le_trans hWT₁ (le_of_lt hlt)
    rw [div_lt_div_iff₀ (hkv_pos T₁ hWT₁) (hkv_pos T₂ hWT₂), hslot_eq T₁ hWT₁, hslot_eq T₂ hWT₂]
    unfold denseSlots; push_cast
    have hT_lt : (T₁ : ℝ) < (T₂ : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith [mul_pos hL_r (mul_pos hLoc_r hW_r)]
  refine ⟨fun T hWT => ⟨hslot_eq T hWT, hslot_le T hWT⟩, hbounds, hmono, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((L : ℝ) * (L_loc : ℝ) * (W : ℝ) / ((L_glob_own : ℝ) ^ 2 * ε))
  refine ⟨max W (N + 1), le_max_left _ _, ?_⟩
  intro T hT
  have hWT : W ≤ T := le_trans (le_max_left _ _) hT
  have hNT : N < T := lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_right _ _) hT)
  have hT_gt : (L : ℝ) * (L_loc : ℝ) * (W : ℝ) / ((L_glob_own : ℝ) ^ 2 * ε) < (T : ℝ) :=
    lt_trans hN (Nat.cast_lt.mpr hNT)
  have hden_pos : 0 < (L_glob_own : ℝ) ^ 2 * ε := by positivity
  have hmul : (L : ℝ) * (L_loc : ℝ) * (W : ℝ) < (T : ℝ) * ((L_glob_own : ℝ) ^ 2 * ε) :=
    (div_lt_iff₀ hden_pos).mp hT_gt
  have hkv_p := hkv_pos T hWT
  have hgap : (L : ℝ) / (L_glob_own : ℝ) -
      (denseSlots L T : ℝ) / (kvSlots L_loc L_glob_own W T : ℝ) =
      (L : ℝ) * (L_loc : ℝ) * (W : ℝ) / ((L_glob_own : ℝ) * (kvSlots L_loc L_glob_own W T : ℝ)) := by
    rw [hslot_eq T hWT]; unfold denseSlots; push_cast
    have hkv_ne : (L_loc : ℝ) * (W : ℝ) + (L_glob_own : ℝ) * (T : ℝ) ≠ 0 := by
      have := hkv_p; rw [hslot_eq T hWT] at this; push_cast at this; exact ne_of_gt this
    field_simp [ne_of_gt hG_r, hkv_ne]; ring
  have hgap_lt : (L : ℝ) * (L_loc : ℝ) * (W : ℝ) /
      ((L_glob_own : ℝ) * (kvSlots L_loc L_glob_own W T : ℝ)) < ε := by
    rw [div_lt_iff₀ (mul_pos hG_r hkv_p), hslot_eq T hWT]
    push_cast
    nlinarith [mul_pos hG_r (mul_pos hLoc_r (mul_pos hW_r hε))]
  linarith

end KVCacheAccounting

/-! ## Part 5: Sliding-Window Index Eviction vs. Full-Prefix Index Coverage Separation -/

section WindowVsPrefixCoverage

/-- **Theorem 5a (Sliding-Window Index Eviction vs. Full-Prefix Index Coverage Separation):**
    Pure discrete index-range separation for ANY window `0 < W` and decode position `W ≤ pos`:
    1. Window size bounds: `0 < winLen W pos` and `winLen W pos < pos + 1` (strictly fewer active
       window indices than full-prefix indices);
    2. Lag-`≥ W` eviction: every past index `j` with `j + W ≤ pos` is absent from the range of
       `winPos W pos` (`∀ k : Fin (winLen W pos), winPos W pos k ≠ j`);
    3. Concrete `j = 0` specialization of (2): `∀ k : Fin (winLen W pos), winPos W pos k ≠ 0`;
    4. Full-prefix coverage: every past index `j ≤ pos` appears in the range of `Fin.val : Fin (pos + 1) → ℕ`. -/
theorem sliding_window_eviction_vs_full_prefix_coverage {W pos : ℕ} (hW : 0 < W) (hpos : W ≤ pos) :
    (0 < winLen W pos ∧ winLen W pos < pos + 1) ∧
    (∀ j : ℕ, j + W ≤ pos → ∀ k : Fin (winLen W pos), winPos W pos k ≠ j) ∧
    (∀ k : Fin (winLen W pos), winPos W pos k ≠ 0) ∧
    (∀ j : ℕ, j ≤ pos → ∃ idx : Fin (pos + 1), idx.val = j) := by
  have hL : winLen W pos = W := by unfold winLen; omega
  have hevict : ∀ j : ℕ, j + W ≤ pos → ∀ k : Fin (winLen W pos), winPos W pos k ≠ j := by
    intro j hj k
    unfold winPos winStart
    omega
  refine ⟨⟨winLen_pos hW pos, by omega⟩, hevict, hevict 0 (by omega), ?_⟩
  intro j hj
  exact ⟨⟨j, by omega⟩, rfl⟩

end WindowVsPrefixCoverage

/-! ## Part 6: Non-Vacuity Witness (Instantiating All Conjuncts of Theorems 1a–5a) -/

section NonVacuityWitness

/-- **Theorem 6 (Module 20 Non-Vacuity Witness — Instantiating Theorems 1a, 2a, 3a, 4a, 5a):**
    Explicit concrete instantiation of every preceding theorem and conjunct:
    1. Theorem 1a at `W = 32, pos = 66` (strictly non-identity wrap-around!):
       `winLen 32 66 = 32`, `winStart 32 66 = 35`, range at `k = 0` (`35 ≤ 66 ∧ 66 - 35 < 32`),
       `Function.Bijective (ringSlot _ 66)`, non-identity wrap `(ringSlot _ 66 ⟨0, _⟩).val = 3 ≠ 0`
       and `(ringSlot _ 66 ⟨29, _⟩).val = 0`, unique coverage of `j = 64`, modulus bridge
       `(ringSlot _ 66 ⟨0, _⟩).val = winPos 32 66 ⟨0, _⟩ % 32`, and concrete modular collision at
       `j = 3` (`3 < 35`, `3 % 32 = 3`, `3 + 32 ≤ 35 ∧ 3 + 32 ≤ 66`).
    2. Theorem 2a: norm preservation at `θ = π / 3`, 2D relative-phase identity at `θ_q = π / 3, θ_k = π / 6`,
       and multi-pair (`P = 2`) relative-phase identity at `p_q = 66, p_k = 35`.
    3. Theorem 3a: shift invariance (`c = 5`), concrete non-identity permutation invariance
       (`π = Equiv.swap (0 : Fin 4) 1` with `π 0 = 1`), and single-readout ring-indexed RoPE identity
       at non-identity wrap `W = 32, pos = 66` with `scale = 1 / 2`.
    4. Theorem 4a on `(L = 8, L_loc = 4, L_glob_own = 2, W = 32)`:
       `winLen 32 (256 - 1) = min 256 32`, exact counts (`denseSlots = 2048, 16384`;
       `kvSlots = 640, 4224`; `kvSlots ≤ denseSlots`), exact ratios `16 / 5` (`≥ 1`) and
       `128 / 33 ∈ (387 / 100, 4)`, strict monotonicity `16 / 5 < 128 / 33`, and `ε = 1 / 10`
       asymptotic threshold witness (4a(d)).
    5. Theorem 5a at `W = 32, pos = 66`: `0 < winLen 32 66 < 67`, `j = 0` absent from `winPos 32 66`,
       and `j = 0` present in `Fin 67`. -/
theorem module20_nonvacuity_witness :
    -- (1) Theorem 1a at W = 32, pos = 66 (strictly non-identity wrap-around + concrete collision j = 3)
    (winLen 32 66 = 32 ∧
     winStart 32 66 = 35 ∧
     (winPos 32 66 ⟨0, by unfold winLen; omega⟩ ≤ 66 ∧
      66 - winPos 32 66 ⟨0, by unfold winLen; omega⟩ < 32) ∧
     Function.Bijective (ringSlot (by omega : 0 < 32) 66) ∧
     (ringSlot (by omega : 0 < 32) 66 ⟨0, by unfold winLen; omega⟩).val = 3 ∧
     (ringSlot (by omega : 0 < 32) 66 ⟨29, by unfold winLen; omega⟩).val = 0 ∧
     (∃! k : Fin (winLen 32 66), winPos 32 66 k = 64) ∧
     (ringSlot (by omega : 0 < 32) 66 ⟨0, by unfold winLen; omega⟩).val =
       winPos 32 66 ⟨0, by unfold winLen; omega⟩ % 32 ∧
     (3 < winPos 32 66 ⟨0, by unfold winLen; omega⟩ ∧
      3 % 32 = (ringSlot (by omega : 0 < 32) 66 ⟨0, by unfold winLen; omega⟩).val ∧
      3 + 32 ≤ winPos 32 66 ⟨0, by unfold winLen; omega⟩ ∧
      3 + 32 ≤ 66)) ∧
    -- (2) Theorem 2a: norm, 2D relative-phase, and P = 2 multi-pair relative-phase
    (dotProduct (rope2D (Real.pi / 3) ![1, 0]) (rope2D (Real.pi / 3) ![1, 0]) = 1 ∧
     dotProduct (rope2D (Real.pi / 3) ![1, 0]) (rope2D (Real.pi / 6) ![0, 1]) =
       dotProduct (rope2D (Real.pi / 3 - Real.pi / 6) ![1, 0]) ![0, 1] ∧
     (∀ (ω : Fin 2 → ℝ) (q k : Fin 2 → (Fin 2 → ℝ)),
       ∑ p : Fin 2, dotProduct (rope2D ((66 : ℝ) * ω p) (q p)) (rope2D ((35 : ℝ) * ω p) (k p)) =
       ∑ p : Fin 2, dotProduct (rope2D (((66 : ℝ) - (35 : ℝ)) * ω p) (q p)) (k p))) ∧
    -- (3) Theorem 3a: shift, non-identity swap permutation, and non-identity ring readout at pos = 66
    ((∀ (s : Fin 4 → ℝ) (v : Fin 4 → (Fin 2 → ℝ)),
        softmaxAttn (fun j => s j + 5) v = softmaxAttn s v) ∧
     (Equiv.swap (0 : Fin 4) 1 0 = 1 ∧
      ∀ (s : Fin 4 → ℝ) (v : Fin 4 → (Fin 2 → ℝ)),
        softmaxAttn (s ∘ Equiv.swap (0 : Fin 4) 1) (v ∘ Equiv.swap (0 : Fin 4) 1) = softmaxAttn s v) ∧
     (∀ (ω : Fin 2 → ℝ) (q : Fin 2 → (Fin 2 → ℝ))
        (k_raw : ℕ → Fin 2 → (Fin 2 → ℝ)) (v_raw : ℕ → (Fin 2 → ℝ)),
        let slotToWin := (Equiv.ofBijective (ringSlot (by omega : 0 < 32) 66)
          (ringBuffer_window_bijection_and_modular_collision_bound (by omega : 0 < 32) 66).2.1).symm
        softmaxAttn
          (fun slot => (1 / 2 : ℝ) * ∑ p : Fin 2, dotProduct (rope2D ((66 : ℝ) * ω p) (q p))
            (rope2D ((winPos 32 66 (slotToWin slot) : ℝ) * ω p) (k_raw (winPos 32 66 (slotToWin slot)) p)))
          (fun slot => v_raw (winPos 32 66 (slotToWin slot))) =
        softmaxAttn
          (fun j => (1 / 2 : ℝ) * ∑ p : Fin 2, dotProduct (rope2D (((66 : ℝ) - (winPos 32 66 j : ℝ)) * ω p) (q p))
            (k_raw (winPos 32 66 j) p))
          (fun j => v_raw (winPos 32 66 j)))) ∧
    -- (4) Theorem 4a on (L = 8, L_loc = 4, L_glob_own = 2, W = 32) + winLen link + ε = 1/10 asymptote
    (winLen 32 (256 - 1) = min 256 32 ∧
     denseSlots 8 256 = 2048 ∧
     kvSlots 4 2 32 256 = 640 ∧
     kvSlots 4 2 32 256 ≤ denseSlots 8 256 ∧
     denseSlots 8 2048 = 16384 ∧
     kvSlots 4 2 32 2048 = 4224 ∧
     kvSlots 4 2 32 2048 ≤ denseSlots 8 2048 ∧
     (1 : ℝ) ≤ (denseSlots 8 256 : ℝ) / (kvSlots 4 2 32 256 : ℝ) ∧
     (denseSlots 8 256 : ℝ) / (kvSlots 4 2 32 256 : ℝ) = (16 : ℝ) / 5 ∧
     (denseSlots 8 2048 : ℝ) / (kvSlots 4 2 32 2048 : ℝ) = (128 : ℝ) / 33 ∧
     (denseSlots 8 256 : ℝ) / (kvSlots 4 2 32 256 : ℝ) <
       (denseSlots 8 2048 : ℝ) / (kvSlots 4 2 32 2048 : ℝ) ∧
     (denseSlots 8 2048 : ℝ) / (kvSlots 4 2 32 2048 : ℝ) < 4 ∧
     (387 : ℝ) / 100 < (denseSlots 8 2048 : ℝ) / (kvSlots 4 2 32 2048 : ℝ) ∧
     (∃ T₀ : ℕ, 32 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
       (4 : ℝ) - 1 / 10 < (denseSlots 8 T : ℝ) / (kvSlots 4 2 32 T : ℝ))) ∧
    -- (5) Theorem 5a at W = 32, pos = 66
    ((0 < winLen 32 66 ∧ winLen 32 66 < 67) ∧
     (∀ k : Fin (winLen 32 66), winPos 32 66 k ≠ 0) ∧
     (∃ idx : Fin 67, idx.val = 0)) := by
  have h1a := ringBuffer_window_bijection_and_modular_collision_bound (by omega : 0 < 32) 66
  have h4a := hybrid_kv_cache_compression_ratio_and_asymptote 8 4 2 32
    (by omega) (by omega) (by omega) (by omega)
  have h5a := sliding_window_eviction_vs_full_prefix_coverage (W := 32) (pos := 66)
    (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let hk0 : Fin (winLen 32 66) := ⟨0, by unfold winLen; omega⟩
    have hcoll3 := h1a.2.2.2.2 hk0 3
      (by simp only [hk0, winPos, winStart, winLen]; decide)
      (by simp only [hk0, ringSlot, winPos, winStart, winLen]; decide)
    exact ⟨by unfold winLen; decide,
           by unfold winStart winLen; decide,
           h1a.1 hk0,
           h1a.2.1,
           by simp only [ringSlot, winPos, winStart, winLen]; decide,
           by simp only [ringSlot, winPos, winStart, winLen]; decide,
           h1a.2.2.1 64 (by omega) (by omega),
           h1a.2.2.2.1 hk0,
           ⟨by simp only [winPos, winStart, winLen]; decide,
            by simp only [ringSlot, winPos, winStart, winLen]; decide,
            hcoll3.1, hcoll3.2⟩⟩
  · refine ⟨?_, rope2D_inner_product_relative_phase_invariance.2.1 _ _ _ _,
        fun ω q k => rope2D_inner_product_relative_phase_invariance.2.2 ω 66 35 q k⟩
    rw [rope2D_inner_product_relative_phase_invariance.1]
    simp [dotProduct, Fin.sum_univ_two]
  · refine ⟨fun s v => softmax_attention_permutation_invariance_and_ring_readout_equiv.1 s v 5,
        ⟨by decide, fun s v =>
          softmax_attention_permutation_invariance_and_ring_readout_equiv.2.1
            (Equiv.swap (0 : Fin 4) 1) s v⟩, ?_⟩
    intro ω q k_raw v_raw
    have h := softmax_attention_permutation_invariance_and_ring_readout_equiv.2.2
      (W := 32) (P := 2) (D := 2) (by omega) 66 ω (1 / 2 : ℝ) q k_raw v_raw
    simpa only [Nat.cast_ofNat] using h
  · have hkv256 : kvSlots 4 2 32 256 = 640 := (h4a.1 256 (by omega)).1
    have hkv2048 : kvSlots 4 2 32 2048 = 4224 := (h4a.1 2048 (by omega)).1
    have hd256 : denseSlots 8 256 = 2048 := by unfold denseSlots; decide
    have hd2048 : denseSlots 8 2048 = 16384 := by unfold denseSlots; decide
    have hr256 : (denseSlots 8 256 : ℝ) / (kvSlots 4 2 32 256 : ℝ) = (16 : ℝ) / 5 := by
      rw [hd256, hkv256]; norm_num
    have hr2048 : (denseSlots 8 2048 : ℝ) / (kvSlots 4 2 32 2048 : ℝ) = (128 : ℝ) / 33 := by
      rw [hd2048, hkv2048]; norm_num
    have hasymp : ∃ T₀ : ℕ, 32 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
        (4 : ℝ) - 1 / 10 < (denseSlots 8 T : ℝ) / (kvSlots 4 2 32 T : ℝ) := by
      obtain ⟨T₀, hT₀, hbound⟩ := h4a.2.2.2 (1 / 10 : ℝ) (by norm_num)
      refine ⟨T₀, hT₀, fun T hT => ?_⟩
      have hb := hbound T hT
      have h82 : (8 : ℝ) / (2 : ℝ) = 4 := by norm_num
      simpa only [Nat.cast_ofNat, h82] using hb
    refine ⟨winLen_pred_eq_min (W := 32) (T := 256) (by omega),
        hd256, hkv256, (h4a.1 256 (by omega)).2,
        hd2048, hkv2048, (h4a.1 2048 (by omega)).2,
        (h4a.2.1 256 (by omega)).1,
        hr256, hr2048,
        h4a.2.2.1 256 2048 (by omega) (by omega),
        by have h := (h4a.2.1 2048 (by omega)).2; norm_num at h; exact h,
        by rw [hr2048]; norm_num,
        hasymp⟩
  · exact ⟨h5a.1, h5a.2.2.1, h5a.2.2.2 0 (by omega)⟩

end NonVacuityWitness

/-! ## Foundation NodeMeta Declarations (Module 20 — 6 Kernel-Checked Theorems, `root := .mathematics`) -/

section RegisteredNodes

def node_ringBuffer_window_bijection_and_modular_collision_bound : NodeMeta :=
  { decl := ``ringBuffer_window_bijection_and_modular_collision_bound,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SLIDING-WINDOW RING-BUFFER INDEX BIJECTION & MODULAR COLLISION BOUND: for 0 < W and any pos, proves active-window range, bijection of ringSlot (winPos % winLen) onto Fin (min (pos + 1) W), unique causal-window coverage, unconditional modulus bridge (ringSlot hW pos k).val = winPos % W, and modular collision lag bound j + W ≤ winPos ≤ pos",
    paper := "Foundation/Rung0_Substrate/RingBufferRoPEKVShareLaws.lean (Module 20, Part 1)" }

def node_rope2D_inner_product_relative_phase_invariance : NodeMeta :=
  { decl := ``rope2D_inner_product_relative_phase_invariance,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "EXACT 2D & MULTI-PAIR RoPE RELATIVE-PHASE INNER-PRODUCT INVARIANCE: rope2D preserves Euclidean norm and satisfies dotProduct (rope2D θ_q q) (rope2D θ_k k) = dotProduct (rope2D (θ_q - θ_k) q) k (and block-diagonal multi-pair sum over frequencies ω)",
    paper := "Foundation/Rung0_Substrate/RingBufferRoPEKVShareLaws.lean (Module 20, Part 2)" }

def node_softmax_attention_permutation_invariance_and_ring_readout_equiv : NodeMeta :=
  { decl := ``softmax_attention_permutation_invariance_and_ring_readout_equiv,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SINGLE-READOUT SOFTMAX ATTENTION PERMUTATION INVARIANCE & RING-INDEXED RoPE IDENTITY: proves shift and bijection invariance of real softmaxAttn, and single-readout equality between ring-slot-indexed absolute-phase RoPE attention (with logit scale) and chronological-window relative-lag RoPE attention",
    paper := "Foundation/Rung0_Substrate/RingBufferRoPEKVShareLaws.lean (Module 20, Part 3)" }

def node_hybrid_kv_cache_compression_ratio_and_asymptote : NodeMeta :=
  { decl := ``hybrid_kv_cache_compression_ratio_and_asymptote,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "HYBRID LOCAL/GLOBAL KV-CACHE SLOT ACCOUNTING & ASYMPTOTIC COMPRESSION RATIO LAW: under 0 < L_glob_own, 0 < L_loc, L_loc + L_glob_own ≤ L, 0 < W ≤ T, proves kvSlots = L_loc*W + L_glob_own*T ≤ denseSlots, ratio bounds 1 ≤ denseSlots/kvSlots < L/L_glob_own, strict monotonicity in T, and ε-threshold approach from below to L/L_glob_own",
    paper := "Foundation/Rung0_Substrate/RingBufferRoPEKVShareLaws.lean (Module 20, Part 4)" }

def node_sliding_window_eviction_vs_full_prefix_coverage : NodeMeta :=
  { decl := ``sliding_window_eviction_vs_full_prefix_coverage,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SLIDING-WINDOW INDEX EVICTION VS. FULL-PREFIX INDEX COVERAGE SEPARATION: for 0 < W ≤ pos, proves 0 < winLen W pos < pos + 1, strict absence of every lag ≥ W index (including j = 0) from the range of winPos W pos, and full coverage of all j ≤ pos by Fin (pos + 1)",
    paper := "Foundation/Rung0_Substrate/RingBufferRoPEKVShareLaws.lean (Module 20, Part 5)" }

def node_module20_nonvacuity_witness : NodeMeta :=
  { decl := ``module20_nonvacuity_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "MODULE 20 NON-VACUITY WITNESS (THEOREMS 1a–5a): instantiates all conjuncts at non-identity wrap W=32 pos=66 (ringSlot 0 = 3, ringSlot 29 = 0, collision j=3), 2D & P=2 RoPE, swap(0,1) permutation & scaled ring readout, (L=8,L_loc=4,L_glob_own=2,W=32) counts & ratios 16/5 and 128/33 ∈ (387/100,4) with ε=1/10 threshold, and j=0 window eviction vs full-prefix coverage",
    paper := "Foundation/Rung0_Substrate/RingBufferRoPEKVShareLaws.lean (Module 20, Part 6)" }

end RegisteredNodes

end Foundation.Rung0.RingBufferRoPEKVShare

#print axioms Foundation.Rung0.RingBufferRoPEKVShare.ringBuffer_window_bijection_and_modular_collision_bound
#print axioms Foundation.Rung0.RingBufferRoPEKVShare.rope2D_inner_product_relative_phase_invariance
#print axioms Foundation.Rung0.RingBufferRoPEKVShare.softmax_attention_permutation_invariance_and_ring_readout_equiv
#print axioms Foundation.Rung0.RingBufferRoPEKVShare.hybrid_kv_cache_compression_ratio_and_asymptote
#print axioms Foundation.Rung0.RingBufferRoPEKVShare.sliding_window_eviction_vs_full_prefix_coverage
#print axioms Foundation.Rung0.RingBufferRoPEKVShare.module20_nonvacuity_witness
