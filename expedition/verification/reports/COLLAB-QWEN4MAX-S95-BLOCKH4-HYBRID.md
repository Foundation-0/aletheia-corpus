# COLLAB-QWEN4MAX-S95-BLOCKH4-HYBRID — Live Weight-Space Diagnosis of `Track S95` Weaver Arms & `ButterflyHead-8+8` Hybrid Design (`opencode-go/qwen4-max`)

- **Date:** 2026-11-25T08:46Z
- **Collaborator:** Alibaba **Qwen 4 Max** (`opencode-go/qwen4-max` via `opencode v2.4.1`, strictly read-only, CPU-only `CUDA_VISIBLE_DEVICES=""`, `0` GPU touch, `PYTHONDONTWRITEBYTECODE=1`)
- **Target:** `Track S95` merged Weaver checkpoints (`weaver_standard_lora` vs `weaver_blockh4_butterfly` vs cached `Qwen2.5-0.5B` base `060db64…`), cross-linked with `Track S104` (Kronecker rank-2 lift & factor-space DPI / FPR-matched `EXP-Δ`)
- **Summary Verdict:** **`DIAGNOSIS_COMPLETE / HYBRID_PROPOSAL_PREREGISTERED`** — Single 25.2s CPU-only pass verified embeddings/norms bit-identical and diagnosed the exact `14.8×` forgetting / `9-vs-34` accuracy split:
  1. **Norm & bf16-ULP annihilation:** LoRA `Σ‖ΔW‖_F = 10.1786` (`2.642%`) vs Butterfly `1.5685` (`0.407%`, **`6.49×` F-norm / `42.1×` energy**); **`81.40%`** of Butterfly's entries fell below `½-ULP` of `W₀` and were zeroed on bf16 release merge (vs `8.73%` for LoRA).
  2. **Orthogonal stiffness:** Cosine similarity between LoRA and Butterfly `ΔW` at L12/L23 is **`0.003–0.019 ≈ 0`** — fixed Walsh–Hadamard factors never rotated into the task-gradient subspace (`1018×` top-16 energy gap at L23.q).
  3. **Minimal budget-matched hybrid (`ButterflyHead-8+8`):** `ΔW = γ·BlockH4Butterfly(S=8) + B_h @ A_h` (`r=8`, exact same `16·(in+out)` param budget) with top-32 right-singular nullspace projection on `A_h`, hard Frobenius cap `‖B_h A_h‖_F ≤ 0.02·‖W₀‖_F`, decoupled LRs (`3e-4` head / `3e-3` butterfly), optional `S104` rank-2 CP-of-Kronecker lift, and preregistered PASS/KILL + tie-break ablation gates.

---

I found two bugs in the spectral diagnostic script—an unpacking error and incorrect key naming—and confirmed the previous audit didn't complete. I'll rewrite it with the correct keys, optimize the SVD calculation, and add the bf16-ULP statistics in a single run.
25.2 s, one command, CPU-only, read-only verified (frozen tensors bit-identical). Cleaning up all scratch now:
# S95 Weight-Space Diagnosis — Weaver Arms, Final Report

**Method:** one 25.2 s CPU-only numpy pass (2 threads, `CUDA_VISIBLE_DEVICES=""`), ΔW = W_arm − W_base on the cached base snapshot `060db64…`, Gram-eigh spectra, bf16-ULP audit. Embeddings, all LayerNorms, final norm **bit-identical** to base in both arms — deltas live exclusively in the 168 targeted projections. All scratch deleted.

## 1. Exact comparison and the 14.8× / 9-vs-34 mechanism

**Whole-model norm budget (24L × 7proj, identical 16·(in+out) param budget per proj):**

| Metric | standard_lora (r16, α32) | blockh4_butterfly (S16) | ratio L/B |
|---|---|---|---|
| Σ‖ΔW‖_F | **10.1786** | **1.5685** | **6.49×** (energy 42.1×) |
| rel ‖ΔW‖_F / ‖W₀‖_F | 2.642% | 0.407% | 6.49× |
| ΔW entries **exactly zero after bf16 merge** (< ½-ULP of W₀) | 8.73% | **81.40%** | — |
| per-layer ‖ΔW‖_F profile | flat 1.95–2.27 | monotone 0.232→0.385 | late-layer only |

**Focus layers (q/o = square 896²; MLP = 4864×896):**

| L.proj | arm | ‖ΔW‖_F | σ_max | σ_max/σ_max(W₀) | stable_rank | top16 E | rank@1e-2 |
|---|---|---|---|---|---|---|---|
| 12.q | LoRA | 0.4633 | 0.2121 | 8.7% | 4.77 | 99.53% | 16+noise |
| 12.q | Bfly | 0.0758 | 0.0080 | 0.33% | 89.05 | 10.11% | 874 |
| 23.q | LoRA | 0.8956 | **0.7187** | **22.1%** | **1.55** | 99.87% | 16 |
| 23.q | Bfly | 0.0889 | 0.0090 | 0.28% | 97.99 | 9.95% | 876 |
| 23.o | LoRA | 0.6109 | 0.4416 | 14.0% | 1.91 | 99.76% | 17 |
| 23.o | Bfly | 0.0993 | 0.0117 | 0.37% | 72.01 | 10.34% | 872 |
| 23.gate | LoRA | 1.2334 | 0.6835 | 8.4% | 3.26 | 99.66% | 16 |
| 23.gate | Bfly | 0.2295 | 0.0188 | 0.23% | 148.51 | 5.83% | 896 |
| 23.down | LoRA | 0.4636 | 0.3131 | 9.2% | 2.19 | 98.22% | 33 |
| 23.down | Bfly | 0.0830 | 0.0052 | 0.15% | 253.68 | 4.89% | 896 |

Your prior butterfly numbers reproduce exactly on MLP (stable 143–254, top16 4.89–6.04%, σ_max 0.005–0.0188); square q/o are slightly sharper (stable 72–98). LoRA σ_17 ≈ 0.0013–0.0068 matches the estimated bf16 merge-noise floor (0.0012–0.0033) — true rank is exactly 16; tails are rounding noise.

**Three exact facts decide the story:**

1. **Spectral concentration → learning.** LoRA puts 98.2–99.9% of energy in ≤16 directions, **top-8 ≥ 83.0% everywhere** (top-4 62–91%). Absolute top-16 energy at L23.q: LoRA 0.8006 vs Bfly 0.000786 = **1018×**. Butterfly's full rank 896 is real but useless: max functional gain ≤ 0.63% of base σ_max. It underfits (9/60) for lack of *aligned gain*, not lack of rank.
2. **Orthogonal stiffness → the directions are wrong, not just small.** Cosine similarity between the two arms' ΔW at L12/L23: **0.003–0.019 ≈ 0**. The Hadamard/permutation middle operator is exactly orthogonal, so the reachable manifold {Σₛ D₂ₛQₛD₁ₛ} can only reweight fixed Walsh–Hadamard directions — it never rotated into the task-gradient subspace LoRA found. Matching LoRA's task gain would require ~7.5× (≈√(896/16)) larger d₁·d₂ products, destroying its spectral flatness. Additionally, **81.4% of butterfly's learned entries fell below ½-ULP and were annihilated by the bf16 release merge** — the released checkpoint is even weaker than the fp32 training-time adapter.
3. **Norm budget → forgetting.** Forgetting tracks energy injected into the base's *dominant* subspace, not param count: base itself is concentrated (L23 stable_rank q=37.8, gate=28.3), and LoRA writes at 4.7–27% of base σ_max directly into that regime → 14.8× ΔNLL. Butterfly writes at 0.10–0.63%, nearly orthogonal to it → minimal drift. 14.8× sits between the F-norm ratio (6.49×) and total-energy ratio (42.1×), far below the concentrated-energy ratio (~370–1000×): NLL damage saturates, but the ordering is unambiguous.

**Verdict:** LoRA = high task-alignment, high base-interference. Butterfly = low interference, near-zero task-alignment. The fix is to decouple the two, not to pick a rank.

## 2. Minimal hybrid: `ButterflyHead-8+8` (S95 × S104)

Per projection, **exact same 16·(in+out) budget**:

```
ΔW = γ · BlockH4Butterfly(S=8)  +  B_h @ A_h        (r = 8)
```

- **Head:** A_h Kaiming-init, B_h zero-init (zero initial drift). After every optimizer step: (a) project A_h ← A_h(I − U₃₂U₃₂ᵀ) onto the complement of W₀'s top-32 right-singular subspace — **reuse the existing `PrivSparseOrthoLinear` `base_subspaces` machinery**, one truncated SVD per proj at init; (b) hard Frobenius cap ‖B_hA_h‖_F ≤ **0.02·‖W₀‖_F** (measured LoRA rel-norms are 1.2–4.5%, so 2% admits ~80% of LoRA's gain and blocks the L23.q 4.48% outlier). Rank 8 is justified by measured top-8 energy ≥ 83%.
- **Decoupled scale/LR:** head lr **3e-4**, wd 0; butterfly lr **3e-3** (10×, compensating 1/√S dilution and the 26–80× σ_max deficit), wd 0.01; clip 1.0, seed 42, 4 epochs, batch 4, max_len 384 unchanged.
- **S104 hooks:** (i) if the head must shrink, replace B_hA_h by the **rank-2 CP-of-Kronecker lift** A₁⊗B₁ + A₂⊗B₂ (896 = 28×32; S104 Thm 11/13 — rank-1 Kronecker is expressivity-obstructed, rank-2 is exact): 3616 vs 14336 params on q/o; (ii) per S104-KRON-03, run concentration/DPI audits on the **factor deltas**, never the merged table; (iii) per S104-EXPD-01, kill gates below are FPR-matched to measured arm values, not arbitrary positives.
- **3080 8 GiB feasibility:** 8.8M fp32 adapter params ≈ 35 MB + 70 MB AdamW; identical forward/checkpointing to current arms → peak well under 3 GiB of the 7893 MiB free; batch can rise to 8.

**Prediction:** head recovers ≥83% of LoRA's update energy in task-aligned directions → **≥34/60**; top-32 nullspace guard + 2% cap keeps dominant-subspace injection near butterfly levels → **ΔNLL_ret ≤ 2× butterfly**. Release-merge survival is guaranteed by the head's large entries (LoRA-like 8.7% ULP-loss, not 81.4%).

## 3. Falsifiable pass/kill for the next GPU run (zone B, same seed/data/epochs)

**PASS — all must hold:**
1. `exact_all5 ≥ 34/60` and `cs03_smuggling_tp ≥` LoRA arm's TP.
2. `ΔNLL_ret ≤ 2 × ΔNLL_ret(bfly)` on the same 16 retention texts (×10000 integer metric).
3. Spectral audit L12/L23 (this same script): head `rank@1e-2 ≤ 10`; total ΔW `top16_energy ≤ 60%`; `σ_max ≤ 0.35` (½ of LoRA L23.q); per-proj rel-‖ΔW‖_F ≤ 2.5%.
4. bf16 merge survival: zero-entry fraction ≤ 35%.
5. Peak VRAM ≤ 7168 MiB; merge-logit diff ≤ 1e-5.

**KILL — any one:**
1. `exact_all5 ≤ 24/60` at epoch 4 (<70% of LoRA → head failed to align; stiffness hypothesis wins).
2. `ΔNLL_ret > 2× bfly` (guard failed).
3. `top16_energy > 60%` or `σ_max > 0.35` at L23 q/o (spectral collapse into LoRA → cap non-binding).
4. Early kill at epoch-2 checkpoint: ΔNLL_ret already > 2× bfly's final value.

**Tie-break ablation (one rerun max):** if KILL-2 fires but score ≥34 → halve β to 0.01 and raise nullspace k 32→64. Still >2× → kill the bounded-head hypothesis and conclude forgetting is rank-driven, not norm-driven.

Scratch state: `/tmp/opencode` clean; zero repo writes, zero GPU touch.
