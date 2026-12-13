This updates the quantisation targets in #20. Spending M1 Max unified memory on legacy `Qwen2.5` and `Qwen3` baselines tells us little about the failure modes that actually govern current open-weights models: weight-tied recurrent loops, four-stream doubly-stochastic mixing, hybrid Gated Delta Net (GDN) state drift, and sparse MoE expert banks paired with thin attention-only post-training diffs.

On the Linux workstation, [Moissanite-Labs/siliquant#156](https://github.com/Moissanite-Labs/siliquant/pull/156) (commit `3225be0e261c`, `looped_birkhoff_gdn_certs/`) verified the underlying operators on exact rationals, strict C11 (`16,777,216` mixed cases in `0.426 s`), and Lean 4.36.0 (`38` theorems, zero extra axioms, `leanchecker --fresh LoopCertificates` passing). Those certificates stop at synthetic operators, recurrent stress tests, and fixture bytes; no model weights were downloaded and no live perplexity or KL divergence has been measured. Moving these two tracks onto the M1 Max tests whether the exact mechanisms survive live activations and Apple Silicon runtime constraints.

## Shared rules (carried over from #20)

- Keep branches strictly disjoint (`feat/m1-*`) and place scripts and receipts under dedicated directories (`benchmarks/m1_nanbeige43/`, `benchmarks/m1_qwen4_swift/`). Do not modify or force-push active Linux PRs, including `siliquant#153`, `siliquant#154`, and `siliquant#156`.
- Commit zero model weights or GGUF blobs to git.
- Gate every verification script under `python3 -I -B` with zero bare `assert`s. Log forward KLD, perplexity, Top-1 agreement, live Metal `tok/s`, peak unified RAM, and `powermetrics` watts and J/tok alongside matched-byte baselines.
- If a method fails its kill gate, log the exact obstruction and stop rather than patching thresholds.
- **Public release hold:** Passing a kill gate stages local candidate GGUFs and benchmark receipts only. Do not upload anything to Hugging Face without explicit sign-off.

---

## Track A: `Nanbeige/Nanbeige4.3-3B` (Dual-Loop `PC-WSC` GGUF)

`Nanbeige/Nanbeige4.3-3B` is a `22L × 2` weight-tied looped transformer (`44` effective layers, `3B` non-embedding / `4.17B` total, `8.34 GB` in BF16, `512K` context, `2×`-wide Q-projection GQA with `48` Q heads and `8` KV heads), with untied per-loop KV caches (`cache_idx = loop * 22 + l`) and a mandatory inter-loop `RMSNorm`. Because the full BF16 weights take only `8.34 GB`, the model, calibration buffers, and reference logits fit comfortably inside M1 Max unified memory.

In `siliquant#156`, calibrating tied weights against the joint Dual-Loop Gram $H^{(0)} + \gamma H^{(1)} + a I$ cut synthetic tied-rollout MSE by `46.08%` at 2-bit (`337/1024` vs `625/1024` first-pass, `785/1024` RTN) and `71.11%` at 3-bit (`65/1024` vs `225/1024` first-pass, `233/1024` RTN). On a matched isotropic null (`61/1024` and `13/1024`), however, the gain is exactly `0%`, and repeated passes require scaling the ridge $a$ to keep the fit well-conditioned. Whether real `Nanbeige4.3-3B` activations carry enough cross-loop anisotropy to realise that gain is the live empirical question.

### Steps

1. Branch `feat/m1-nanbeige43-dualloop` on `Moissanite-Labs/siliquant` (read `looped_birkhoff_gdn_certs/` from `#156` as reference; write harness and results under `benchmarks/m1_nanbeige43/`).
2. Run calibration across **both passes** of the `22L × 2` weight-tied loop, preserving untied per-loop KV caches (`cache_idx = loop * 22 + l`) and the inter-loop `RMSNorm`.
3. Accumulate the joint Dual-Loop Gram $H^{(0)} + \gamma H^{(1)} + a I$ (sweeping $\gamma$ and ridge scaling $a$, rather than reusing single-pass defaults) and quantise with `PC-WSC` at 2–3 bpw.
4. Lock **`Q8_0`** on all normalisation layers (including the inter-loop `RMSNorm`) and on any 4-stream Birkhoff / Sinkhorn-Knopp mixing matrices if evaluating looped multi-stream variants. In `siliquant#156`, unprojected 4×4 eight-pass $\ell_\infty$ gain drifts to `1.0642` at INT4 and `1.0666` at INT6 (`1.0078` in bfloat16), whereas a single `Q8_0` half-scale step holds peak row/column sums within `131003/131072` (and non-negative Frobenius projection restores exact unit margins and switched gain `1`).
5. Evaluate at matched byte budgets against:
   - single-pass ($H^{(0)}$-only) `PC-WSC` calibration,
   - RTN and stock `llama.cpp + imatrix`,
   - an isotropic-ridge control.

### Kill gate (Track A)

- Require **`>= 10%` forward KLD reduction** relative to matched-byte single-pass calibration at 2–3 bpw before staging a candidate GGUF. If real activations behave too close to the isotropic null to clear `10%`, document the exact KLD delta and stop.

---

## Track B: `Qwen/Qwen4-35B-A3B` + `ukisai/Swift-Qwen4-35B-A3B` (Frequency-Weighted `PC-WSC` Expert Bank + `100`-Tensor Attention Hot-Swap)

`Qwen/Qwen4-35B-A3B` is a `35B` (`3B`-active) hybrid MoE: `40L = 10 × (3 × GDN + 1 × QSA)`, `256` routed experts (`8` active) plus `1` shared expert per layer (`10,240` routed experts in total), `4`-branch rank-`256` hyper-connections, a `20.5B` L2 `PLE` n-gram table (`40.96 GB` BF16), a `2B` MTP head (`blk.40`), and `1M` context. Reported figures for `ukisai/Swift-Qwen4-35B-A3B` indicate a `-54.2%` median reduction in thinking tokens while differing from base `Qwen4-35B-A3B` in only `100` attention tensors (`60` GDN + `40` QSA), leaving all `811` other tensors (every routed expert, shared expert, PLE table, and MTP weight) byte-identical.

If that byte-identity holds on the actual safetensors, we do not need to quantise the `10,240`-expert bank twice: one frequency-weighted `PC-WSC` pass produces the shared base bank, and swapping only the `100` attention tensors yields paired base and Swift GGUFs. On the `40 × 256` fixture in `siliquant#156`, frequency-weighted allocation hit `3.2499 bpw` (`25,757,040 / 25,757,784` bits) and reduced routed weighted SSE from `3,425,894,400` (uniform 3-bit) to `1,495,007,232`.

### Steps

1. Branch `feat/m1-qwen4-swift-hotswap` on `Moissanite-Labs/siliquant` (write harness and receipts under `benchmarks/m1_qwen4_swift/`). Check unified memory (`sysctl -n hw.memsize`) up front and stream layerwise if on 32 GB (staging the `PLE` n-gram table offloaded or at `IQ4_NL` / `Q4`; upstream reports `+0.0015` KLD for `IQ4_NL` PLE).
2. **Safetensors hash check first:** Compute raw SHA-256 digests for every tensor in `Qwen/Qwen4-35B-A3B` and `ukisai/Swift-Qwen4-35B-A3B` before running any quantisation. Confirm directly on the downloaded files that exactly `100` attention tensors (`60` GDN + `40` QSA) differ and all `811` remaining tensors are byte-identical. If any non-attention tensor differs, report the discrepancy immediately and drop the single-bank hot-swap assumption.
3. **Verify GDN head mapping:** Enforce modulo head indexing `qh = vh % HK` (`HK = 16`, `HV = 32`) across conversion, calibration, and evaluation. Contiguous slicing silently misaligns `30/32` head pairs in `siliquant#156`, whereas modulo indexing yields `0` wrong pairs.
4. **Quantise the `10,240`-expert bank once:** Collect live router activation frequencies on calibration data and run frequency-weighted `PC-WSC` targeting **`~3.25 bpw`** across the routed experts.
5. **Apply precision locks and GDN recurrent guards:**
   - Lock **`Q8_0`** on all `4`-branch rank-`256` hyper-connections, shared experts, and norms.
   - Lock **`Q8_0`** on **Layer 0 GDN** (do not drop Layer 0 GDN to 2-bit; `siliquant#156` shows 2-bit oscillation at Layer 0, whereas 8-bit holds `47/64` drift through step 285).
   - If evaluating quantised GDN recurrent caches/states, enable **store-time GDN error feedback** using live residuals (zero extra persistent state; cuts limiting per-coordinate drift `47×` from `47/64` to `1/64` for $\alpha \in \{63/64, 127/128\}$ at 4-bit and 6-bit in `#156`, though watch for gain clipping: gain `4` clips and diverges at step `54`).
6. **Hot-swap `Swift` attention:** Quantise the `100` differing attention tensors (`60` GDN + `40` QSA) from both base and `ukisai/Swift-Qwen4-35B-A3B` under identical settings, splice each set onto the shared quantised `811`-tensor bank, and build both candidate GGUFs.
7. Benchmark both GGUFs against full-precision reference logits and matched-byte baselines (`llama.cpp + imatrix` and uniform 3-bit) on forward KLD, perplexity, thinking-token length on reasoning prompts, Metal `tok/s`, peak unified RAM, and `powermetrics` W and J/tok.

### Kill gates (Track B)

- **`KLD <= 0.066`** at `~3.25 bpw` on the quantised candidates, **and**
- **`>= 35%` thinking-token cut** on the hot-swapped `Swift` GGUF relative to the quantised base GGUF without accuracy regression.
- Only if both gates pass, stage the local candidate GGUFs and full verification receipts and flag them here for release review; Hugging Face publishing remains held pending explicit sign-off.

---

## Execution order on M1 Max

1. Pull `Moissanite-Labs/siliquant` (including commit `3225be0e261c` from `#156`) and verify the local baseline (`python3 -I -B looped_birkhoff_gdn_certs/verify.py`).
2. Run **Track A (`Nanbeige4.3-3B`)** first because `8.34 GB` BF16 gives fast iteration and tests the Dual-Loop Gram directly against single-pass calibration.
3. Run the **Track B safetensors SHA-256 diff (`100` vs `811`)** in parallel or immediately after; once the `811`-tensor identity is confirmed on real weights, execute the single-pass `~3.25 bpw` expert-bank quantisation and `100`-tensor `Swift` hot-swap.
4. Post exact SHA-256 receipts, KLD/PPL/thinking-token tables, `powermetrics` J/tok numbers, and any obstructions back to this issue (and link the resulting `siliquant` PRs).
