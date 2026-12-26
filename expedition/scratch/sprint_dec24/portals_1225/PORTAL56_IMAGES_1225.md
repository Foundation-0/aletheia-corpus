# Portals 5 & 6 — Raw T0 Transcription of `share/12-25/{0,1,2,3}.jpeg`

## Portal 5: `0.jpeg` (Standalone)
- Exact text:
  - `Worked for 8s >`
  - `The exact value is`
  - `\pi! = \Gamma(\pi + 1) = \int_0^\infty t^\pi e^{-t}\,dt`
  - `Its decimal representation begins with`
  - `\pi! = 7.1880827289760327020821943451247587...`
- Initial bare-operator links (`LPI-356`, `LPI-358`, `LPI-360`, `continuum` `x/\pi`):
  - Unique log-convex (Bohr-Mollerup) analytic continuation of discrete factorial $n!$ via Mellin transform of exponential equilibrium decay $e^{-t}$.
  - Unit ball volume denominator $\Gamma(d/2+1)$: at $d = 2\pi$, $V_{2\pi} = \pi^\pi / \pi!$. Direct twin to $\varphi! = \Gamma(\varphi+1)$ in `phi-keystone`.

## Portal 6: `1.jpeg`, `2.jpeg`, `3.jpeg` (Grouped)
### `1.jpeg` — Spinor (`Zero-RMSNorm`) vs Standard ViT (`WT-RelViT`) vs Upgraded Fused `Hybrid-ConvViT`
- **Go 9x9 (`32 KiB`):** `poincare_h3` 1900.1 (20ms EqClk, 2.79m) / `mobius_s2` 2144.3 (1Ks, 1-15 B+9.5 vs KataGo b18) vs ViT 2003.4 (1Ks, 0-16 vs b18, 2.73m) vs Hybrid 1800.6 (20ms EqClk) / 2199.1 (1Ks, 0-16 vs b18, 4.86m). Verdict: Spinor crushes ViT (+141), beats fused Hybrid by +99.5 EqClk & holds the ONLY b18 win (Hybrid still +55 on 1Ks).
- **Hex 9x9 (`32 KiB`):** `poincare_h3` 2415.8 (EqClk OFF, 95-1, 2097.6 1Ks, 2.80m) / `mobius_ptx` 96-0 +VC & 4-12 pure-NN vs KataHex b28 vs ViT 2044.6 (1Ks OFF) / 2299.0 (+VC, 2.99m) vs Hybrid 2296.3 (EqClk OFF, 94-2) / 2097.6 (1Ks) / 96-0 +VC / 3-13 b28 (4.59m). Verdict: Spinor wins outright (+119.5 EqClk OFF, 0.0 tie 1Ks & 96-0 +VC, #1 pure-NN vs b28, faster train & infer).
- **Hex 11x11 (`32 KiB`):** `poincare_h3` 1919.3 (1Ks OFF) / 2048.7 (+VC) / 3-13 +VC & 1-15 OFF vs b28 (5.29m) vs ViT (no Loxo2D) vs Hybrid 1909.2 (1Ks OFF) / 1952.5 (+VC) / 0-16 vs b28 (8.78m). Verdict: Spinor wins (1Ks, +96.2 EqClk +VC, 3-13 vs 0-16 b28, +9% faster; Hybrid +38.5 on EqClk OFF).
- **Chess (`60 KiB`):** `mobius_ptx` 2746.9 (6.5m fused, 991K/s) — `poincare_ptx` running now vs ViT 2656.4 (7.52m) vs Hybrid 2679.0 (unfused; fused `hybrid_ptx` running now). Verdict: Spinor crushes 60K ViT (+90.5) — even beats 130K ViT (2743.1) in <1/2 the bytes.
- **Chess (`130 KiB`):** `mobius_ptx` 2840.4 (9.9m fused, 946K/s) — `poincare_ptx` running now vs ViT 2743.1 (12.02m) vs Hybrid 2816.4 (fused `hybrid_ptx`, 821K/s, 9.4m). Verdict: Spinor crushes ViT (+97.3) & beats fused Hybrid (+24.0, +31.2 SL, faster).
- **Size Ladder (`16K, 32K Chess, 130K Go/Hex, 256K Chess`):** Queued next (~25 min away).

### `2.jpeg` — Core Action/Transform Minimization Formula
$$a^* = \arg\min_{a \in \mathcal{A}} \mathcal{J}(T_a(x))$$

### `3.jpeg` — Alternative Memory Algebras, `O(1)` Long-Context & Gradient-Free Continual Learning (`0.5B-1.5B` -> `30-35B Qwen4 / Glimmer 1.5` in C++/CUDA `Basalt` fork)
1. **Recurrent Memory Algebra & Symmetries:**
   - Lifting `no-op` into $O(5)$ ($\det = -1$) solves non-abelian $S_5$ state-tracking at $L=512$ with `100%` accuracy (`3/3` seeds) vs `0-27%` for `DeltaNet` and `3.5-6.2%` for `GRU`.
   - Proved the *many-to-one* failure mode of `Double-Sided Delta` $(I - vv^\top)A(I - kk^\top)$ (`-7.6 pp`), replacing it with an exact block UT `Householder-WY` kernel ($T = (I + \operatorname{strict\_tril}(BKK^\top))^{-1} B$, verified to `fp64 <= 2e-14`) — beating `ALiBi` by `-44.5 PPL` (`213.7` vs `258.2`) on a `60.6M`-token one-shot test (`30M` scale).
2. **$O(1)$ Context Window Management (`Qwen2.5-0.5B / 1.5B`):**
   - Stack: `Ring-KV` (`256+4` sinks) + `PointerSlotMemory` + 2-layer `FullCausalConv5` (`RF=9`) + `128 B` Bloom spill guard (`6.53%` FPR at theoretical saturation $n^* \approx 177$).
   - At `1.5B` (`bs=8, L=32K`): `128x` smaller KV cache (`58.7 MB` vs `7.52 GB`), `3.62x` lower peak VRAM (`3.45` vs `12.47 GB`), `4.37x` faster decode (`1093` vs `250 tok/s`), and `0 / 32,768` false triggers on clean prose ($\Delta\text{PPL} = +0.000000$).
3. **Gradient-Free Continual Learning ($P_\perp$ vs `Online-TTT LoRA`):**
   - `Online-TTT LoRA` under a Frobenius trust-region clamp ($\le 0.50$) completely blocks point-fact edits (`0% / 0%`, `5-6 s`).
   - Closed-form nullspace projection $P_\perp$ ($\lambda = c \cdot \overline{\operatorname{diag}}(X_p X_p^\top)$) writes in `0.2 s` (`25-27x` faster): `100%` direct recall, `39-44%` unseen paraphrases, with a mapped single-layer capacity ceiling (`~6` facts on `0.5B`, `~12-18` on `1.5B`).
