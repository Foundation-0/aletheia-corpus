# Strike ML-5b · Dory 2.0 4B
- **KG-ML5B-1 — FALSIFIED.** The six-layer prefix passes both bounds. The full model cannot carry this dense residual rotation through the loop at zero runtime cost.
- **KG-ML5B-2 — FALSIFIED.** Both fixed hybrids scored 0/5 joint wins at W4 (≥4 required) and W3. **No-go** for the Moissanite-Labs/quant PR and Stage-2 Dory W4 GPU PPL. Reopen only after a loop-compatible transform clears both gates.
- **Architecture.** The 774 tensors cover 52 layers with 23 gated delta product (GDP) mixers, 23 squared-ReLU MLPs and 6 causal GQA layers. GDP fills the role called Mamba-2 in the brief.
- With residuals xRᵀ, fold each static pre-gain into W diag(γ)Rᵀ, use RW for outputs and ERᵀ for embeddings. GDP internals stay fixed. Each V rotation cancels across three O replicas. The untied head absorbs the final gain.
- All 38 conditioned layers have nonconstant output gates. The first token’s fused state/exit diagonal D has 3,072 distinct entries. RDRᵀ has relative off-diagonal norm 0.9520254263372896. The isolated update errs by 0.37417288519718017 FP64 and 0.37418903832043277 BF16.
- **Unquantized peak relative L2** for KH + QC-5 + V (rotation 101), five 16-token windows and five t₄ probes. Embed uses tokens only. The final norm and 4,096 sampled head rows read the prefix directly.

| Storage | Embed | GDP 0 | MLP 1 | GDP 2 | MLP 3 | GDP 4 | GQA 5 | Head |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| FP64 | 2.653812734742449e-15 | 3.0040036688972186e-15 | 3.0430437704258038e-15 | 3.1834406455445816e-15 | 3.3175825364598298e-15 | 3.6891364630174715e-15 | 3.6893723413707356e-15 | 3.4666637160224185e-15 |
| BF16 | 0.0016715325934833396 | 0.0016634739061619182 | 0.0016741584112125332 | 0.0017662668715474456 | 0.0018877285868452323 | 0.0021833557933705057 | 0.002179918741845678 | 0.0024146478122275394 |
- L5 clears 1e−12 FP64 and 5e−3 BF16. Across fitted seeds the BF16 +V peak was 0.002181460767457355 versus 0.0012639776314802456 for folded identity, relative to native BF16 weights evaluated in FP64.
- **Sequential L0–5.** Fit one R on L0/1/5, transfer to L2/3/4 and propagate without resets. Means over seeds 101, 202, 303, 404, 505. MSE pools 340,131,840 weights after BF16 and symmetric RTN-64 with FP16 scales. L2 is final relative drift.

| Gauge | W3 MSE | W3 tokens | W3 t₄ | W4 MSE | W4 tokens | W4 t₄ |
|---|---:|---:|---:|---:|---:|---:|
| Identity | 1.545268745628642e-05 | 0.3000845405472313 | 0.061832452710299336 | 2.8761740348735562e-06 | 0.12234234051136661 | 0.026155380819217384 |
| Block-64 FWHT | 1.404867951231971e-05 | 0.27805100942984157 | 0.055941623735646394 | 2.5790843792461357e-06 | 0.11565145355144157 | 0.022959058174534926 |
| KH | 1.4053873039388134e-05 | 0.27471377247199075 | 0.05630377994691073 | 2.579298065130959e-06 | 0.11478339909920059 | 0.022973838163535307 |
| KH + QC-5 | 1.248816256897161e-05 | 0.2616594149337898 | 0.054266153048889806 | 2.290627821044594e-06 | 0.10904725200213043 | 0.022343166652861436 |
| KH + QC-5 + V | 1.242020938683667e-05 | 0.26118522979440084 | 0.05424879072359343 | 2.278151433002204e-06 | 0.1086138698271077 | 0.022324253656459226 |
- Both hybrids cleared both MSE floors in 5/5 W4 seeds and 0/5 W3 seeds. Adding token L2 left only 303 and 404 at W4. No W4 seed also cleared t₄. W4 +V paired MSE/token/t₄ gains were 20.79/11.16/14.64% vs identity (need 20/10/10%) and 11.68/5.36/2.82% vs KH (need 10/5/5%).
- **SOP-25.** Of ML-5’s 44.52% W4 reduction, KH supplied 12.16% of saved SSE, QC 85.81% (81.67 percentage points from MLP down alone) and V 2.03%. In ML-5b QC after KH saved 0.32% on GDP inputs and 10.79% on outputs. L0 out improved 31.44%, L2 only 0.12% and L4 worsened 0.02%.
- L0 out and L1 down kept their energy while mean squared group peaks fell 31.50% and 33.55%. The top 1% of KH rows by peak supplied only 1.25% and 1.06% of savings. Column scrambling preserved the +V W4 MSE gain vs KH (11.55%) but t₄ drift rose 0.58%.
- The step-1 gradient ratio ‖S‖F/(√3072 ‖S‖op) rose from 0.036421 at identity to 0.147422 at KH (mean, 4.05×). This supports the spectral-throttle hypothesis. The gains concentrate in fitted projections and extend beyond their most extreme rows.
- **Inkling-2-Mini.** L0 uses pre-norms. Its post-attention depthwise filters differ across all 2,304 channels even up to scale, blocking dense rotation. Later loops also mix channels with elementwise gates. H₂₅₆ ⊗ O₉, seed 101, L0 attention + router + decoded expert 0 only. Adding QC-5 to KH cut W3 MSE 3.7752019738997485e−5 → 2.826841292614017e−5 (25.12%) and W4 6.926851866734968e−6 → 5.1796589407585835e−6 (25.22%).
- **CPU projection.** Median linear estimates for 52 layers were 67.5 s with transfer and 438.8 s with joint fitting. Includes embedding/head rotation and both bit widths. Excludes I/O, folding, packing, adapters and loop repair.
- **R4 3/3 byte-exact parity verified.** Modes `-I -B`, `-I -O -B`, `-I -B -W error` ran in `194.133 s`, `171.711 s`, `182.706 s` (peak `4.999 GiB`, `0` bare asserts, `0` stderr bytes, 100% byte-identical JSON & stdout; modes 1 & 3 exceeded the 180 s aspirational wall target due to 5-seed multi-layer fitting).
- Matching SHA-256 for `results_ml5b.json` `5e594708053121b05f941872fc7c563a4563b2e8c379cbe9b166f21e8e54d018` and stdout `46a7325680332ec329b7d362dadb1e9b778688ab4f68dc0f7c1fbdcbf84ef38a`.
