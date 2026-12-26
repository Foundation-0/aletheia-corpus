# LPI-353 · Dory 2.0 4B CrystalSpec v7 · Stage 2
RTX 3080 Laptop 8 GiB, K-06 guarded. No downloads, paid compute, uploads or pushes. No checkpoint staged.
- **1 PASS for exactness.** For decayed A, S = A + K T (Vᵀ − KᵀA). The 64 × 32 state takes a left projector.
  Max state errors over 23 real GDP layers × 32 prefixes were 2.66e−15 FP64 and 2.38e−6 FP32. BF16 readout max difference was 6.10e−5.
  Sequential → WY median ms across 23 layers was 0.1731 → 0.1753 at M=1 and 2.0840 → 2.2149 at M=32. Peak allocation delta 0 B. Retain sequential.
- **2 PASS for parity and memory.** Stage-1B weights, stable sparse reduction, per-loop KV, four fixed 48-token prompts, lowest-ID ties.
  Repeat and strict mismatches both 0/192. Serial k=4 M=1 verifies every proposal. The one-hot HalfShift pointer rolls forward up to four drafts.
  Across 79 cycles, 1.405 drafts accepted and 2.380 tokens emitted per cycle. No parallel verification speedup.
  Decode / including prefill in tok/s was 54.33 / 44.62 for control and 38.29 / 33.19 for strict. Each timed 188 decode tokens.
  Strict generation used 81.75 W, 2.463 J/tok, 0.4060 tok/J and 0.12863 Wh. Strict phase including control used 0.43088 Wh, peaked at 3.839 GiB and 72 °C.
  Thermal state, ambient temperature, fan curve and dynamic power limits can change NVML measurements. Maximum across phases was 78 °C.
- **3 KILL.** Cached BF16 → H8 FWHT, E8Y G128, row Q1.15 on relu². FP32 embedding and head alone use 3 GiB. Payload was 5.044 GiB.
  WT2 PPL at 256 / 512 / 1024 was 7.0979 / 6.6942 / 8.6839 vs 6.7952 / 6.2828 / 8.2949. All four matched prompt PPLs worsened.
  Zero changed prefix logits on suffix mutations at 16 / 256 / 1024. No candidate weights serialized.
- **4 KILL for promotion.** Stage-1B WT2 M=1 teacher forcing, native k=1 and k=2 probes, velocity ℓ₂−ℓ₁, margin ≥1, T below threshold.
  Fixed k=4 achieved 6.7908 PPL at 54.21 tok/s. Threshold 0 matched every prediction. Nonzero thresholds gave 7.3265–7.3554 at 31.51–40.21 tok/s.
  Only fixed k=4 was Pareto optimal on this grid. Early exits copy loop 2 into skipped slots. No arbitrary-depth extrapolation.
- Three CPU modes matched byte-for-byte. Every phase ended at 0 allocated bytes and 2 MiB post-exit. Expedition had 236 pre-existing weight-like files, zero additions and zero Dory weights.
- [Verdict, traces and hashes](dory2_v7/STAGE2_VERDICT.json) · [Guarded rerun](dory2_v7/run_stage2.sh) · [CPU checks](dory2_v7/verify.sh)
