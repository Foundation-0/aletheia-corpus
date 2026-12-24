# Receipt — W6-C / Exploratory Writeup V5

- File: `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V5.md`
- Word count: 2926 (`wc -w`)
- SHA-256: `ba34f480f859273da0548a421f1eaf8b8a29cc4cb94624a8f2aa7a7cd4371c39`
- Bytes: 18,906 · Lines: 108
- Mode: single-pass exploratory narrative for Raz; no review/verification passes
- Sources read in full before writing: V4 writeup, Glimmer Run 2 live-metrics/fix report,
  W6-A depth-phase & spectral-law report, W6-B negative-homeostasis-origin report

## Key sections covered
1. Opening banner — four certified pieces + live 29.78B proof-of-concept
2. Chapter 1 — Live Muse Glimmer 1.5: 312/312 clean sweep, 4.4927 bpw, KL 0.05377 nats, $1.10/13 min H200; Run 2 OCR template-marker exit, 96/96 offline tests, Run 3 live
3. Chapter 2 — Depth falsified (152/152 positive, L=2..12); superposition zero-crossing +0.058 (V=16) → −0.150 (V=512); V=128 zero-decay −0.064 vs heavy-decay +0.038
4. Chapter 3 — Optimizer spectral law at matched norms/steps: Adam 20.77, Momentum 61.74, Muon 2.265; effective rank 3.58 → 14.28; best loss 0.4262
5. Chapter 4 — Negative-feedback controller: gains −0.403 (99.7% tokens) / −0.234 (93.1%) / −0.023 (92.8%); 46/46 matched gaps; 99.74%–99.78% top-1 energy vs 77%–84% tail alignment; Hone-Muon top-1 11.04%
6. Chapter 5 — Puzzle artwork synthesis + next peel (W7-A): RMSNorm2 vs pure MLP Jacobian; isotropic Lyapunov damper vs targeted read-and-erase; 4-bit quantization in V=512 regime
7. Honest ledger — killed / proved / still open
