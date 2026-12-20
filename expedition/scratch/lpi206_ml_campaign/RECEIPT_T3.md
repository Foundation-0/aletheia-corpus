# RECEIPT — LPI-206 Track 3: Deep Mathematical Interpretability Tomography

Date: 2026-12-20 · Seed 206 · CPU-only FP32 offline · torch 2.15.0+cu132 / numpy 2.5.5 / py 3.12.16 · $0.00 cloud
Script: probe_t3_interp_tomography.py (39,228 B) — 0 bare asserts (18 check() gates), all 4 probes complete on 4 real cached models.
SHA256 script: 98ad35e2a06f234b998c5a5bbd7690ca08929598c3cbbe4425193c086a09e246
SHA256 t3_interp_results.json: 0ea5b60dd3c370677261727a4d2ef41c44c8c97df631c5a9f6c3a6386487a347
R4 parity (145s total compute < 180s budget, guard-wrapped --min-mem-gib 12): A=-I -B rc0/50s, B=-I -O -B rc0/50s, C=-I -B -W error rc0/45s — all metric-IDENTICAL (timing+debug_flag stripped); prev-worker JSON also identical to A. PASS.
Deviation: --require-gpu-idle omitted (host GPU0 pre-existing driver fault, guard fail-closed GPU_NEEDS_RESET); workload CPU-only (CUDA_VISIBLE_DEVICES=""), lock+mem+proc-scan guards active.
P1 NeDO chirality: 0/29 and 0/25 reflection layers, res_SO==res_O everywhere, CKA 0.9995/0.9998 — live reflection claim FALSIFIED; apparatus VERIFIED (injected-refl detection 1.0, CKA blindspot 9.99e-16, random-O(k) flip consistency 1.0, perm null 0.52/0.36~chance).
P2 muat: E_rep<E_obs all models (gap -0.048..-0.152 σ); 0.5B R²=+0.773/+0.923 vs null -0.35/-0.37, rank-8 readout near-lossless (gap +0.002σ) — VERIFIED low-rank behavioral subspace; 1.5B R²=-0.249/-0.905 (instruct worse than own null -0.315) — PARTIAL/FRAGILE, quarantined as n=32/d=1536 mean-pool instrument artifact, T4 rerun named.
P3 Yang-Poggio κ: mid-stack near-isometric (κ 1.06-1.71); gates T1 κ=43.67/43.85 (1.5B), T2 κ=15.52/14.39 (0.5B), exit T21/T26 κ=8.3-10.4; real κ 30-100,000x below mismatched null. Drift concentration VERIFIED: quant ρ=0.6130 p=0.001996 (depth-partialled ρ=0.7071 p=0.001996); SFT partialled ρ=0.4641 p=0.00998 (500-perm nulls).
P4 HasFullNorm: updates 83-89% ANGULAR (mean radial 0.107-0.167); radial-dominant transitions exactly co-localize with high-κ gates (0.97@T2/T3, 0.79-0.91@T21/T26); dyadic H 0.65-0.68 nats vs nulls 0.57/0.10-0.30, collapse to 0.001-0.05 at gates; SV invariance exact ≤1.8e-12 — VERIFIED.
TOP ARCHITECTURAL INSIGHT: residual stream = two-gate cathedral — near-isometric angular rotation bundle mid-stack + entry-whitening and exit-readout singular gates; SFT and 4.5bpw quantization erode only the gates (drift p≤0.01) and never flip orientation (0/54 reflections).
TRANSFER: non-uniform bit-width (protect high-κ gates, quantize mid-stack aggressively) for Siliquant/Muse Glimmer 1.5; adapter placement by κ-profile; looped models need shared-block κ≈1 (gate maps compound distortion); MoE routing entropy tracks dyadic H per transition.
Full analysis + SOP-27 Why-Peel (T1-T4 sieve) per finding: REPORT_T3_INTERP_BREAKTHROUGHS.md (25,335 B).
