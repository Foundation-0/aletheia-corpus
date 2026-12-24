# W18-GAP1 receipt — Savant 4M sweep (2026-12-20, read-only)
MATH: math0 100 open/174 merged; continuum 9 open/67 merged; 25 named items: 17 captured, 5 external, 3 stranded.
STRANDED MATH (3): DAZE artifact-3 exact Z/Q (verify 4009b887…); DAZE hint 51 Lean thms (0ece75ca…); holospheric-recursion synthesis (e2eecf75…).
CAPTURED MATH: #293 DAZE π-wall; #197+#90 DAZE current; #180 prime-mirror (main); #298/#299 Budnitz; #299 Collatz/K64/matmul; #240 Belyi (main), #210/#268; #291/#294/#295/#296 Hasse–Weil; #284/#286 BSD; #287 holospheric walls.
ML: W18-A5C/L24-27 gate-value/0.35-1.00 clip -> quant#205; W18-A/D -> interp#36; Glimmer M1 runbook -> glimmer main.
STRANDED ML (2 PR bundles): Value-Brake paper -> interp papers/ (paper.tex cd847fb8…, staged unpushed); LXE triage -> stack research/ (d72da00d…).
EXTERNAL UPSTREAM (no PR): q4x Cholesky bug; qfnx stale cache; cops Lean-112 coverage; murph audit; ml-wave A-D findings.
HF BLUEPRINTS (Muse Glimmer 1.5 30B, 29.78B exact census); consumer win: first stock-runtime 8/16/24 GB path for a 30B VLM, ≥20% KL cut at matched bytes:
1) GGUF stock llama.cpp/Ollama/LM Studio: 19.15 GB 5.5bpw -> ~18.7 GiB peak (24GB); 13.93 GB 4.0bpw -> ~13.7 GiB (16GB); 6.96 GB 2.0bpw -> ~7.0 GiB (8GB text-only).
2) vLLM compressed-tensors W4A16 (GPTQ g128): 20.0 GB -> ~19.7 GiB (24GB); 14.7 GB -> ~14.7 GiB (16GB).
3) MLX mixed 4/6/8-bit g64: 20.4 GB -> ~24.1 GiB (32GB unified); 14.0 GB 3/4/6-bit -> ~15.2 GiB (16GB unified).
INSIDE STANDARD FORMAT: exact G1/G2/Dv folds, PC-WSC Hessian imatrix, pure-Q Pareto bit mix, 0.35-1.00 W_down clip, DRQ codes, K/V BF16 (338 MiB).
FALSIFIABLE GATE: matched bytes ±0.5%; KL ours/naive ≤0.80 (CI<0.90); ≤1pp math/code loss; tok/s ≥0.95x. Measured 2-bit KL 0.6176->0.1269 (B), 0.6362->0.1254 (I).
COMPUTE: shared 1M-token calibration H200 1-1.5h ($5-8) or M1 Max 8-14h ($0); evals H200 6-8h ($10-20); total $15-28 (or $8 with local calibration).
REPORT: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18GAP1_UNCAPTURED_AND_HF_BLUEPRINT.md
