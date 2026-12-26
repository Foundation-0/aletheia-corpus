# W8-A · LPI-210 · 2026-12-20
[Report](SOP27_WHY_PEEL_W8A_MINIMAL_FINGERPRINTS.md) · [JSON](w8a_results.json) · [Script](scripts/probe_w8a_minimal_input_fingerprints.py)
CPU offline. Five checkpoints, three lineages, 64 items × two frames, ten pairs, nine depths plus full middle.
Guarded R4 PASS. Wall times including guard were 31.528 s (-I -B), 33.102 s (-I -O -B), 30.394 s (-I -B -W error).
All three 4,734,099-byte JSON files matched via cmp. AST bare asserts = 0. Seed 2100801.
JSON SHA-256 `c8da2ba31f0485462675cb65e6c68c11fd21d8b8ee603542fe824a89c77030d1`
Script SHA-256 `f44fbd12d341340010d4ae4cf60614621605e251a7587f3bd6d639eee4f094cb`
Verified middle weights, cell aggregation, all sample and middle deltas and permutation p reconstruction.
Framed raw MLP ΔCKA positive 7/7 cross-family pairs, ΔmKNN negative 7/7. Mean +0.003310 / −0.004406.
Mean tail-16 MLP ΔCKA −0.001448. Bare raw ΔCKA −0.000166. Universal alignment is FALSE_BEDROCK_SUSPECT.
Causal role of signed opposition and optimizer is OPEN_BOUNDARY. Null uses 200 stimulus permutations.
```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B scripts/probe_w8a_minimal_input_fingerprints.py
```
