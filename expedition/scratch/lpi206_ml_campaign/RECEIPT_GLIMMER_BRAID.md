# Muse Glimmer 1.5 — local preflight PASS
Branch `feat/dyadic-pcwsc-schur-cathedral` clean, ahead one.
Commit `3b824ddf4a2fbe337f473e3249075c9971e340b6`
Normalized PC-WSC, batched dyadic Schur search, DRQ-inspired BF16 refit, 5-bit layers 0/1/2/50/51.
Synthetic error 1.43276036 → 1.25517762 (−12.39%), KL 0.01025809 → 0.00890591 (−13.18%).
Dyadic drift 0. Walsh-128 excluded for drift 0.01505494 and error 1.55623615.
Custom siliglimmer-cathedral-v1 sharded safetensors, 4.49267683 raw bpw, BF16 loader.
Prior small Muse reload matched parameter hashes and generated from text and image.
Private target `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` after full-model gates.
R4 A/B/C each 12+8 passed, 60/60 total, 3 identical probes, zero warnings or failures.
Hygiene clean, bare asserts 0, WEIGHTS=0.
Hub check and h200.sh --dry-run PASS. Live evaluation and upload pending.
One H200 at $5/hour for ≤90 min, $7.50 compute cap. Prep $0.00, Claude 0, Neon 0.
No push or submission. Coordinator command after push
```bash
bash scripts/h200.sh 3b824ddf4a2fbe337f473e3249075c9971e340b6 --submit
```
