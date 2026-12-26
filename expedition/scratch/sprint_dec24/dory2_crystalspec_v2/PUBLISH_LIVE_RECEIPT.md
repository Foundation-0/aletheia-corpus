# Dory 2.0-4B CrystalSpec v2 release receipt

- **Status** Held before live upload. Pre-existing workspace checkpoints prevent a literal `WEIGHTS=0` pass. The release added or resized zero workspace weight-format files.
- Hub target `https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-v2`. Hub commit and live `apros` check are pending.
- Build `V2_PARETO_W8_GAUGE`. Tensor payload 3,266,815,232 B (3.042 GiB).
- Main weight SHA-256 `7aebf7282e49a1d4a6a45824789180451a04009e474216f8baf4490edc226838`.
- Four-loop perplexity, WT2 10.29816, C4 19.14160, Math 2.18411, WT2-1024 8.18914. Geometric mean 7.55099.
- Pooled KL 0.05578, top-1 88.50%, generation 12/12, 8K passkey hit/hit, self-spec mismatches 0/64.
- NVML 100.000 Hz (83,305 samples), `UNCONTROLLED_LAPTOP_NOT_CLAIMED`. PyTorch teardown 0 B, `EXIT_VRAM_MIB=2`.
- R4 CPU 3/3 PASS, 0 bare asserts. Local `apros --dupes` 0 failures and 0 warnings. `DRY_RUN_COMPLETE=PASS`.
- `SHA256SUMS` 17/17 verified. Manifest SHA-256 `da6341811b5099bf4b4438cd901d3ea262359b53c7aa1a8a751f01f48f3f2b61`.
