# Dory 2.0 4B publishing preflight

The two packed bundles are under `$HOME/hf-releases/dory-2.0-4b-spheremap-v2/`. The audit ran with CUDA masked. Public publishing requires PI sign-off on the final cards and sealed files.

| Check | Evidence | Result |
| --- | --- | --- |
| Stage outside the research workspace | Both model files are regular files in their tier directories, mode `0644` | Pass |
| Weight identity and logical shape | Full-file SHA-256 matches each manifest. Every packed tensor key, dtype and shape matches `configuration_dory2.py` and the local Dory model. Each tier represents 4,116,202,816 parameters and 774 source tensors | Pass |
| Root config and full-repo download | Both root configs identify Dory2 and both cards fetch the whole target repo. The official audit checks both conditions | Pass |
| Base model and licence | Both cards declare `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` and OpenMDW 1.1. The copied `LICENSE` matches the upstream agreement. Both bundles retain the Apache 2.0 licence and upstream notice | Pass |
| Public copy and privacy | Strict duplicate-aware `apros` returned 0 failures and 0 warnings per card. The official audit found zero internal identifiers and zero local paths or credential patterns across the projected bundles | Pass |
| Fixed-point evidence | Both copies record zero bound exceedances across 23 BF16-source MLP down projections after the two-coordinate split. The CUDA smoke test uses floating-point arithmetic | Pass |
| CPU parity | All three isolated modes matched byte for byte. The tests cover real-format synthetic tensors, dense-vs-packed BF16 forward and cached greedy generation, causal NLL, logit agreement and telemetry parser/fallback behaviour. All four Triton variants compiled for `sm_86` on CPU | Pass |
| Python hygiene | The release cache was cleared. The prep and both tier directories have zero bytecode files. An AST scan found zero bare assertions in prep, staged and adjacent release Python sources | Pass |
| Canonical dry-run | Both draft projections passed the root config, licensing, download, privacy, bytecode, SHA-256 coverage and exact weight hash gates. Hub identity resolved to `ahrazzle` | Pass |
| Workspace-wide checkpoint scan | The Dory prep tree has zero weights. The wider workspace already contains 40 `.safetensors` files and 152 `.pt`-named files. No existing files were moved | Open |
| Live RTX 3080 validation | Three isolated workers under the host guard compare the two tiers and CrystalSpec v2 on the same 245 tokens. The harness measures three greedy completions per tier and captures real board telemetry | Pending |
| Live hardware gates | The target is 100 Hz with an 80 Hz minimum, zero unknown clocks bits, peak reserved and sampled board memory below 6 GiB, zero PyTorch allocations after cleanup and below 50 MiB after each worker exits | Pending |
| Final cards and checksums | The finalizer matches both receipt copies, rechecks input hashes, token IDs and trace-derived metrics, then verifies rendered cards and complete checksums with the canonical dry-run | Pending |
| PI sign-off and Hub verification | PI reviews the recorded completions and final cards. After approval and publication, check live visibility, root config, download tracking and the public checksum manifest | Pending |

The draft audit used temporary bundle directories under the release root and hard links to the existing artifacts. It left the draft cards in this directory. The finalizer requires real, matching GPU receipts before writing `README.md` and `SHA256SUMS` to either tier.

| Tier | File bytes | Model SHA-256 |
| --- | ---: | --- |
| `tier1_ane_sm86` | 2,833,826,480 | `3e774a3fd1aaa45c329df690f08748588bcf9820853502697eec2cec049b5957` |
| `tier2_cuda_metal_ih4` | 2,833,853,904 | `3377146a79f1c5d6d32f5d5a4450682f58d6104c5f26f654d1516bb7ce9b2dc9` |

The runner keeps compressed weights resident and materialises projection weights per call. It compares both tiers with each other and with the existing local CrystalSpec v2 checkpoint. The reference includes a merged adaptation. The full BF16 source would leave about 341 MiB before runtime allocations on an 8 GiB device. Live perplexity and energy readings belong only to this short, offline protocol.

[Draft audit log](./publish_draft_audit.log) · [Tier 1 prose receipt](./apros_tier1.log) · [Tier 2 prose receipt](./apros_tier2.log)
