# Flagship #4 Publish Receipt — `ahrazzle/SiliSphere-2.0` & `Moissanite-Labs/holosphere#24`

## 1. Hugging Face Release (`ahrazzle/SiliSphere-2.0`)
- **Live URL:** `https://huggingface.co/ahrazzle/SiliSphere-2.0`
- **Commit SHA:** `c9ff0dc1ecf8bef087680e36d5b0e0d55de51eb4`
- **Commit URL:** `https://huggingface.co/ahrazzle/SiliSphere-2.0/commit/c9ff0dc1ecf8bef087680e36d5b0e0d55de51eb4`
- **Visibility & Tracking (`LIVE_CHECK`):** `private=False`, `config=True`, `config_json=True`, `trackDownloads=True`, `untracked_banner=False`
- **Root `config.json` `auto_map`:** `{'AutoConfig': 'modeling_silisphere_v2.HoloSphereV6Config', 'AutoModelForCausalLM': 'modeling_silisphere_v2.HoloSphereV6ForCausalLM'}`
- **Flagship Collection:** `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` (`item_type="model"` added cleanly; 4/4 next-gen flagships complete)
- **Verification:** `sha256sum -c SHA256SUMS` (`9/9 OK`), `run_silisphere2_inference.py --verify --allow-partial-gates --device cpu` (`verify_pass=true`, `syndrome_errors=0`, `sha256sums_verified=9`), `publish_hf_artifact.sh` (`PUBLISH_HF_ARTIFACT_COMPLETE=PASS`)

## 2. Companion GitHub PR (`Moissanite-Labs/holosphere#24`)
- **PR URL:** `https://github.com/Moissanite-Labs/holosphere/pull/24`
- **Branch / Head SHA:** `silisphere-2.0-release` @ `ba42db395b7d55f74e376385a4adaba3589198d6` (`isDraft=false`, `mergeable=MERGEABLE`)
- **CI + CodeQL Status:** `16/16` checks GREEN (`0` failing, `0` cancelled, `0` skipped), including `verify-cpu` (3.11/3.12/3.13), `verify-lean-51` (live Lean 4.36.0 across 51 core + 38 `LoopCDStrang` + 18 `FourierMuxLoopOperators` theorems), `verify-holosphere-v4-monarch2`, `verify-silisphere-v5`, `verify-silisphere-v6`, and `CodeQL`
- **Issues Addressed:** `Closes #14`, `Closes #20`, `Closes #22`, `Refs #23`, `Refs #2`
- **Breakthrough Tracker Update:** `https://github.com/Moissanite-Labs/holosphere/issues/2#issuecomment-7279200293`
- **Policy Compliance:** ZERO internal expedition/swarm IDs, ZERO laptop power/energy claims in GitHub `README.md` / PR body / issue comment, honest `4/5` Law-4 gate disclosure intact, `$HOME/.cache/ship-holosphere-2/` removed cleanly.
