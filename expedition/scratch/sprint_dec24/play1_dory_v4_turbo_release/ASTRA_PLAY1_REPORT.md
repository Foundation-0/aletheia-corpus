# Play 1 release verification | 28 December 2026

**Staged for independent audit. No live changes.** Target [ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4). Public display name **Dory 2.0 4B SphereMap v4-Turbo**.

## LPI-61 decision

The local catalogue ended at v3. The [live list](evidence/models.json) returned 76 models, including six Dory releases. CrystalSpec W4A16 Prototype led Dory downloads at 78. The latest Dory release was v4 LUT4 at `926e5ce65608d505e322b2ad966ad6e0c1857f0d`. Its Hub LFS digest matches the local file, the v4 quantisation manifest and GPU_STRIKE10 `results/inputs.json`.

**Upgrade in place.** The runtime reorders bytes on the device. It changes neither the quantisation basis nor the weights. A second repo would duplicate the checkpoint and split its revision history. The [lineage check](evidence/lineage.log) matched all 43 original payload files against live metadata. The new tree retains the original loader, model, config, evaluation and traces. Only the card, notice and manifest changed among those files.

The lower-case source directory remains intact. The capitalised staging directory has a separate inode on this case-sensitive filesystem. Both weight names share one regular file, 2,949,579,424 bytes, SHA-256 `58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee`. Treat the shared weight file as immutable.

[NVIDIA’s base revision](https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/tree/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be) uses OpenMDW 1.1. CrystalSpec v2 and v4 carry identical LICENSE files. The architecture and configuration code retain Apache 2.0. The local Hub client parsed the staged YAML. Root config declares `dory2` and `Dory2ForCausalLM`. Live download tracking requires a post-upload check.

Both supplied collection IDs resolve to renamed collections. Best in Class (Custom Stack) contains the earlier SphereMap releases. Best in Class (Standard Stack) contains CrystalSpec v2 for Transformers. Neither listed v4. Register this CUDA runtime in Custom Stack only.

## Sealed artifacts

| Tree | Files including SHA256SUMS | Verified | SHA-256 of SHA256SUMS |
|---|---:|---:|---|
| [HF manifest](evidence/hf.SHA256SUMS) | 62 | [61/61](evidence/hf-check.log) | `60ac95a52fe20def6583bf281b1d315de17b02cec6b7e2dfae75afa371dfd578` |
| [GitHub manifest](evidence/github.SHA256SUMS) | 19 | [18/18](evidence/github-check.log) | `e6f7dfa06e63f7eee29f3bb3928f246e4d7559faaf2436f242f1823be3f0b962` |

- HF staging lives at `$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/`. The [verification receipt](../../../../../hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/verification_receipt.json) hashes 60 files. SHA256SUMS also seals that receipt.
- [github_engine_pkg](github_engine_pkg/) contains the same runtime, CLI, tests and requirements. It imports the hash-checked architecture and loader from the local HF snapshot. No weights, binaries, bytecode or symlinks. [Hygiene](evidence/hygiene.log) includes decompressed CSV files and the safetensors header.
- [Strict apros](evidence/prose.log) returned 0 errors and 0 warnings on each README, FINDINGS.md and the [proposed PR body](PR_BODY.md). [Six CPU tests](evidence/cpu.log) passed under each of `-I -B`, `-I -O -B` and `-I -B -W error` with CUDA hidden. The separate [GitHub CLI test](evidence/github-cli.log) also passed a one-token boundary case on GPU.

## RTX 3080 Laptop GPU

[Guard](guard.sh) and [smoke command](smoke.sh) used GPU 0, offline mode, 12 GiB host minimum, idle GPU admission, 900 s timeout and the isolated GPU interpreter. The staged verifier loaded local files only. [Build](evidence/build.log) passed with CUDA 13.4.92, SM 86 and warnings as errors. [SM 80, 89 and 90](evidence/cross-build.log) passed compilation only.

The v4 reference and Turbo produced byte-identical logits for 2 × 128 × 131,072 values, maximum absolute difference **0.0**. Turbo and Suffix-PLD matched **256/256 IDs (100%)**, zero flips and both final caches. The code edit accepted 104/105 proposals across 15 blocks, including a rollback. The ring buffer question had no matches. Separate CLI checks passed [Turbo](evidence/turbo-cli.log) and [Suffix-PLD](evidence/suffix-pld-cli.log) with `--verify-parity`.

| Prompt and mode | tok/s | Hz | Samples | Max gap ms | W | J/tok | tok/J | Wh/run | Peak MiB | °C | Mask |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Reasoning, Turbo | 36.584109 | 100.001765 | 350 | 10.0965 | 72.242866 | 1.974706 | 0.506404 | 0.07021178 | 3962.9375 | 75 | 1028 |
| Reasoning, Suffix-PLD | 36.471012 | 100.000127 | 351 | 10.0741 | 79.585995 | 2.182171 | 0.458259 | 0.07758831 | 3962.9375 | 76 | 4 |
| Code, Turbo | 36.104118 | 100.000868 | 354 | 10.1080 | 73.131455 | 2.025571 | 0.493688 | 0.07202030 | 3984.9375 | 77 | 1028 |
| Code, Suffix-PLD | 69.770676 | 99.998860 | 183 | 10.0909 | 78.362591 | 1.123145 | 0.890357 | 0.03993405 | 3984.9375 | 78 | 4 |

[Full precision](evidence/smoke.json) and [raw trace](evidence/samples.json) cover synchronised decode after capture. Reintegrating linearly interpolated power reproduced each metric. Whole trace 5,025 samples, 99.999699 Hz, largest gap 12.0021 ms. Unknown mask bits 0. The first diagnostic run double-counted reserved memory. Its files are quarantined in `evidence/discarded/`. The final rerun uses NVML v2 used memory directly.

Peak board memory **3.89154 GiB** against the 5.8 GiB limit. Allocator peak 3,538,855,936 bytes. After each prompt `torch.cuda.memory_allocated() == 0`. [Post-exit](evidence/smoke.log) memory 2 MiB. Draft weights use 0 bytes. The target verifier saves 430,424,064 bytes of state.

`UNCONTROLLED_LAPTOP_NOT_CLAIMED`. Board only, excluding CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

### Historical comparison

The [three-mode replay](evidence/replay.log) reproduced the signed-off source summary, SHA-256 `14c870962f0b99e2561dfaadc26e0a520ab3d85193c067b555f53f1c296c51d0`. The source provides RESULTS.md and a parent GPU_STRIKE10_RECEIPT.md in place of REPORT.md. The [source manifest](evidence/source-check.log) verified 76/76. All five staged CUDA translation units match the benchmark byte for byte. The unused alternative header uniform.cuh lost one trailing blank line after the run for Git whitespace checks.

Turbo recorded 36.885 tok/s and 0.5401 tok/J and led the NF4 controls on six axes. Grounded Suffix-PLD recorded 59.458 tok/s and 0.7823 tok/J. Parity across both suites was 2,304/2,304. BF16 supplied teacher logits only in that study. The receipt separates earlier BF16 full-test scores and streamed decode from the paired comparison.

## Publisher dry run

[Complete output](evidence/dry-run.log) and [exit status](evidence/dry-run.rc) show RC 0. All gates passed as ahrazzle.

```bash
"$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --dry-run \
  --type model --repo ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 \
  --dir "$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4" \
  --message "Add v4-Turbo CUDA graphs and verified suffix prompt lookup" \
  --sha256 58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee \
  --collection ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008 \
  --note "Dory 2.0 4B SphereMap v4-Turbo. Greedy CUDA decode with optional zero-weight prompt lookup."
```

## NANO_PUBLISH_PLAY1 commands after audit

These live commands were not executed. The helper uploads to the existing model, registers it in the current flagship collection and checks visibility, config and tracking. Stop if the parent revision changed.

```bash
set -euo pipefail
repo=ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4
test "$(hf models info "$repo" --format json | python3 -I -B -c 'import json,sys;print(json.load(sys.stdin)["sha"])')" = 926e5ce65608d505e322b2ad966ad6e0c1857f0d
"$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" \
  --type model --repo ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 \
  --dir "$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4" \
  --message "Add v4-Turbo CUDA graphs and verified suffix prompt lookup" \
  --sha256 58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee \
  --collection ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008 \
  --note "Dory 2.0 4B SphereMap v4-Turbo. Greedy CUDA decode with optional zero-weight prompt lookup."
hf collections info ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008 --format json | grep -F "$repo"
```

**Open a dedicated ready PR in Moissanite-Labs/kernels.** [Draft 76](https://github.com/Moissanite-Labs/kernels/pull/76) is open at `a6cb587a3d4599da22df871d8bdae943c0aec73d` with [25 passing checks](evidence/checks.json). It tracks 77 experiment files including adaptive depth and historical replay. Keep that draft unchanged so the engine can be reviewed and released independently. The [kernels](evidence/kernels-prs.txt) and [quant](evidence/quant-prs.txt) lists show no separate standalone Turbo PR.

```bash
set -euo pipefail
R="$HOME/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release"
bash "$R/gate.sh"
bash "$R/cpu.sh"
repo=Moissanite-Labs/kernels
branch=feat/dory-v4-turbo-runtime
work=$(mktemp -d)
gh repo clone "$repo" "$work/kernels" -- --depth 1 --branch main
cd "$work/kernels"
git switch -c "$branch"
test ! -e cuda/dory_v4_turbo
cp -a "$R/github_engine_pkg" cuda/dory_v4_turbo
(cd cuda/dory_v4_turbo && cmp SHA256SUMS "$R/evidence/github.SHA256SUMS" && sha256sum -c SHA256SUMS)
git add -- cuda/dory_v4_turbo
test "$(git diff --cached --name-only | wc -l)" -eq 19
git diff --cached --check
git commit -m "Add Dory SphereMap v4-Turbo CUDA decode and suffix verification"
git push -u origin "$branch"
url=$(gh pr create -R "$repo" --base main --head "$branch" --title "Add Dory SphereMap v4-Turbo CUDA runtime and suffix verification" --body-file "$R/PR_BODY.md")
gh pr view "$url" --json body --jq .body > "$work/live-body.md"
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict "$work/live-body.md"
python3 -I -B -c 'import pathlib,sys
draft,live = (pathlib.Path(p).read_text().rstrip("\n") for p in sys.argv[1:])
if draft != live: raise SystemExit("PR body differs")' "$R/PR_BODY.md" "$work/live-body.md"
gh pr checks "$url" --watch
```
