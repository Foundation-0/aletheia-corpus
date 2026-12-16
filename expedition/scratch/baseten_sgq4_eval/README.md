# LPI-102 • Portal 690

No job or deployment created. The second read-only inventory returned HTTP 200 with zero models, training projects and sandbox instances. Sandbox token issuance succeeded. The sandbox root returned 404. The inference catalog returned 25 entries. No inference calls. The credential is only needed by local probe.py. Never upload that script, study data with answers, or credentials.

## Missing export

Obtain the authenticated BF16 B4 export with tokenizer and checksum manifest. The study's modal_sgq4_v2b1_braid.py deletes arm_merged_hf after generation. PREREG_SGQ4_V2B1_BRAID.json identifies sgq4-v1-checkpoints as the original source of stage1_sft_lora and v2_base_rlvr/final_adapter. The original merge adds 0.20 times A2 and 2.0 times A4 orthogonalized per module against A2 to Qwen/Qwen4-35B-A3B. Source hashes are enforced in model.py. No access to other compute providers was attempted.

Mount the authenticated export as truss/data/b4 and its trusted manifest as truss/data/b4.json. Manifest fields are arm ("B4"), adapters (ordered SHA256 strings for A2 and A4), and files (relative file name to lowercase SHA256, including tokenizer). Verify provenance independently before loading custom code. The local base index lists 113,646,523,896 bytes. The study uses Engram CPU offload. H100 memory fit remains untested.

## Budget gate

[Baseten pricing](https://www.baseten.co/pricing/) lists $0.10833/min for one H100 80 GiB on both dedicated and training compute. No full A100 or L40S price listed. Sandbox pricing covers CPU and memory. Prefer one private inference-only Training Job with a provider-enforced 60-minute maximum including startup, no retries, bounded storage, and cancellation on exit. Dedicated Truss needs explicit deactivation and independent spend protection. Neither launch nor automatic account-level termination was tested. Do not launch until the image digest, export, credit coverage, all-in bound <= $20 and independent stop are verified. Never rely on a Python alarm for the $25 cap.

3,200 completions allow 4,915,200 decode tokens. Full use in 5–12 minutes requires 16,384–6,827 tokens/s. Historical B4 H200 logs show 195,161 tokens over 134.2 s including 69.69 s load. Linear extrapolation at 3,025 tokens/s gives 27.08 minutes plus 1.16 minutes load, or $3.06 at H100 rates before provisioning, hashing, prompt length differences and teardown. This proxy is not an H100 throughput guarantee. A 60-minute enforced allocation costs $6.4998 GPU-only and may end before completion. Without a floor on throughput there is no finite guaranteed completion time.

## Reproduction

Run python prepare.py locally from this folder to regenerate the answer-free subset, prompts and study engine helpers. The split is the first 200 unique record IDs in SHA256 order. One fixed study prompt (first jet) per problem, seeds 690000+8i+j, T=.8, top_p=.95. The requested two actual calls supersede Portal 690's single-run prefix design. The input clamp is shared at 6144 to leave 2048 positions in 8192.

Truss 0.18.49 loaded truss/config.yaml locally. Only the truss folder is serving code. For offline execution use run.py with prompts.jsonl and truss under the study Qwen4 vLLM image. Set LPI102_BOUNDED_JOB=1 only within the externally bounded job after the gates above. The worker checks its eight-target pilot and closes the engine on exit. It does not provision resources or enforce cloud billing. Persist generations.jsonl on a mounted output volume and retrieve before removing the volume. Verify the job is terminal and rerun python probe.py before local scoring.

Run python check.py locally. It takes the exclusive Lean lock internally. It checks every row with the study verifier in pure_init_strict mode and fresh leanchecker, then rejects non-stop finishes. Wilson 95% intervals for pass@1 across all draws are descriptive because draws cluster by target. First-draw and pass@8 intervals use 200 targets. Exact two-sided McNemar tests use paired first-draw and any-of-eight outcomes. Token efficiency counts solved targets per million actual completion tokens. No metrics are defined until all pairs are present.
