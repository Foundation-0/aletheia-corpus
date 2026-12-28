# NANO EXCAVATION RECEIPT — GitHub user `jschmied` (deep pass, SOP-9/10/18)

Date: 2026-12-27 · Mode: read-only (`gh api`, local clones) · Zero external GitHub writes performed.
Artifacts: `jschmied_repos_full.json`, `slrn_compare/*.json`, `INTERPOSE_JSCHMIED_DEEP.json` (this directory).

## 1. Repo inventory (19 public repos)
Relevant targets all exist: `slrn` (own repo, Python), `HKV` ("HorizonKV"), `TensorFold` (Zig), `TFQ`.
Rest: DGX Spark/GB10 setup + inference recipes (deepseek-moe-gb10, qwen38-flash-next-gb10, vllm/flashinfer/exllamav3
forks), pi-subagent-toolbudget, Qwen chat templates, misc forks (indi-allsky, gwtmockito, iban-commons).

## 2. SOP-9: slrn priority branches — KEY FINDING
`gh api repos/jschmied/slrn/compare/main...<branch>` for all four targets:

| Branch | ahead_by | behind_by | status |
|---|---|---|---|
| adapter-stage1-interface | 0 | 272 | behind |
| adapter-stage2-kv-format | 0 | 117 | behind |
| adapter-stage2-kv-transplant | 0 | 117 | behind |
| adapter-stage2-kv-workspace | 0 | 116 | behind |

All four branch tips are **strict ancestors of `main`** — zero unique commits/files. The branch names are stale
labels; 100% of their work is merged into `main` (main tip `2a6284b`, "README: current status from the atlas").
The corresponding design docs live on main as `docs/adapter-stage2-kv-{format,transplant,workspace}.md` and code in
`slrn/adapter/stage2_kv_{format,transplant,workspace}/` (+ `p3_kv/`).

### How slrn represents KV-transplant (Step 4b/4c, frozen Qwen2.5-1.5B, d=1536, 28 layers, GB10)
- **Carrier:** the all-28-layer `(K, V)` at the final `Answer:` colon (physical index 65), extracted with **zero
  `lm_head` call, zero decoded word** (`slrn/adapter/stage2_kv_transplant/inference.py`: `extract_prefix_kv`,
  `slice_slot_kv`, `run_suffix_with_kv`, `check_kv_replay_identities`).
- **Mechanism:** shifted-RoPE K/V extraction + `DynamicCache` suffix re-run with the transplanted K/V spliced at a
  physical slot index (slot 44); block-10 donor-state injection via pinned frozen `RES-RECON.safetensors`
  (SHA256-pinned); bytewise provenance hashing (`carrier_hashes`, `_slot_row_hash`) of every carrier tensor.
- **Format:** raw HF cache tensors, not a custom cartridge format. No serialization format beyond `.npz` receipts.
- **Cross-executor alignment:** Hop 1 and Hop 2 are the *same frozen backbone* — no cross-executor (different-model)
  alignment is attempted or needed in the registered design.

### O(d) gauge alignment / Procrustes / shared canonical basis — OPEN
Grep across `docs/`, `slrn/`: **zero** hits for Procrustes / gauge / canonical-basis / orthogonal-alignment in the
adapter or KV-transplant code/docs. The only adjacent math is in `docs/priority-a.md`: an orthogonal polar factor
of `YᵀX` (Procrustes-style projection) for adapter fitting, citing a "geometric extraction gauge" paper — but this
is a single-adapter fit, **not** a shared canonical basis across executors/cartridges. **Verdict: the O(d) gauge /
Procrustes / cross-executor canonical-basis problem is explicitly left open in slrn.**

## 3. HKV vs ashhart/HKV — FORK, not independent convergence
`jschmied/HKV` → parent `ashhart/HKV` (API-confirmed `fork: true`). Compare `ashhart/HKV main...jschmied:main`:
**ahead_by 0, behind_by 13, 0 files** — the fork main is strictly behind upstream. README's own install line points
to `github.com/ashhart/HKV.git`. Operator set (tiered KV offload, NVMe/RAM auto-tiering, SBOX-8 super-boxes,
AES-256-GCM session encryption, Zig `hkv_native.zig`, MLX + Torch/CUDA/ROCm MLA, vLLM connector) is entirely
upstream ashhart work. Upstream commit history includes author "Jürgen Schmied" — jschmied is an upstream
contributor. **Law-4 accounting: no novelty in the fork; prior art = ashhart/HKV.**

## 4. TensorFold & TFQ — FORKS, no cross-pollination found
- `jschmied/TensorFold` → parent `ashhart/TensorFold`; compare: **ahead_by 0, behind_by 19088, 0 files**.
- `jschmied/TFQ` → parent `ashhart/TFQ`; compare: **ahead_by 0, behind_by 83, 0 files**.
- TFQ operators (upstream): 2D randomized FWHT-128 on 128×128 tiles + Viterbi encoding vs fixed 16 KiB Gaussian
  codebook (`pw_v3_tables.bin`), 3/4/5-bit TFQ3, TFQ4-E8P 8D lattice (2.001 bpw), optional Hessian-LDLQ calibration,
  bit-exact Metal/CUDA speculative decoding, Zig/Metal/CUDA (`sm_80+`) targets.
- **Zero mentions of SphereMap / EquiQuant / M1 Max Metal kernel cross-references** in slrn, HKV, TensorFold, TFQ
  (case-insensitive grep). **Zero open PRs** on all four repos.

## 5. SOP-19 interposition gate (`INTERPOSE_JSCHMIED_DEEP.json`)
Domain-stripped bare operators → pillar hits:
- `architecture_silicon` — HIT, score 5 (fast_transform_fourier_hadamard ×2, hardware_memory_sparsity ×2,
  recurrent_loop_state_transport ×1) → archive: Tracks S164/S156b/S126/S189 (HoloSphere-V5, HoloEmit, SiliSphere).
- `optimization_quantization` — HIT, score 2 (convex_covering_packing ×2: codebook/quantization terms) → Tracks
  S77/S67/S31/S175d (siliquant, BlockH4).
- `verification_swarm` — HIT, score 1 (eval_governance_efficiency).
- bio_connectome / historical_heritage / physical_engineering / pure_math_formal — no hit.

## 6. Suggestions for PI review (logged only, NOT submitted)
- slrn `adapter-stage2-kv-*` branches are stale ancestors of main; consider deleting or retagging to avoid
  duplicate-branch confusion in future SOP-9 passes.
- slrn KV-transplant docs themselves flag an unresolved claim boundary: the colon K/V carrier may encode both bank
  and query (selection-localization unresolved, `docs/adapter-stage2-kv-transplant.md` "Claim boundary #4888").
- No bug fixes identified during this read-only pass.

## 7. Cleanup
`/tmp/jschmied_deep` (slrn, hkv, tfold, tfq clones) deleted after receipt write. No comments, issues, or PRs
opened on any repository.
