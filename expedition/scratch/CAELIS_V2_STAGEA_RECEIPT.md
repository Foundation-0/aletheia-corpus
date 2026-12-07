# Caelis v1 (`EXP-CONTSPH-V2`) — Phase-A Stage Receipt (`[ready-for-modal]`)

- **Worker:** `caelis-v2-hf-builder` (Assignment `#7174`)
- **Date (UTC):** `2026-12-06`
- **Target Public HF Repo:** `ahrazzle/caelis-v1` (verified 404 zero namespace collision; Apache-2.0 original from-scratch architecture)
- **Cloud Spend (Phase A):** **`$0.00`** (`0` live Modal jobs launched; `--profile ahraz-arifuddin` verified idle: `app_count=0`, `container_count=0`; `mlabs` untouched & blocked with exit `2`)
- **Strict H4 Status (`0`-Claude):** Co-design via `qwen/qwen4-max` (`$HOME/Projects/expedition/scratch/caelis_codesign_qwen_extracted.md`) + blinded RO pre-spend audit via `vibe` (`mistral-large-4-0`, `$HOME/Projects/expedition/scratch/caelis_h4_final2_vibe_extracted.md`) -> **`VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 0)`** (`0` Claude models/CLIs anywhere).

---

## 1. Breakthrough Summary (CPU + Pure-`Init` Lean `4.36.0`)

`Caelis-v1` breaks Stage-1 `Continuum-SiliSphere`'s `0.6104` 1-WL pairwise associativity wall (`+0.3396` on `E1`) using **`174,999` parameters** (`0.175M`, zero positional embeddings) across three relational triangle stages:
1. **Layer-0 Existential 2-Hop Triangle Lift (`existential_2hop_triangle_lift`):** Task-agnostic, $S_L$-equivariant, $SO(d)$-invariant bilinear edge contractions (`c_out`, `c_shs`, `c_sht`) passed through odd saturating `tanh(2 * sum_k ...)` and a SwiGLU conjunction stem (`252 -> 64 -> 32`).
2. **Two Spherical 3-Body Cayley-Menger Blocks (`CaelisBlock` + `CayleyTriangleEdgeUpdate`):** Exact factored batched-GEMM contractions over $\det G_{ijk} = (1 - g_{ij}^2) + 2 g_{ij}(g_{ik} g_{kj}) - g_{ik}^2 - g_{kj}^2 \ge 0$ and cyclic triple product $p_{ijk} = g_{ij} g_{jk} g_{ki}$ (zero 5D tensor materialisation), skew-symmetric rank-4 Woodbury-Cayley transport (`CayleyWoodburyR4`), Walsh-Hadamard isotropic mixing, and a gated node-plus-edge spherical readout (`node_readout_alpha`).

| Gate / Benchmark | Threshold | Phase-A Verified Result | Status |
| :--- | :---: | :---: | :---: |
| **`K1`: `E1` OOD (3 seeds: `101, 202, 303`)** | `>= 0.92` (target `>= 0.95`) | **`0.9500` mean** (`0.9500`, `0.9750`, `0.9250`; drift `0.000000`, `r_eff = 6.22–6.92`) | **CPU PASS (stretch hit)** |
| **`K1`: `E2` Geometric OOD** | `>= 0.99` | **`1.0000`** (`val_id=1.0000`, drift `0.000000`, `r_eff=6.28`) | **CPU PASS** |
| **`K1`: `E3` Signed-Cycle OOD** | `>= 0.99` | **`1.0000`** (`val_id=1.0000`, drift `0.000000`, `r_eff=6.36`) | **CPU PASS** |
| **`K1`: Overall OOD Mean (`E1–E3`)** | `>= 0.95` | **`0.9833`** (Stage-1 pairwise baseline was `0.8701`) | **CPU PASS** |
| **`K1`: `E4a` Shuffled-Label Null** | `<= 0.35` | **`0.1083`** (zero label leakage) | **CPU PASS** |
| **`K2`: FP32 $SO(8)$ + Positive-Scale Drift** | `<= 1e-5` | **`8.34e-7`** max logit drift over 32 Haar $Q \in SO(8)$ + scale trials | **PASS** |
| **`K2`: Pure-`Init` Lean `4.36.0` Theory** | `0` axioms, `0` warns, `RC=0` | **`177 / 177` literal `[]` axioms**, `0` warnings, `packages=[]`, `leanchecker --fresh RC=0` (`2/2`) | **PASS** |
| **`K3`: `B0` / `B1` / `B2` (`google/gemma-4-E2B-it`) + NVML** | Live GPU + real NVML | Ready for Phase B (`train_caelis_modal.py --dry-run` & `--cpu-selftest` PASS; worst-case L4 `$0.333 <= $2.50`) | **STAGED (`[GO-MODAL]`)** |
| **`K4`: Live `tools/caelis_interpose.py` + Ablation** | Rotated sep `True`, drift `<= 1e-5` | **`+0.1760` margin (`True`, drift `<= 5.39e-9`)** vs cosine **`-0.2672` (`False`, drift `1.1916`)**; live 996-node `epistemic_rag.sqlite` query `< 3s` | **PASS** |

---

## 2. Build-in-Public PR, HF Staging & Audit Verifications

- **Public GitHub PR (`Foundation-0/continuum`):**
  - **PR URL:** https://github.com/Foundation-0/continuum/pull/42 (`feat/caelis-v1-cayley-triangle @ 058b6540ce5b6c28c7bc8850d9bf4e5b6f943a8c`, `21` files add-only, `MERGE_TREE_MAIN=CLEAN`, `MERGE_TREE_PR41=CLEAN`, `0` duplicate `codeql.yml`).
  - **Breakthrough Tracker `#21` Comment:** https://github.com/Foundation-0/continuum/issues/21#issuecomment-7461836459
  - **CI Workflow:** `.github/workflows/verify-caelis.yml` (SHA-pinned Lean `4.36.0` cached tarball + 3-mode Python test suite + live `verify_caelis.py` + `sha256sum -c SHA256SUMS`).
  - **Ledgers Updated:** `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, and `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (`aletheia audit-check PASS`).
- **HF Release Skeleton (`$HOME/hf-releases/caelis-v1/`):**
  - `publish_hf_artifact.sh --type model --repo ahrazzle/caelis-v1 --dir $HOME/hf-releases/caelis-v1 --dry-run` -> **ALL 8 GATES PASS (`DRY_RUN_COMPLETE=PASS`)**: `GATE_ROOT_CONFIG`, `GATE_LICENSE`, `GATE_README_FETCH`, `GATE_NO_PYCACHE`, `GATE_LEAK_SCAN`, `GATE_INTERNAL_IDS`, `GATE_SHA256SUMS`, `GATE_SHA256SUMS_COMPLETE` (`apros`-polished card, verbatim NVML disclaimer, `0` internal IDs).
- **Hygiene & Determinism:**
  - `tests/test_caelis_v1.py`: **`10/10` PASS** across `-I -B`, `-I -O -B`, `-I -B -W error`.
  - `studies/caelis-v1/SHA256SUMS`: **`19/19 OK`**, `WEIGHTS=0`, `PYCACHE=0`, `0 .lake/`.
  - `aletheia audit-check` PASS on `studies/caelis-v1` (with `--safety-scan --lean-audit --allow-project-import CaelisCayleyTriangle`), `tools/caelis_interpose.py`, and `cartography/UPSTREAM_PR_QUEUE.md`.

---

## 3. Exact Cryptographic Digests (SHA-256)

| File | SHA-256 |
| :--- | :--- |
| `$HOME/Projects/expedition/studies/caelis-v1/PREREGISTRATION.md` | `61a2f5e8a8aab788dd1f7245dfb307b1423422488c63080f20769a15846737ce` |
| `$HOME/Projects/expedition/studies/caelis-v1/prereg_caelis_v1.json` | `ca9f93086da80a381a2f7ff3cc3a1782afd0faa90a076272f1caac21f548082a` |
| `$HOME/Projects/expedition/studies/caelis-v1/lean/CaelisCayleyTriangle.lean` | `f2ad377f1716d73bc8270af973214695b130c0e9bea4124608553dd7caad83fe` |
| `$HOME/Projects/expedition/studies/caelis-v1/lean/VerifyAxioms.lean` | `d1fbe3748fb728d9e52ba2055ac4bfe87caf4aeb191204b4c75374a8886db0ba` |
| `$HOME/Projects/expedition/studies/caelis-v1/lean_verification_receipt.json` | `e0ef4447e2280e7ab16ac1be10211c8d318ea9bb6d8572eecec254b90d1bc301` |
| `$HOME/Projects/expedition/studies/caelis-v1/caelis/configuration_caelis.py` | `8f6014473bd376d0bc0b36454d3c2761c931a19d7a6713106e57446874d87daf` |
| `$HOME/Projects/expedition/studies/caelis-v1/caelis/modeling_caelis.py` | `d442daf000efef4c2baf021ce0f0d7e507b0c3335636e9b9d65baf482fc88cd2` |
| `$HOME/Projects/expedition/studies/caelis-v1/caelis/caelis_interpose.py` | `a30d58d1990acda382d411a20f25f3b7764f88c1971cfce0c787c2e5b9c9099b` |
| `$HOME/Projects/expedition/studies/caelis-v1/caelis/benchmarks.py` | `323f920ee4ec291dcbc00d8bedd0d533c2f43c5bc2c276983e52e5aa9f4dc92a` |
| `$HOME/Projects/expedition/studies/caelis-v1/train_caelis_modal.py` | `7a22c27bb2fcdd19513bbb9c19cf2b29d9b1221ecb22f60588c3658bd194528f` |
| `$HOME/Projects/expedition/studies/caelis-v1/tests/test_caelis_v1.py` | `3762e34432b6c7001dcc25e07b1f3caa1d7c782eb418f135edb049974940409b` |
| `$HOME/Projects/expedition/studies/caelis-v1/cpu_smoke_results.json` | `676ff054e1a5b874c5b274e295ce5246e77d942bc7981a7be1c477abe2adef25` |
| `$HOME/Projects/expedition/studies/caelis-v1/SHA256SUMS` | `ed444bb73a8dd35d2f580576771e56bdc82df47014ac9bb4e2e6734571c9cf57` |
| `$HOME/Projects/expedition/tools/caelis_interpose.py` | `d930002abb3858140900173f3a42b987b0c52bc899898d2fbff4a46269c5a41f` |
| `$HOME/Projects/expedition/scratch/caelis_v1_h4_clearance.json` | `cdfe47a1c4c3515f2e183910ec21b5d49b98e5a0cbcce2e3e2cfbe01d565017c` |
| `$HOME/hf-releases/caelis-v1/README.md` | `0479903fb29cbaca854ec2868ac9d553f4bdfaff3a10b2286e1ab86e94157b5b` |
| `$HOME/hf-releases/caelis-v1/SHA256SUMS` | `4ff24e0ff34b5b4dcd491fec9cde093a2e831ea03b4bf9f3fae6df375d40a508` |

---

## 4. Exact Phase-B Launch Command (HOLD Until `@coordinator` Posts `[GO-MODAL]`)

- **Profile:** `--profile ahraz-arifuddin` ONLY (NEVER `mlabs`).
- **GPU & Worst-Case Cap:** `L4` (`$0.80/hr`, `timeout_s=1500` -> `$0.333` worst-case, estimated `~$0.08–$0.15` actual, hard cap `<= $2.50`).

```bash
"$HOME/.local/share/uv/tools/modal/bin/python" -I -B \
  "$HOME/Projects/expedition/studies/caelis-v1/train_caelis_modal.py" \
  --profile ahraz-arifuddin \
  --gpu L4 \
  --timeout-s 1500 \
  --budget-cap-usd 2.50 \
  --n-layers 2 \
  --epochs 45 \
  --seeds 101 202 303 \
  --b2-model-id google/gemma-4-E2B-it \
  --export-dir "$HOME/hf-releases/caelis-v1" \
  --h4-clearance-receipt "$HOME/Projects/expedition/scratch/caelis_v1_h4_clearance.json" \
  --execute-live \
  --confirm-live-spend
```
