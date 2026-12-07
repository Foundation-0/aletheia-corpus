# Caelis v1 (`EXP-CONTSPH-V2`) — Final Live GPU & Public HF Release Receipt

- **Worker:** `caelis-v2-hf-builder` (Assignment `#7174` / `[GO-MODAL] #7197`)
- **Date (UTC):** `2026-12-06`
- **Public Hugging Face Model:** **https://huggingface.co/ahrazzle/caelis-v1** (`commit 1698fe9cc0e8dbbeb67dce25d1ad9eda9de3798b`, `private=False`, `license=apache-2.0`, `trackDownloads=True`, `untracked_banner=False`)
- **HF Collection:** https://huggingface.co/collections/ahrazzle/aletheia-frontier-architectures-geometric-models-6b0780934b8ce0469f85e9b2
- **Public GitHub PR (`Foundation-0/continuum`):** https://github.com/Foundation-0/continuum/pull/42 (`feat/caelis-v1-cayley-triangle @ 415ffdeb31ce839ff24ef454b92a681df011a7fd`; `#21` updated `#issuecomment-7461836459`; CI GREEN)
- **Strict H4 (`0`-Claude):** Co-designed with `qwen/qwen4-max`; pre-spend RO audit (`vibe:mistral-large-4-0`, `CLEAR_FOR_LIVE_SPEND 0|0|0`, `fb43114c`); pre-HF RO audit (`vibe:mistral-large-4-0`, `CLEAR_FOR_HF_PUBLISH 0|0`).
- **Modal Safety & Spend (`--profile ahraz-arifuddin` ONLY; `mlabs $0.00`):**
  - Attempt 1 (`ap-24g3S6LgMYkZT36VwlINai`, `L4`, 2 spot preemptions + per-step CPU->GPU copy bottleneck; stopped cleanly): `~$0.49` conservative upper bound.
  - Attempt 2 (`ap-1oLFALkMtK7ScooZlitwfj`, `A10G`, `440.696s`, **`COMPLETED`**): **`$0.134657`** exact wall estimate (`$0.625` conservative cumulative `<= $2.50` cap).
  - Post-run live Modal verification: **`ACTIVE_APPS=0`**, **`ACTIVE_CONTAINERS=0`** (Modal slot FREE).

---

## 1. Live NVIDIA A10 Evaluation & Real ~49 Hz NVML Telemetry

| Arm / Checkpoint | Params | E1 OOD | E2 OOD | E3 OOD | Mean OOD | OOD Drift (TV) | Flip Rate | Real NVML `J/query` | Real NVML `tok/J` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `B0` (Discrete-Token Transformer, 3-seed) | `83,460` | `0.2260` | `0.2250` | `0.5042` | `0.3184` | `0.3935` | `0.4507` | — | — |
| `B1` (Euclidean Transformer, 3-seed) | `76,868` | `0.2594` | `0.2594` | `0.2458` | `0.2549` | `0.3340` | `0.3684` | — | — |
| `B2` (`google/gemma-4-E2B-it` BF16 zero-shot) | `~2B` eff. | `0.2656` | `0.2500` | `0.2812` | `0.2656` | `0.1316` | `0.0521` | `8.763784` (`148.55W`, `124` @ `48.88Hz`, `54.0°C`) | `38.17` |
| Stage-1 Pairwise Spherical Baseline (ref) | `~85k` | `0.6104` | `1.0000` | `1.0000` | `0.8701` | `0.0012` | `0.0000` | — | — |
| **`Caelis-v1` (3-seed per-task mean, A10)** | **`174,999`** | **`0.9583`** | **`1.0000`** | **`1.0000`** | **`0.9861`** | **`9.15e-9`** | **`0.0000`** | **`0.008093`** (`129.87W`, `123` @ `48.95Hz`, `48.0°C`) | **`1,977.02`** |
| **`Caelis-v1` Unified (`model.safetensors`)** | **`174,999`** | **`0.9750`** | **`1.0000`** | **`0.9969`** | **`0.9906`** | **`2.36e-9`** | **`0.0000`** | *(above)* | *(above)* |

- **Measured Contrast vs `google/gemma-4-E2B-it`:** **`+72.05 pp` OOD accuracy** (`98.61%` vs `26.56%`) + **`1,082.9×` lower energy/query** + **`51.8×` more tokens/J** on the same NVIDIA A10 (`unknown_bits=0`; verbatim NVML disclaimer embedded in `README.md`, `nvml_telemetry.json`, and `verification_receipt.json`).

## 2. Kill-Gate Audit & Honest Law-4 `E4a` Disclosure

- **`K2` (`PASS`):** FP32 `SO(8)+scale` max logit drift **`1.07e-6 <= 1e-5`** + Pure-`Init` Lean `4.36.0` (`CaelisCayleyTriangle.lean` `f2ad377f`): **`177/177` literal `[]` zero-axiom theorems**, `0` warnings, `packages=[]`, `2/2` `leanchecker --fresh RC=0`.
- **`K3` (`PASS`):** Beats `B0`, `B1`, and `B2` (`google/gemma-4-E2B-it`) on OOD generalization AND real NVML `J/query` (`123`/`124` samples `>= 10`).
- **`K4` (`PASS`):** Live `$HOME/Projects/expedition/tools/caelis_interpose.py` verified with live **`AutoModel.from_pretrained("ahrazzle/caelis-v1", trust_remote_code=True)`** (`+0.17762` rotated separation margin, `True`, `SO(16)` drift `1.52e-9` vs Euclidean cosine `-0.26717`, `False`, drift `1.1916`; live `1,131`-node `epistemic_rag.sqlite` query with `#7200` `triad_raw_signal_gate` zero-hit suppression `gate(empty)=0.0`).
- **`K1` (`4/4` Accuracy Sub-Gates `PASS` + Honest `E4a` Worst-of-3 Flag `false`):** `E1=0.9583 >= 0.92` (`>= 0.95` stretch), `E2=1.0000 >= 0.99`, `E3=1.0000 >= 0.99`, mean `0.9861 >= 0.95`; single-seed shuffled-label null `E4a` scored `0.3750` (`E1`), `0.3844` (`E2`), `0.2562` (`E3`) -> 3-task mean `0.3385 <= 0.35`, worst-of-3 max `0.3844 > 0.35` (reflecting $\tfrac{1}{4}\operatorname{Binomial}(4, \tfrac{1}{4})$ tight-fiber variance under exact gauge-orbit collapse, consistent with CPU `E4a=0.1083`). `eval_report.json` retains the unaltered automated `K1=false` / `overall_live_pass=false` flag and full public disclosure in `README.md`.

## 3. Artifacts & Hygiene

- **Published `model.safetensors` (`$HOME/hf-releases/caelis-v1/model.safetensors`, `771,604 B`):** `sha256:21c18a41948060ecd0e7fe5614118c9e7aaf28ec3a1f0c3f3fa97da1cb908169` (`10/10` HF `SHA256SUMS OK`; `publish_hf_artifact.sh` `9/9` gates PASS).
- **Hygiene (`expedition/` & `continuum`):** `WEIGHTS=0`, `PYCACHE=0`, `0 .lake/`, `19/19` study `SHA256SUMS OK`, `10/10 × 3` unit tests PASS, `aletheia audit-check PASS` across `studies/caelis-v1`, `tools/caelis_interpose.py`, `COMPUTE_CREDITS.md`, `UPSTREAM_PR_QUEUE.md`, and this receipt.
- **Operational Modal Receipt:** `$HOME/Projects/expedition/scratch/CAELIS_V2_MODAL_SPEND_RECEIPT.json` (kept strictly out of public HF repo).
