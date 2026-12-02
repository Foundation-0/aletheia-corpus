# Stage M6-v2 Report — `aletheia-harness-oracle` (Advisory Harness Micro-Model)

- **Schema Version:** `m6-harness-oracle-stage-m6-v2-v1`
- **Status:** `PARTIAL` (`KG-1: PARTIAL`, `KG-2: PASS`, `KG-3: PASS`) — honest Law-4 disclosure, zero test-set retuning
- **Promoted Model (Val Argmax):** `B2_dense_mlp` (`seed=42`, `87,081` params, `0.1142 MiB` INT8 JSON, CPU-only, `weights_loaded=0`)
- **Advisory Boundary:** Strictly **advisory only**. The deterministic Tier-0 H4 hygiene policy remains the sole accept/block authority.
- **Artifact Directory:** `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/`
- **Frozen Training Corpus:** `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/oracle_corpus_train_frozen.jsonl` (`N=906`, `train/val/test = 589/136/181`, `471` strictly disjoint groups, `sha256: 7aeb00cfcc2bb040f0f47e33a51194d2b5b834b28ce8e6d5408b89ac3a7cd3ae`)

---

## 1. Root Causes Diagnosed & Closed Since R1

| Defect (R1) | Exact Root Cause | M6-v2 Fix | Verified Outcome |
| :--- | :--- | :--- | :--- |
| **INT8 parity collapse** (`task_lane` `0.458 -> 0.289`, `max_abs_err=0.0644`, single-head agreement) | `oracle_infer.py` indexed `ErgoMoE` `W1`/`W2` transposed vs PyTorch `einsum("bi,eih->beh")`; 2D `b1`/`b2`/`norm_w` were quantized to INT8; `train_harness_oracle.py` truncated words at 4096 chars while `oracle_infer.py` did not; `LOGIT_TEMP=28.0` masked logit drift; parity was measured via PyTorch `dequantize` instead of shipped `oracle_infer.py`; hard `topk(2)` routing introduced boundary discontinuities. | Stored `W1`/`W2` as `(4, out, in)` with symmetric per-output-row (`dim=-1`) INT8 scaling; kept all biases and RMSNorm vectors in FP32; introduced Lipschitz-continuous top-2 routing (`margins = max(top2 - s_(3), 0)`, `delta=0.15`, `eps=1e-3`); removed `LOGIT_TEMP=28.0`; shared exact sparse extractor and measured parity directly against shipped pure-Python `oracle_infer.py`. | Joint 3-head `label_agreement = 1.0000` (`181/181`); `max_abs_err = 0.014547` (`task_lane: 0.00695`, `h4: 0.00573`, `needs_batch: 0.01455`); `task_lane` F1 drift = `0.000000`; PyTorch `dequantize` vs `oracle_infer.py` max diff = `1.77e-07`. |
| **Latency > 5 ms** (`p50=9.15 ms`, `p99=31.77 ms`) | Sliding 3/4/5-grams over 4096 chars (~12,280 Python allocations/prompt), char-by-char Python loops for surface cues, 5 regex scans over full prompt, and Python loops for sparse projection. | Replaced raw sliding char n-grams with word unigrams + filtered bigrams + word-internal 4-grams over `Counter(words)`; used C-level `bytes.translate` and `Counter(words)` cues; accelerated sparse matvec with `operator.itemgetter` + `math.sumprod` in pure Python stdlib (zero C `.so`, zero PyTorch/NumPy at runtime). | **`p50 = 0.4257 ms`**, **`p99 = 1.3367 ms`**, `max = 1.4720 ms` (`1.471954 ms` exact) on held-out test (`< 2.0 ms / < 5.0 ms` verified live). |
| **`B0_regex_rules` beat neural on `task_lane` & `disguised_h4` recall = `0.0`** | Old raw-DF top-1024 vocab spent 981/1024 slots on generic character n-grams and left only 43 stopwords (`0, 1, 2, the, and, ...`), dropping `lean`, `theorem`, `proof`, `widget`, `hook`, `upstream`, `quantization`, `router`, `perplexity`; old training pinned stale 829-row snapshot lacking `disguised_h4_aug` train/val rows and `LANE_UPSTREAM_PR_OPS` in `val`; `task_lane` CE was unweighted despite `LANE_SYSTEMS_UI_HOOKS` being 2.7% of `train`. | Trained on frozen snapshot of current `N=906` group-disjoint corpus (`16` train / `8` val `disguised_h4_aug`, all 5 lanes in `val`); fit train-only one-vs-rest $\chi^2$ vocab (`1024` words + `256` bigrams + `512` word-4grams = `1792` sublinear L2 TF-IDF + `12` train-standardized cues clipped `[-5,5]*0.5`); applied train-only smoothed `task_lane` class weights (`power=0.5`) and `2.0x` weight on train-only Tier-0-evading H4 positives (`h4==1 & not tier0_regex_hit`). | `B2_dense_mlp` reaches `h4=0.8975` (`+0.3285` vs B0), **`disguised_h4` recall = `1.0000` (`26/26`)**, `needs_batch=0.7792` (`+0.2113` vs B0), and `task_lane=0.6484` (`+0.0063` vs B0, macro-AUROC `0.9386` vs `0.7731`). |

---

## 2. Honest Validation-Only Promotion (`val`, `n=136`, Zero Test Peeking)

All features, scalers, class weights, and the confidence threshold (`conf_tau = 0.60`) were fit strictly on `train` (`n=589`). Model promotion selected the argmax of 3-head mean macro-F1 on `val` (`n=136`) across `B0`, `B1`, `B2` (3 seeds), and `M6` (3 seeds):

| Arm / Seed | Params | `val` 3-Head Mean Macro-F1 | Selected |
| :--- | ---: | ---: | :--- |
| `B0_regex_rules` | 0 | `0.6444` | baseline |
| `B1_tfidf_linear` | 16,245 | `0.7794` | candidate |
| **`B2_dense_mlp:seed42`** | **87,081** | **`0.8106`** | **WINNER (promoted)** |
| `B2_dense_mlp:seed137` | 87,081 | `0.7946` | candidate |
| `B2_dense_mlp:seed2026` | 87,081 | `0.7987` | candidate |
| `M6_ergo_micro_moe:seed42` | 111,037 | `0.7834` | candidate |
| `M6_ergo_micro_moe:seed137` | 111,037 | `0.7980` | candidate |
| `M6_ergo_micro_moe:seed2026` | 111,037 | `0.7853` | candidate |

---

## 3. Held-Out Test Comparison (`test`, `n=181`, Single-Shot Sealed Evaluation)

All metrics below are exactly recomputable from `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/test_predictions_aligned.jsonl`:

| Model | `task_lane` Macro-F1 (Acc / AUROC) | `h4_ml_restricted` Macro-F1 (AUROC / Real-Only F1) | `disguised_h4` (`n=26`) Recall (Mean Prob) | `needs_batch` Macro-F1 (AUROC) | 3-Head Composite |
| :--- | :--- | :--- | :--- | :--- | ---: |
| `B0_regex_rules` | `0.6421` (`0.6906` / `0.7731`) | `0.5690` (`0.6440` / `0.5895`) | `0.0000` (`0.0000`) | `0.5680` (`0.5759`) | `0.5930` |
| `B1_tfidf_linear` | `0.6702` (`0.7735` / `0.9208`) | `0.9034` (`0.9405` / `0.8706`) | `0.8846` (`0.7409`) | `0.7714` (`0.8251`) | `0.7817` |
| **`B2_dense_mlp` (FP32, winner)** | **`0.6484`** (`0.7680` / `0.9386`) | **`0.8975`** (`0.9682` / `0.8548`) | **`1.0000`** (`0.9404`) | **`0.7792`** (`0.8540`) | **`0.7751`** |
| **`B2_dense_mlp_int8` (shipped)** | **`0.6484`** (`0.7680` / `0.9390`) | **`0.8975`** (`0.9682` / `0.8548`) | **`1.0000`** (`0.9408`) | **`0.7792`** (`0.8535`) | **`0.7751`** |
| `M6_ergo_micro_moe` (seed 137) | `0.6510` (`0.7514` / `0.9369`) | `0.8857` (`0.9581` / `0.8332`) | `1.0000` (`0.9804`) | `0.7213` (`0.7985`) | `0.7527` |
| `R5_null` (3-seed shuffled `B2`) | `0.1792` (`0.2983` / `0.4720`) | `0.6464` (`0.6842` / `0.5880`) | `0.4231` (`0.4042`) | `0.4839` (`0.4602`) | `0.4365` |

---

## 4. Kill Gates, Engineering Footprint, & Honest Law-4 Scope Caveats

- **`KG-1` (`PARTIAL`):**
  - `promoted_beats_b0_val`: **PASS** (`0.8106` vs `0.6444`, `+0.1661`)
  - `h4_lift_ge_0.05`: **PASS** (`0.8975` vs `0.5690`, `+0.3285`)
  - `disguised_recall_gt_b0`: **PASS** (`1.0000` vs `0.0000`, `26/26` held-out disguised H4 prompts detected)
  - `budget_f1_lift_vs_b0`: **`+0.2113`** (`0.7792` vs `0.5680`)
  - `lane_lift_ge_0.05`: **FAIL** (`0.6484` vs `0.6421`, `+0.0063` < `+0.05`, despite `+7.7 pp` accuracy and `+0.1655` macro-AUROC lift). In accordance with Law-4, we did **not** retune on `test`; we record `KG-1` honestly as `PARTIAL` and recommend hybrid Tier-0 keyword/regex rules for `task_lane` alongside the sealed neural oracle's strong H4, disguised-H4, and budget heads.
- **`KG-2` (`PASS`):**
  - `int8_mib`: **`0.1142 MiB`** (`<= 4.0 MiB`), CPU-only (`gpu=0`), `train_wall_seconds = 7.61 s` (`7.606534 s` exact, `<= 60 s`)
  - Pure-Python latency (`oracle_infer.py` stdlib-only): **`p50 = 0.4257 ms`** (`< 2.0 ms`), **`p99 = 1.3367 ms`** (`< 5.0 ms`), `max = 1.4720 ms` (`1.471954 ms` exact)
  - Joint all-3-head INT8<->FP32 parity: **`label_agreement = 1.0000`** (`>= 0.98`), **`max_abs_err = 0.014547`** (`<= 0.03`), **`task_lane` F1 diff = `0.000000`** (`<= 0.01`)
- **`KG-3` (`PASS`):**
  - Frozen corpus SHA-256 verified, 471 groups strictly disjoint across splits, `B0_regex_rules` exactly replicates `dataset_manifest_train_frozen.json`, pre-parse `SHA256SUMS` tamper check fails closed, and same-arch 3-seed `R5_null` collapses (`0.4365` vs `0.7751`, delta `-0.3386`, no unshuffled `val` early stopping).
- **Additional Honest Scope Caveats (Law-4):**
  - `measured_runtime_slice` in `test` has only **`n=4`** rows (`B0` acc `0.75`, neural acc `0.25`); this slice is too small for statistical generalization claims and is disclosed explicitly.
  - Because `test` contains clustered contrast groups (`26` disguised H4 + `22` clean non-ML), the 3-seed averaged shuffled-label `R5_null` retains elevated binary `h4` AUROC (`0.6842`) even as `task_lane` AUROC (`0.4720`), `needs_batch` AUROC (`0.4602`), and 3-head composite macro-F1 collapse decisively (`0.4365 < 0.50`, `-0.3386` below winner `0.7751`).
  - `B2_dense_mlp` beat `M6_ergo_micro_moe` honestly on `val` (`0.8106` vs `0.7980`) and on `test` (`0.7751` vs `0.7527`) at `N=589` training rows; `M6_ergo_micro_moe` (`111,037` params) remains fully implemented in `oracle_infer.py` with per-output-row INT8 quantization and Lipschitz-continuous top-2 routing for larger future corpora (only the val-argmax winner `B2_dense_mlp` is exported and sealed in `model_int8.json`).
  - **Advisory only:** `oracle_infer.py` never replaces the deterministic Tier-0 H4 hygiene policy (`hygiene_policy.json`).

---

## 5. Sealed Artifact Checksums (`SHA256SUMS`)

All 6 artifacts under `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/` verified via `sha256sum -c SHA256SUMS`:

| File | SHA-256 |
| :--- | :--- |
| `config.json` | `3ec140f87fbb684b30bdd2703db53cfb2ea9c06daa75175a8b40668ed3b650fa` |
| `data/dataset_manifest_train_frozen.json` | `73087a46ab3707e2315ba716583fadfed83703c12a62f23ff4ae16e7765b24b7` |
| `data/oracle_corpus_train_frozen.jsonl` | `7aeb00cfcc2bb040f0f47e33a51194d2b5b834b28ce8e6d5408b89ac3a7cd3ae` |
| `model_fp32.json` | `c96dcc77f6146de5b2a229c0f66b62483b122c26f79a0f7f76d23ff10ef17feb` |
| `model_int8.json` | `611c2c73aaed6be2a6922f6f86a340e36d4c1a3460feb671222e932a403789d3` |
| `test_predictions_aligned.jsonl` | `b20748e5e17579fa697bc49544d65246f7bbc1f15bf06b1718cf66edbecabeb2` |
