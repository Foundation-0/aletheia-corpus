# Task: Stage M3b — Train, Ablate, Quantize (<=20 MiB INT8), & Verify `aletheia-operator-fingerprint`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only (`CUDA_VISIBLE_DEVICES=""`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`peak RAM < 1.5 GiB`). Keep `WEIGHTS=0` inside `$HOME/Projects/expedition/` (store ALL checkpoints in `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/`). Zero raw `/home/` paths. Do NOT touch `build_operator_corpus.py` or shared ledgers.

## 1. Load Portal-Disjoint M3a Corpus (`779` anchors, `2,379` pairs)
Load `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/data/operator_pairs.jsonl` + `track-s254-aletheia-micromodels/m3_operator_fingerprint/dataset_manifest.json` (`train=1593 / val=322 / test=464`, strictly portal/track disjoint; BM25 lexical null collapses to **`0.2490` overall / `0.0517` hard Law-5 smuggling slice**!).
Fit ALL vocabularies/TF-IDF/projections strictly on **`train` ONLY** (zero val/test leakage!).

## 2. Train & Honestly Ablate 4 Models (`track-s254-aletheia-micromodels/m3_operator_fingerprint/train_operator_fingerprint.py`)
Goal: Learn a compact **`d=64` or `128` unit-sphere mathematical operator embedding** `z = f(text) ∈ S^{d-1}` such that:
- `cos(f(A), f(B))` is **HIGH** for `cross_domain_bridge` positives (same exact mathematical operator despite `0.016` word overlap!), AND
- `cos(f(A), f(C))` is **LOW** for `hard_smuggling_neg` negatives (different operator despite `0.27` word overlap — `17–61×` lexical inversion!) AND `easy_neg`!
Compare 4 models on strictly held-out portal-disjoint `test` (`464` pairs + `155` unseen anchors):
1. **`B0_bm25_tfidf`** (lexical null baseline — reproduces `~0.24` overall / `~0.05` hard-slice AUROC).
2. **`B1_linear_siamese`** (TF-IDF char+word features → learned linear projection to `S^{63}` trained with supervised contrastive / margin loss — strong linear baseline!).
3. **`B2_domain_adversarial_mlp`** (dual-head encoder with **Gradient Reversal / Domain-Adversarial Head** stripping surface domain vocabulary while aligning exact operator class!).
4. **`M3_operator_fingerprint`** (Compact **Multi-Scale Char+Subword CNN / Attention Operator-Structure Encoder + Domain-Adversarial Smuggling Repulsion + Explicit Operator-Class Auxiliary Head**, `~1M–6M` params, `<= 15 MiB` INT8 quantized, `<10 ms` CPU inference!):
   - Jointly trains:
     (a) **Hard-Negative Cosine Contrastive / InfoNCE + Margin Loss** explicitly pushing `hard_smuggling_neg` apart by margin `m >= 0.4`,
     (b) **16-Class Operator Auxiliary Cross-Entropy (`OP01..OP16`)** on train anchors so the embedding captures exact operator geometry,
     (c) **Domain-Invariance Penalty / Lexical-Overlap Decorrelation** penalizing correlation between `cos(z_i, z_j)` and raw lexical Jaccard overlap!
   - Run 3 seeds (`[42, 137, 2026]`) to report mean ± std!

Evaluate ALL 4 models on held-out `test` (`464` pairs, `155` unseen anchors):
- **Overall pair AUROC & PR-AUC** (`bridge` vs all negatives)
- **Hard Law-5 Anti-Smuggling Slice AUROC & F1** (`cross_domain_bridge` vs `hard_smuggling_neg` — where BM25 gets **`0.0517`**!)
- **Unseen Anchor Operator Retrieval (`Recall@1`, `Recall@5`, `MRR` across `155` unseen test anchors)**
- **Lexical Smuggling Correlation Check:** Pearson `r(cos_sim, jaccard_overlap)` on negatives (verify model is NOT fooled by surface word overlap!).

## 3. Strict Law-3 Kill Gates (`KG-1..KG-3`) & INT8 Export
- `KG-1`: Held-out `test` hard-slice (`bridge vs hard_smuggling_neg`) AUROC `>= 0.78` (crushing BM25's `0.0517` by `>= +0.70`!) AND overall AUROC `>= 0.80` AND `Recall@5` beats BM25/TF-IDF clearly. (Honest Law-3 promotion: report exact metrics for all 4 models; promote genuine `val` winner!)
- `KG-2`: Quantized INT8 checkpoint `<= 20 MiB` (`$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/` + `SHA256SUMS`), `WEIGHTS=0` in `expedition/`, CPU p99 inference latency `<= 15 ms` per text (target `<10 ms`), `0` GPU, INT8 vs FP32 cosine parity (`max_abs_err <= 0.03`).
- `KG-3`: `3x -I` PASS (`0` bare `assert`s), `aletheia audit-check --safety-scan` PASS, PLUS R5 controls (shuffled-label null drops hard-slice AUROC near `0.50`; corrupted checkpoint SHA fails fail-closed; live cross-domain bridge vs smuggling pair smoke test!).

## 4. Clean Inference CLI & Final Artifacts
- Write `track-s254-aletheia-micromodels/m3_operator_fingerprint/operator_infer.py` (CPU CLI: `--text-a`, `--text-b` pair scoring OR `--query` retrieval against an index, emits strict JSON with `cosine_sim`, `predicted_op_a`, `predicted_op_b`, `bridge_verdict` ∈ `{EXACT_BRIDGE, SMUGGLING_SUSPECT, UNRELATED, UNCERTAIN}`, `latency_ms`, `model_sha256`).
- Write `test_operator_fingerprint.py` (`3x -I` + R5 controls!), `STAGE_M3_VERDICT.json`, `STAGE_M3_REPORT.md`, and `scratch/M3B_OPERATOR_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with full 4-model test table, params, INT8 size, latency, `KG-1..KG-3`, `3x -I` + `audit-check` results, and SHA-256s.
