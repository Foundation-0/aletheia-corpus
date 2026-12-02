# STAGE M4 REPORT — `aletheia-steelman-lens` (Track S254 / EXP-Q122, Stage M4b)

- **Date:** 2026-12-01 · **Device:** CPU-only · **Retrain:** ZERO (seal of frozen M4b verdict) · **WEIGHTS=0 / ELF=0** in `expedition/`
- **Model:** dual-stream shared-trunk lens, two heads (L2 fault diagnosis, L5 scope integrity) + abstain head. Advisory only.
- **Corpus (frozen M4a):** 2943 rows · train/val/test = 1913/441/589 · origins real_expedition 2683 / controlled_contrast 260 · 1422 strictly split-disjoint groups · global (claim,evidence) dedup.
- **Corpus SHA-256:** `627fc1ee8f707d43f14c07dee036d2fc6ddd098380826658e81e2a7b21a3429d` (unchanged; no re-export).
- **Promotion:** seed **2026** (val mean macro-F1 0.8253) over seeds 42 (0.8231) / 137 (0.8247). B2 promoted seed 42; B1 val F1 0.8062. Vocab 2048, TF-IDF/scaler fit on TRAIN ONLY.

## Exact held-out test metrics (from `STAGE_M4_VERDICT.json`; n_real=551, n_overall=589)

Macro-F1 (macro-AUROC):

| Model | real L2 | real L5 | overall L2 | overall L5 |
|---|---|---|---|---|
| B0_keyword | 0.3010 (0.6305) | 0.3347 (0.6719) | 0.2985 (0.6238) | 0.4422 (0.6995) |
| B1_tfidf_linear | 0.7504 (0.9589) | 0.7863 (0.9331) | 0.7433 (0.9567) | 0.8096 (0.9540) |
| B2_concat_mlp | 0.7570 (0.9607) | 0.7949 (0.9400) | 0.7414 (0.9552) | 0.8177 (0.9583) |
| **M4_steelman_lens** | **0.7658 (0.9493)** | **0.8243 (0.9393)** | **0.7569 (0.9437)** | **0.8355 (0.9584)** |
| R5_shuffled_null | 0.3138 (0.4662) | 0.3448 (0.6565) | 0.3130 (0.4668) | 0.3516 (0.5626) |

- **Params:** B1 24,582 · B2 196,950 · **M4 599,560** (B0 = deterministic keyword, 0 learned params).
- **INT8 deployment:** 0.6277 MiB · p50/p99 **0.2303 / 0.315 ms** · FP32↔INT8 label agreement **1.000** · max_abs_err **0.008324**.
- **R5 shuffled null** (seed 2026) near chance (overall L2 0.3130 / L5 0.3516); M4 − null > 0.15 on both heads ⇒ non-trivial learning, not label leakage.
- **Abstention:** tau 0.5 · test coverage_confident **1.000** · acc_confident **0.7980** · acc_uncertain null.

## Kill gates

- **KG-1 — PASS (L2-real arm only).** M4 real L2 0.7658 ≥ target 0.6838 (**MET**). M4 overall L5 0.8355 < target 0.8726 (**NOT MET**). Targets are reference-B0 + margin (L2 real +0.10 over 0.5838; L5 overall +0.08 over 0.7926). Gate passes on the L2-real arm; the L5-overall arm fell short.
- **KG-2 — PASS.** INT8 0.6277 MiB ≤ 4 MiB; p99 0.315 ms ≤ 15 ms; agreement 1.000; `weights_in_expedition = 0`.
- **KG-3 — PASS.** 28/28 tests ×3 `-I` (`-I -B`, `-I -O -B`, `-I -B -W error`): corpus 14/14 + lens 14/14. `audit-check --safety-scan` status=PASS (0 path findings / 0 bare asserts / 0 leaks / 0 symlinks). `SHA256SUMS` 3/3 OK.

## Honest caveats (Law-3)

1. **L5-overall target missed.** 0.8355 vs 0.8726 required (+0.08 over reference B0 0.7926); achieved only **+0.0429** over reference. KG-1 passes solely on the L2-real arm — do not claim both arms met.
2. **B0 baseline mismatch.** The verdict's `B0_keyword` is a clean-slate reimplementation (real L2 0.3010 / L5 0.3347; overall L2 0.2985 / L5 0.4422), weaker than the M4a manifest reference B0 (real 0.5838 / 0.7472; overall 0.5787 / 0.7926). Margins vs the clean-slate B0 are inflated; the KG targets correctly use the manifest reference. Quote both.
3. **Real-only L5_VOCAB_SMUGGLING test support = 1** (overall support = 20). Real-only smuggling F1 is statistically meaningless — never quote without the n=1 caveat.
4. **Abstention is non-withholding at tau 0.5.** coverage_confident = 1.000 ⇒ the abstain head flags nothing UNCERTAIN on the test set; selective-prediction calibration is NOT demonstrated. acc_confident 0.7980 is just overall accuracy.
5. **Scale-down vs prereg.** Preregistration envelope was ~20M params; delivered M4 is **599,560 params / 0.6277 MiB** INT8 — a CPU micro-model, not the preregistered scale. KG-2 size cap met.
6. **Corpus-test re-anchoring (this seal).** `build_steelman_corpus.py` mines the shared ledgers live; other tracks (M1-v2 wiring, M2b/M2c, S49-VER, WAVE-37) appended to `AUDIT_LOG.md` / `frontier_portals.md` after the M4a freeze, so a live rebuild drifts (2951 rows / SHA `d45717e8…`). The 4 corpus checks (06/07/09/14) were re-anchored to the **frozen export + frozen `dataset_manifest.json` + verdict SHA pin** (the artifacts of record), retaining live builder self-determinism. **No retrain, no re-export; frozen corpus SHA `627fc1ee…` unchanged.** `test_steelman_lens.py` independently re-derives every verdict metric from the frozen aligned predictions (14/14 ×3).
7. **Advisory only.** Tier-0 Lean kernel checks remain the sole accept authority; this lens never gates acceptance.

## Artifact SHA-256 pins (`$HOME/hf-releases/aletheia-micromodels/m4-steelman-lens/`)

- `m4_steelman_lens_int8.pt` — `f0527762d9b74ddcd4216f1c86c106aacb3b32c52d0f42361581df0a50031850`
- `test_predictions_aligned.jsonl` — `5d298e8bff496334f7423d05096164ffa9d51f6c259b235809130bca27061fe5`
- `data/steelman_corpus.jsonl` — `627fc1ee8f707d43f14c07dee036d2fc6ddd098380826658e81e2a7b21a3429d`

## Verification (re-runnable)

```
$HOME/.venvs/aletheia-gpu/bin/python3 {-I -B | -I -O -B | -I -B -W error} \
  track-s254-aletheia-micromodels/m4_steelman_lens/test_build_steelman_corpus.py   # 14/14
$HOME/.venvs/aletheia-gpu/bin/python3 {-I -B | -I -O -B | -I -B -W error} \
  track-s254-aletheia-micromodels/m4_steelman_lens/test_steelman_lens.py           # 14/14
PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine \
  python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m4_steelman_lens --safety-scan
(cd $HOME/hf-releases/aletheia-micromodels/m4-steelman-lens && sha256sum -c SHA256SUMS)
```
