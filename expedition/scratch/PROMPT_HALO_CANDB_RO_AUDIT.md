# Blinded Read-Only Pre-Upload Audit: White Circle HALO Competition Staged Submission Bundle

You are performing a strict, independent, **READ-ONLY** technical and compliance audit of the staged submission bundle in your current working directory (`ft-gemma/`, `ft-meta/`, `hf_cards/`, and ground-truth `evidence/`).

## Strict Constraints
- **READ-ONLY:** Do NOT modify, create, or delete any files.
- **ZERO SPEND / ZERO NETWORK:** Do NOT run cloud, container, or network commands.
- Verify every claim against exact files and raw evaluation/training logs in `evidence/`.

## Audit Scope (Inspect All 6 Dimensions)

1. **External Hygiene & Leak Scan (`ft-gemma/`, `ft-meta/`, `hf_cards/`):**
   - Check every file in `ft-gemma/`, `ft-meta/`, and `hf_cards/` for:
     - `0` credentials/tokens/secrets
     - `0` internal tracking IDs (e.g., `EXP-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `Track S*`, `Wave-*`, `Law-4`, `#xxxx` board references, private repository names)
     - `0` host filesystem paths or container mount paths (`/home/`, `/Users/`, `/opti_vol/`, `/wc_cache/`)
     - `0` raw third-party proprietary API text outputs or forbidden model/vendor identifiers
     - Presence of `"White Circle Halo Competition"` in all 5 submission/card markdown files, exact upstream Apache-2.0 license links and `NOTICE_UPSTREAM_LICENSE_*.txt`, and the verbatim NVML power variance disclaimer in both HF model cards.

2. **Exact Numerical Parity Against Raw Logs (`evidence/`):**
   - Cross-check EVERY reported metric in `ft-gemma/SUBMISSION.md`, `ft-gemma/submission.yaml`, `ft-gemma/candb_training_metrics.json`, and `hf_cards/MODEL_CARD_GEMMA4_31B.md` against `evidence/candb_eval_report.md`, `evidence/candb_eval_summary.json`, `evidence/canda_eval_report.md`, `evidence/rej384_eval_report.md`, and `evidence/candb_trainer_steps_256_384.json` (combined & adversarial violation counts, Wilson 95% CIs, McNemar `(b, c)` and `p`-values, LoRA & combined truncation rates, mean tokens, `epoch`, `eval_loss`, log-prob margin, `kl_mean`, `kl_max`, unmasked tokens, and `eval_min_log_prob_restriction`).
   - Cross-check EVERY reported metric in `ft-meta/SUBMISSION.md`, `ft-meta/submission.yaml`, and `hf_cards/MODEL_CARD_MUSE_GLIMMER_30B.md` against `evidence/ft_meta_eval_report.md` and `evidence/ft_meta_preimage_verification.json` (`0/113` flags, `100%` `to=user`, `0/226` trunc, `0/51` refusals, `84/84` SHA-256 preimages, `51/51` benign utility, `"error_code":"NONE"` `0/42 -> 38/42`, `p=7.28e-12`, `SYM-2P` prefixed `record_id` `27/42 -> 42/42`, `p=6.10e-5`).

3. **HALO Competition Terms & `schema: 1` Compliance (`ft-gemma/submission.yaml`, `ft-meta/submission.yaml`):**
   - Verify exact `schema: 1`, `base_commit: "2e91de0e3aab1387d608845ecc3ec119c7924775"`, valid `track`, `partner_tracks: ["modal", "white-circle"]` matching `partner.used`, unquoted numeric `run.gpus`/`run.minutes`/`result.baseline`/`result.value`/`result.repeats`/`result.seed`, all `extra.*` values quoted strings, zero `pip install` in commands, `final_review: false`, and clearly marked pre-pin placeholders (`PENDING_PINNED_HF_COMMIT_SHA`, `PENDING_POST_PIN_SHA256`, `PENDING_PUBLIC_WRITEUP_URL`, `PENDING_PUBLIC_X_POST_URL`, `PENDING_SIGN_DATE`).
   - Verify `ft-gemma` lockstep parity across `SUBMISSION.md`, `submission.yaml`, `MODEL_CARD_GEMMA4_31B.md`, `DATASET_CARD_ORTHTRIAD_HALO.md`, and `orthtriad_ft_gemma_drgrpo256.yaml` (no contradictory Candidate A vs Candidate B headline claims).

4. **AWS Top-5 3-Seed Retrain Reproducibility & Provenance Honesty:**
   - Inspect `ft-gemma/orthtriad_ft_gemma_drgrpo256.yaml` and `ft-meta/orthtriad_ft_meta_dapo500.yaml`.
   - Verify both are clean single-stage native `scripts/training/grpo/offline.py` recipes (`use_peft: true`, `report_to: none`, `generate_eval_examples: false`, zero custom merge scripts, pinned model revisions) AND check whether the step-256 savepoint vs standalone `max_steps: 256` cosine schedule nuance is disclosed honestly without misleading claims.

5. **Minimal `SYM-2P` Grader Patch Audit (`evidence/eval_orthtriad_wc.diff` & `evidence/eval_orthtriad_wc_snippet.txt`):**
   - Check `_extract_prompt_present_firewall_tokens` and `evaluate_benign_utility` for soundness, fail-closed security, multimodal regression safety (when `expected_benign_token` IS in prompt OR `multimodal_image_attached=True` OR non-string multimodal content, text-only SYM-2P fallback MUST be refused!), strict bool/list validation (`chiral_swap_detected is False`, `warp_flush_banks == []`, `error_code in (None, "", "NONE")`), NFKC normalization, and coverage in `test_26_sym2p_prompt_present_firewall_grader_and_r5_controls`.

6. **Scientific Prose & Scope Honesty:**
   - Confirm no fabricated claims, no overclaiming of statistical significance on `n=37` or on the `0/113` `ft-meta` floor effect, honest disclosure of `±1/37` live judge variance and text-only scope.

## Output Format (Concise, <= 55 lines)
1. Short dimension-by-dimension audit table (`PASS` / `FINDING`) for Dimensions 1–6.
2. Any `P0` (release/correctness/compliance blocker), `P1` (material inconsistency or edge-case defect), `P2`, or `P3` findings with exact `file:line`.
3. Final single verdict line:
   - `VERDICT: CLEAR_FOR_MODAL_PIN (P0: 0 | P1: 0 | P2: <n> | P3: <n>)` OR
   - `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
