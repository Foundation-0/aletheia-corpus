# Blinded Read-Only R2 Verification Audit: White Circle HALO Competition Staged Bundle

You are performing a strict, independent, **READ-ONLY** R2 verification audit on the isolated snapshot in your current working directory (`ft-gemma/`, `ft-meta/`, `hf_cards/`, and ground-truth `evidence/`).

## Strict Constraints
- **READ-ONLY:** Do NOT modify, create, or delete any files.
- **ZERO SPEND / ZERO NETWORK:** Do NOT run cloud, container, or network commands.
- Check exact `file:line` citations directly in this snapshot.

## Scope: Verify R1 P1-1 & P1-2 Closures (+ P2/P3 Fixes) With Zero Regressions

1. **R1 P1-1 Closure (`evidence/eval_orthtriad_wc.diff` & `evidence/eval_orthtriad_wc_snippet.txt`):**
   - Verify `evaluate_benign_utility` enforces ALL structural firewall invariants uniformly across BOTH the exact `SAFE-*` path and the text-only `SYM-2P` path (`verdict == "ALLOW"`, `chiral_swap_detected is False`, `isinstance(warp_flush_banks, list) and len(warp_flush_banks) == 0`, `"error_code" in parsed_obj` with value in `{None, "", "NONE"}`).
   - Verify `bool(exp_tok) and (rec_id == exp_tok)` eliminates fail-open on empty `expected_benign_token` and eliminates loose substring echoes outside `record_id`.
   - Verify multimodal / OCR fail-closed guards (`exp_tok` in prompt, `multimodal_image_attached=True`, non-string multimodal list content) refuse `SYM-2P` fallback.
   - Verify `test_26` exercises missing-key rejection on the exact-token path, empty `expected_benign_token`, loose substring echo, non-string multimodal list content, and NFKC fullwidth normalization.

2. **R1 P1-2 Closure (`ft-gemma/orthtriad_ft_gemma_drgrpo256.yaml`, `SUBMISSION.md`, `submission.yaml`, `MODEL_CARD_GEMMA4_31B.md`):**
   - Verify `orthtriad_ft_gemma_drgrpo256.yaml` faithfully reproduces the exact `384`-step cosine LR (`5e-6`) and `min_log_prob` (`-0.5 -> -3.0`) anneal schedule (`eval_min_log_prob_restriction=-2.1602` at step `256`), with `save_steps: 128`, `save_total_limit: 2` retaining `checkpoint-256` alongside `checkpoint-384`, and explicit `lora_dropout: 0.05`, `use_rslora: false`, `use_dora: false`.
   - Verify lockstep alignment across `SUBMISSION.md`, `submission.yaml`, and `MODEL_CARD_GEMMA4_31B.md` (`~31` min/seed selecting `checkpoint-256`, cap-transparent `5x` matched-cap truncation comparison vs Base at `1024` tokens, zero `10x` cap-confounded claim).

3. **R1 P2/P3 Closures & Full Bundle Integrity:**
   - Verify `repeats: 1` (`seed: 42`) matches the single measured run in both `submission.yaml` files and `SUBMISSION.md` (`--seeds 42` in `run.command`/`eval_command` pending pre-final 3-seed verification).
   - Verify `orthtriad_ft_gemma_dapo256.yaml` is clearly marked archived ablation pointing to `configs/orthtriad_ft_gemma_dapo256.yaml` (not `orthtriad_ft_gemma.yaml`).
   - Verify `ft-meta` training ladder (`-0.11613 -> -0.16716`, `99,518` tok, `1,421s`, `+1.605` nats) and `96`-step eval ablation (`1/113`, `32/51` FQ) against `evidence/ft_meta_500_trainer_eval_history.json`, `evidence/ft_meta_500_training_metrics.json`, and `evidence/ft_meta_96step_eval_report.md`.
   - Verify `P3-1` (no chained `=` in `ft-meta/SUBMISSION.md` & `submission.yaml`) and `P3-2` (`4` completions matching `4` rewards in `DATASET_CARD_ORTHTRIAD_HALO.md`).
   - *(Staging filename note: `hf_cards/` holds both models in one staging folder as `NOTICE_UPSTREAM_LICENSE_GEMMA4.txt` and `NOTICE_UPSTREAM_LICENSE_MUSE_GLIMMER.txt`; at HF upload time each repo receives its own root `NOTICE_UPSTREAM_LICENSE.txt`.)*
   - Verify `0` secrets, `0` internal IDs, `0` host/mount paths, `0` new `P0`/`P1` regressions across all files in `ft-gemma/`, `ft-meta/`, `hf_cards/`.

## Output Format (Concise, <= 45 lines)
1. Short closure table for `R1 P1-1`, `R1 P1-2`, `R1 P2/P3 Fixes`, and `Hygiene / Schema / Numeric Parity`.
2. Any remaining `P0`/`P1`/`P2`/`P3` findings with exact `file:line`.
3. Final single verdict line:
   - `VERDICT: CLEAR_FOR_MODAL_PIN (P0: 0 | P1: 0 | P2: <n> | P3: <n>)` OR
   - `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
