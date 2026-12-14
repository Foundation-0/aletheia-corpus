All 22 files have now been read end-to-end. Compiling the audit report.

# Audit Report — PR #176 (`Moissanite-Labs/siliquant`) + `ahrazzle/SiliGoedel-V3.1`

## 1. Verdict

**PASS_WITH_NITS**
- blockers: 0
- majors: 0
- minors: 0
- info: 4

## 2. Files Inspected

All 22 files read in full (long Python files read in contiguous line-range slices, nothing skipped):
`PR_176_BODY.md`; `studies/siligoedel-v31-pcwsc-schmitt/{SHA256SUMS, STUDY.md, check.sh, grade_v31_receipts.py, run_job_a_v3_baseline_and_track1.py, run_job_b_track2_pcwsc_drq_build.py (1–1581), siligoedel_v31_core.py (1–3358), verify_study_cpu.py, receipts/STAGE1_VERDICT.json, receipts/a100_head_to_head_telemetry.json, receipts/lean_eval_80_report.json, receipts/track2_pcwsc_cloud_log_summary.json}`; `hf_live/{README.md, NOTICE_UPSTREAM_LICENSE.txt, LICENSE, SHA256SUMS, config.json, generation_config.json, cloud_build_telemetry.json, rtx3080_8gb_3pass_nvml.json, verify_siligoedel_v3_1.py (1–3427)}`.

## 3. Findings Table

| # | Severity | Location | Evidence | Impact |
|---|---|---|---|---|
| 1 | info | `STUDY.md:44-46`, `hf_live/README.md:96-98` vs `receipts/STAGE1_VERDICT.json:126-143` / `receipts/a100_head_to_head_telemetry.json` | Latch counts `8/320` candidates, `17` latches, `82` interventions are sealed in receipts, but `7/8` genuine loops, `6/7` (85.7%) broken, and the `nat_ac_wz`/`zEvalPoly_addPoly` token-drop examples exist only as narrative — no sealed per-theorem latch receipt backs them | Docs do not claim receipt-sealing for these, so disclosure is honest; per-trajectory latch detail is unverifiable offline |
| 2 | info | `studies/.../verify_study_cpu.py:100-146` vs `siligoedel_v31_core.py:395-440` / `hf_live/verify_siligoedel_v3_1.py:870-950` | Reference oracle evicts banned window keeping the *last* `max_banned` (`self.banned = self.banned[-max_banned:]`), while both production implementations keep the *first* (`pop(0)`); oracle's non-`require_full_period` branch also differs. With the shipped config (`require_full_period=true`) detection semantics are identical | No behavioral divergence under shipped config; both bounds hold `max_banned=4` |
| 3 | info | `STUDY.md:60`, `hf_live/README.md:131` vs `receipts/STAGE1_VERDICT.json:83` (`temp_mean_c: 52.79`) | Docs round Schmitt mean temp to `52.8 °C`; receipt holds `52.79` | Rounding only; no mismatch |
| 4 | info | `studies/.../grade_v31_receipts.py:31-32` | Imports `grade_lean_candidates` and `sgq4_lean_verifier`, which are not among the 22 audited files | Grader internals outside audit scope; the release gates re-verified independently by `verify_study_cpu.py` |

## 4. Checklist Verification

**Item 1 — Numerical & provenance parity: PASS.**
- Head-to-head numbers identical across `STUDY.md:25-35`, `hf_live/README.md:44-54`, `PR_176_BODY.md:8-12`, `receipts/lean_eval_80_report.json` (`pass_at_1_count` 8/8, `pass_at_k_count` 20/20, `verified_attempts` 30/30, `tactic_loop_rejected_count` 21→15, `truncated_rejected_count` 189→185, means 284.62/283.07, `total_axiom_violations` 0, gates `gates_pass: true`, McNemar p=1.0) and `receipts/STAGE1_VERDICT.json:126-143`. Per-module breakdown (`1/3, 0/8, 3/3, 1/1, 3/5`) matches README exactly; `p1..p6` outputs byte-identical across arms in `a100_head_to_head_telemetry.json` with `passed_ids = [p2,p3,p4]` in both arms.
- NVML figures match to rounding (328.5888 W / 2.9064 J/tok / 0.344066 tok/J / 73.532404 Wh / 71.0 / 61.4 °C / 8,039 @ 9.98 Hz / mask `0x...04`; 319.3751 / 2.8308 / 0.353254 / 71.229045 / 64.0 / 52.79 / 8,014), all flagged `UNCONTROLLED_CLOUD_BOARD_ONLY_NOT_CLAIMED`; the verbatim energy disclaimer is present in `STAGE1_VERDICT.json`, `a100_head_to_head_telemetry.json`, `cloud_build_telemetry.json`, `rtx3080_8gb_3pass_nvml.json`, `siligoedel_v31_core.py:71-74`, `verify_siligoedel_v3_1.py:88-91`, and both markdown docs.
- Ancestry SHA-256s (`a9933660...` 8,505,647,488 B = 7.9215 GiB; `e70887e4...` 101,788,256 B = 97.07 MiB) and parent rev `ef8dafdd...` consistent across README, `hf_live/SHA256SUMS`, `config.json:31-32`, `NOTICE_UPSTREAM_LICENSE.txt:44-48`, both sealed receipts, and STUDY.md.
- Schmitt config (`min_period=3, max_period=64, min_match=12, require_full_period=true, theta_low=4, theta_high=8, v_max=32, step_up=2, step_down=1, penalty=10.0, max_banned=4`) is identical in `siligoedel_v31_core.py:345-372`, `hf_live/verify_siligoedel_v3_1.py:877-905`, `verify_study_cpu.py:66-93`, `config.json`, and both receipts. The HF and core `SchmittProofLoopStabilizer` implementations are line-identical: zero-modification identity when unlatched (`apply_logits_inplace` returns `False` untouched), `schmitt_step_int` hysteresis (latch at `v>=theta_high`, hold while `v>=theta_low`), EOS/stop/fence protection, bounded `max_banned`. Independent oracle in `verify_study_cpu.py` re-derives the same semantics with zero shared code.

**Item 2 — Track 2 honesty & OOM fix: PASS.**
- `5.04x` KLD (0.387614→0.076899, receipt ratio 5.04056), `a=0.15`, 130 rounds, 265,764 flips, 2.5299 bpw, post-LoRA NLL 1.007797 < 1.035945 and 0.918880 < 0.934498, deltas +0.3165/+0.0237 — consistent across STUDY.md:85-90, PR body, `track2_pcwsc_cloud_log_summary.json`, and `hf_live/cloud_build_telemetry.json`. `status: PARTIAL_CLOUD_OOM_PRE_EVAL`, `shipped_in_v3_1: false` present and re-checked by `verify_study_cpu.py:280-287`.
- OOM root cause (47.74 GiB BF16 resident under `keep_d4_packed=False`, 73.40 GiB allocated / 2.24 GiB requested / 79.25 GiB, `s1/4 b2/2` at `eval_bs=40`) matches `a100_head_to_head_telemetry.json` hardware block. The fix is genuinely implemented in `run_job_b...py:1109-1128`: teacher top-64 buffers deleted + `gc.collect()` + `torch.cuda.empty_cache()`, and `decode_eval_bs = min(eval_bs, 16) if not keep_d4_packed`; AdamW/optimizer state freed at end of `train_k1_lora_multicorpus` (`del opt, sched, params, best_state` + cache clear, lines ~855-860).

**Item 3 — Test/verifier genuineness: PASS.**
- `run_selftest` in `hf_live/verify_siligoedel_v3_1.py:2894-3320` contains exactly 55 named checks (1 ABI + 22 Lean anti-bypass + 18 SHA256SUMS/manifest + 6 JSON/manifest + 2 bench-gate + 6 Schmitt), all fail-closed via `require`/`VerifyError`, covering comment/string/interpolation spoofing, `sorry`/`axiom`/`native_decide`/`IO.`/`import Mathlib`, strict-JSON axiom parser anti-spoof, SHA256SUMS traversal/symlink/redaction, `.slqw v4` bounds/overflow, gate failure. Not tautological.
- `verify_study_cpu.py` (strict JSON, self-seal + cross-file SHA-256 links, all hard gates, p6 parity, Track 2 arithmetic, independent Schmitt oracle), `check.sh` (sha256sum -c, 3-mode `-I/-O/-W error` output parity, AST bare-assert scan), `grade_v31_receipts.py` (exact-integer McNemar, fail-closed NO_GO/SHIP decision ladder), and `run_job_a...py` (SHA-256 ancestry gates, NLL parity `require`s) contain no bare asserts, no dead tautologies.

**Item 4 — License & hygiene: PASS.**
- Apache-2.0 `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt` (PrincetonPLI/Goedel-Prover-V3 rev-pinned, Qwen3.8-27B, NuminaMath-LEAN Apache-2.0, explicit CC BY-SA 4.0 `Goedel-Prover-V3-train` exclusion), `license: apache-2.0` in README frontmatter, SPDX headers on all scripts. Zero overclaims: flat Pass@1/Pass@4 and "did not convert failing trajectories into compiling proofs" stated in STUDY.md:50-52, README:108-110, PR body. No weight binaries in the PR study, no secrets, no local absolute paths/usernames, no TODOs/placeholders.

**Bottom line:** all sealed numerical claims reconcile exactly across docs and receipts; the Schmitt stabilizer is implementation-identical across core/HF with an independent CPU oracle; Track 2 is honestly disclosed as unshipped with a real, verified memory fix; the 55/55 selftest is genuine and fail-closed; licensing and hygiene are clean.
