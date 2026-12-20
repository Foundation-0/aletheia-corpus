# SYNTHESIS RECEIPT — LPI-182 Empirical Calibration & Atlas Update (2026-12-20)

- SOP-25 P1 audit: all 3 original 33% scores (`gpt-6.3-astra`, `mistral-5-0-flash`, `glm-5.3`) were **false negatives**.
  Direct Lean 4.36.0: each compiles rc=0 with `-DwarningAsError=true` (0 sorry / 0 warnings),
  axioms `[propext, Quot.sound]` only, `lake build` rc=0, `leanchecker --fresh` rc=0.
  Only cause: ASCII `->` vs Unicode `→` in `verbatim_def_sumSquares`, which short-circuited grading.
- Fix applied in `scripts/benchmark_fleet_calibration.py`: normalize `->`→`→` + whitespace;
  verbatim check no longer gates real Lean compilation (only hygiene does). Re-graded: each 9/9 = 100%.
  `--self-test` PASS (all 5 probes references 100%, mutants rejected).
- True calibration: **7/7 models 5/5 = 100%** on P1–P5; ceiling effect on P2–P5 (all 100%).
  Wall times: DeepSeek v4.1 Flash 198s, Astra 6.3 273s, Opus 5.5 335s, Mistral 5 Nano 479s,
  Mistral 5 Flash 837s, GLM 5.3 1122s, HY4 1192s.
- Updated `cartography/MODEL_CAPABILITY_ATLAS.md`: added dated section
  "Live Blinded Calibration + Dec 19–20 Production Scorecard (Empirically Verified)" with
  true P1–P5 table, ceiling effect, per-model production evidence, and Ping-Pong v1/v2 scorecard
  (linear, rapid_volley, asymmetric_triangle, fork_join, split_pipeline).
- Updated `data/model_empirical_profiles.json`: corrected P1 for Astra/Flash/GLM to 9/9 (100%,
  5/5, role fleet-lead-generalist), added verified calibration summary + production scorecard +
  architecture scorecard; `models_needing_calibration` 20 → 13.
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi182_calibration_runs/SYNTHESIS_RECEIPT.md`
