# `LPI-182` Empirical Calibration Synthesis & Atlas Update

The live 7-model blinded 5-probe calibration (`task-68163`, `data/calibration_results.jsonl`, `scratch/lpi182_calibration_runs/LEADERBOARD.md`) just finished. Execute these exact updates cleanly:

1. **SOP-25 Audit of the 3 `P1_PURE_LEAN_INIT` `33%` Scores (`gpt-6.3-astra`, `mistral-5-0-flash`, `glm-5.3`):**
   - Inspect `ANSWER_P1.lean` and `worker_stdout.txt` in `scratch/lpi182_calibration/runs/*{gpt-6.3-astra,mistral-5-0-flash,glm-5.3}/P1_PURE_LEAN_INIT/`.
   - Test each of those three `ANSWER_P1.lean` files directly with `lean` (Lean 4.36.0) to determine whether each actually compiles with 0 sorry / 0 warnings and ONLY failed `verbatim_def_sumSquares` due to ASCII `->` vs Unicode `→` (or whitespace), OR whether any had a real Lean compile error!
   - Fix `scripts/benchmark_fleet_calibration.py`'s `verbatim_def_sumSquares` check so it normalizes `->` / `→` (and doesn't short-circuit real `lean` compilation on a formatting check!), and document the exact true P1 pass/fail verdict for all 7 models!
2. **Update `cartography/MODEL_CAPABILITY_ATLAS.md` and `data/model_empirical_profiles.json`:**
   - Add a new dated section **`## Live Blinded Calibration + Dec 19–20 Production Scorecard (Empirically Verified)`** containing:
     - Exact 7-model calibration table (true P1–P5 pass rates, exact wall times: DeepSeek v4.1 Flash `198s`, Astra 6.3 `273s`, Opus 5.5 `335s`, Mistral 5 Nano `479s`, Mistral 5 Flash `837s`, GLM 5.3 `1122s`, HY4 `1192s`) and note the **ceiling effect** on P2–P5 (all 7 models hit 100%).
     - Real Dec 19–20 production empirical evidence:
       - **`claude-fable-5-2`**: extreme frontier dissection & Pure-`Init` Lean mastery (`math0#284`: 54 Lean thms, 162 exact fixed-point checks, Theorems A–E, honest scope discipline; slow ~60m, reserve for extreme frontier).
       - **`codex/gpt-6.3-astra`**: #1 fastest frontier prover/dissector (`openai/math#10` HARD peel, `math0#276`, `fork_join` Step 0 in 452s, 273s calibration; watch minor ASCII `->` formatting).
       - **`claude-opus-5-5`**: #1 reliability, Law-4 prior-art rigor (`#811` Kitamura save + `formal-conjectures` policy catch in 3m), Pure-`Init` Lean (`math0#279` 91 thms, `#276`, `#278`, `#281`), and `apros` prose (strict `H4` pure-math/Lean only).
       - **`vibe/mistral-5-0-flash`**: heavy multi-turn Lean marathon workhorse (`math0#272`, `#278`, `#280`, `#281`, `#282` 34 axiom-free/constructive thms, `fork_join` Step 0); watch latency on short probes (`837s`) and false-positive safety refusal on style-matching/attribution prompt phrasing (reframe transparently or route external PR packaging to `opus-5-5` / `codex/gpt-6.2-sol`).
       - **`hermes/deepseek/deepseek-v4.1-flash-1214` & `opencode-go/deepseek-v4.1-flash`**: #1 speed-to-accuracy verifier/finisher/corpus-sync champion (`198s` 5/5 calibration; 3-for-3 split-pipeline Lean verify+stage finisher `#272`, `#273`, `#282`; Rule-8 corpus sync 8m58s).
       - **`vibe/mistral-5-0-nano`**: reliable lightweight delta watcher (`62s` sweeps) & 5/5 calibration (`479s`).
       - **`opencode/subq-savant-1.4-free`**: `$0` 4M-ctx corpus synthesizer (two-phase pattern: 374,799 exact checks in Holospheric Recursion Dec-20; watch occasional arithmetic sign slip in prose — always verify with Law-3 exact oracle).
       - **`hermes/tencent/hy4`**: accurate (`5/5`) but slow (`1192s`) mid-tier researcher.
       - **`opencode-go/glm-5.3`**: slow (`1122s`, timed out at Step 0 on `plan_fable_triangle_abc_wall`); deprioritize in favor of DeepSeek v4.1 Flash / Mistral 5 Nano / Codex Sol 6.2.
     - Ping-Pong Architecture v1/v2 Empirical Scorecard (`linear`, `rapid_volley`, `asymmetric_triangle`, `fork_join`, `split_pipeline`).
   - Update `data/model_empirical_profiles.json` cleanly with the verified scores and timings.
3. Write a concise `<= 25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi182_calibration_runs/SYNTHESIS_RECEIPT.md`.
