# LPI-316 Hermes -> Nous Portal Migration Receipt (2026-12-24)
- Directive: "`hermes` should use `nous` portal not `openrouter`." `rules/AGENTS.md` untouched (23,994 B).
- Backups: ~/.cache/aletheia-kaizen/backups/lpi316-hermes-nous/ (pre-change copies)
- Edited files (SHA-256):
  1. [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py 480a192c2319ca76d8408fb87ebb7e41f7a32d41635987865d2f5cb0f8097f38
  2. [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py c450dc7be220e8639acb959542d1a99644794ddeb1588906a8e8e6465c934a76
  3. [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json 171c79334abb85ecea4fb0f821f4e617604eb51bdd62974a1cc7eccc5081559e
  4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md deb4bb5d6437b0b0966cba9f7b5e933086bf0e4f61b2e105216b347068f70e1e
  5. [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/QUICK_REFERENCE.md 395c2c780dd01aacd914fb356bdf4fa3575d515617d875e2472ffb6224387b7b
- Changes: hermes argv forces `--provider nous`; routing_guard fails closed on `openrouter` + deprecated OpenRouter-only `:free` slugs (rc=2); 13 verified live Nous entries tagged `--provider nous`; expired `free_until`/`--provider openrouter` on `hermes/muse-ember-1.1` removed; hermes log classifier no longer emits `free_muse_ember_1_1`; `commandcode/tencent-hy4.1-flash` preserved as #1 P1 fast/low-cost.
- Provider verification: `hermes status` Provider=Nous Portal, OpenRouter API key not set; `hermes portal info` Auth logged in, API `https://inference-api.nousresearch.com/v1`; build_argv asserts `--provider nous` and zero `openrouter` args.
- Live smoke: `ext_worker_run.py --cli hermes --model tencent/hy4.1-flash --read-only` -> rc=0, 5.3s, "OK 42" (Nous Portal, NOT OpenRouter); direct `hermes chat --provider nous --format stream-json` -> rc=0, "OK 42".
- Guard check: `--model meta/muse-ember-1.1:free` -> rc=2 `[ROUTING-GUARD] ... Nous Portal only`.
- Available Nous models (verified catalog 2026-12-24): tencent/hy4.1-flash, tencent/hy4-flash, tencent/hy4, upstage/solar-mini-4-5:free, meta/muse-ember-1.1, mistralai/mistral-5-nano, mistralai/mistral-5-flash, deepseek/deepseek-v4.1-flash-1017, deepseek/deepseek-v4.1-flash-1214, deepseek/deepseek-v4-pro, z-ai/glm-5.3, z-ai/glm-5.3:batch, amazon/ergo-1.0 (subquadratic/subq-savant-1.5 kept for 4M sweeps; unlisted in Nous cache).
- Checks: `python3 -I -B -m py_compile` RC=0; `select_pareto_model.py --selftest` 23/28 (same 5 pre-existing C05/C12/C14/C19/C26); `agy plugin validate --strict` RC=0.
- Secrets: zero API keys, tokens, or secrets printed, logged, or leaked from ~/.hermes/ or env vars.
