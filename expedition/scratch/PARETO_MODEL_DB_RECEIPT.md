# Pareto Model Database & Selector CLI Receipt (`SOP-12` / `SOP-21`)

- **Timestamp (UTC):** `2026-12-05 10:32Z` · **Spend:** `$0.00` (`0` paid API calls)
- **Schema:** `aletheia.model_pareto_db.v1` (`23` curated models: `3` P0 local, `15` P1 workhorses, `5` P2 frontier; `20` active, `3` exhausted: `opencode-go`, `grok`)

## Artifacts & SHA-256 Digests

| Artifact | Size | SHA-256 |
|---|---:|---|
| `$HOME/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` | `9,864 B` (`<10 KB`) | `0538baf8e50c6aab676e6125829a122c118483a4d5a32834e1e76bad7d246867` |
| `$HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` | `52,060 B` (`0` bare asserts) | `206226edf510092c216fabf3c5d7e94501905e70962f1692a88ef1b38424a96f` |
| `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` | wired (`+1L`) | `0b0e3907d0ae8ec48c14527f05ae3c8cdeb96c1b831a2c17973cd3fdee83c858` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/QUICK_REFERENCE.md` | wired (`+2L`) | `b72dc1042a2dbc00ec1f74b950e135ab692a1c1c9bcecb85421d71bfb0ce1a65` |

- **Context-Budget Guard:** `rules/AGENTS.md` untouched (`23,847 B < 24,000 B`), `skills/aletheia-research/SKILL.md` untouched (`23,297 B < 24,000 B`), `PYCACHE=0`.

## Live Pareto Cheat-Sheet (`select_pareto_model.py --table`, `18/18` lines)

| Tier | ID | CLI | Fam/Reg | Q | C | Q/C | Flags |
|---|---|---|---|---|---|---|---|
| P0 | `siliqwen-4,silinkling-2.0,siligoedel-v3` | `sili_standby` | local | A/A+ | 1 | 80-88 | `$0` triage (`+leanchecker`) |
| P1 | `hermes/hy4-flash-free` | `hermes` | hunyuan/eas | A | 1 | 80.00 | no-ZDR |
| P1 | `hermes/deepseek-v4.1-flash-1017` | `hermes` | deepseek/eas | S- | 2 | 47.00 | off-peak |
| P1 | `claude/sonnet-5-5` | `claude` | claude/wes | S- | 3 | 31.33 | non-RL |
| P1 | `commandcode/glm-5.3` | `commandcode` | glm/eas | S- | 3 | 31.33 | ZDR |
| P1 | `vibe/mistral-large-4-0` | `vibe` | mistral/wes | S- | 3 | 31.33 | ZDR |
| P1 | `commandcode/inkling-2-mini` | `commandcode` | inkling/wes | A+ | 3 | 29.33 | ZDR |
| P1 | `commandcode/mimo-v2.6` | `commandcode` | mimo/eas | A+ | 3 | 29.33 | ZDR |
| P1 | `muse/ember-1.0` | `muse` | muse/wes | A+ | 3 | 29.33 | ZDR |
| P1 | `commandcode/deepseek-v4.1-flash` | `commandcode` | deepseek/eas | S- | 3 | 31.33 | off-peak |
| P2 | `qwen/qwen4-max` | `qwen` | qwen/eas | S | 15 | 6.67 | frontier-only |
| P2 | `commandcode/deepseek-v4-pro` | `commandcode` | deepseek/eas | S | 16 | 6.25 | frontier-only,off-peak |
| P2 | `muse/wonder-full-1.0` | `muse` | muse/wes | S | 18 | 5.56 | frontier-only |
| P2 | `claude/opus-5-5` | `claude` | claude/wes | S | 25 | 4.00 | frontier-only,non-RL |

- **Exhausted (excluded until `--mark-status <cli_or_id> active`):** `opencode-go/glm-5.3`, `opencode-go/deepseek-v4.1-flash`, `grok/grok-4.7`.
- **DeepSeek 2x Peak Window:** Mon-Fri `01:00-04:00` & `06:00-10:00` UTC (hard-blocked on `opencode`/`commandcode`, auto-avoided across all CLIs when non-peak alternatives exist).

## Default Cross-Family / Cross-CLI Pareto Panels (`--count 2`)

| Task (`--domain`) | Off-Peak UTC (e.g. `14Z` / Sat-Sun) | Peak UTC (M-F `01-04`/`06-10Z`) |
|---|---|---|
| `delta_audit` (`rl_ml`) | `hermes/deepseek-v4.1-flash-1017` + `vibe/mistral-large-4-0` | `commandcode/glm-5.3` + `vibe/mistral-large-4-0` |
| `pre_spend` (`rl_ml`) | `qwen/qwen4-max` + `commandcode/deepseek-v4-pro` | `qwen/qwen4-max` + `muse/wonder-full-1.0` |
| `non_rl_systems` (`general`) | `hermes/deepseek-v4.1-flash-1017` + `claude/sonnet-5-5` | `claude/sonnet-5-5` + `commandcode/glm-5.3` |
| `triage` (`lean_c`, `--private`) | `sili/siligoedel-v3` + `hermes/deepseek-v4.1-flash-1017` | `sili/siligoedel-v3` + `commandcode/inkling-2-mini` |

## Verification Verdicts (`$0.00`, 100% Local)

- `select_pareto_model.py --selftest`: **`PASS` (`17/17` R5 controls)** — H4 `0` Claude leaks on `rl_ml` + corrupted-DB reject; exhausted `opencode-go`/`grok` excluded; `--private` excludes non-ZDR `:free`; `delta_audit` picks P1 workhorses (`0` P2 burn); M-F peak avoids DeepSeek while Sat off-peak allows it; all banned markup/retired/contributor/cross-CLI variants rejected fail-closed; `72/72` grid cases strictly `family_1 != family_2` & `cli_1 != cli_2`; atomic `--mark-status` round-trip byte-exact + symlink target rejected (`O_NOFOLLOW`); strict JSON / `bool`-as-`int` / CLI invalid args rejected.
- `3x -I` bit-exact parity (`-I -B` / `-I -O -B` / `-I -B -W error`): **`PASS`** (`sha256:8801b2c6b1cc00e788de0afa3b36c0357e071ffb1840045a59ea8f62c54f4acd`).
- Latency: `0.37 ms` in-process load+validate+select (`~22 ms` cold `python3 -I -B` subprocess).
- `agy plugin validate --strict`: **`PASS`**.
- `test_sop12_guard.py`: **`4/4 OK`** · `test_context_hygiene.py`: **`62/62 OK`**.
- `ext_worker_run.py --dry-run`: **`6/6 PASS`** (`route=PASS h4=PASS` across `hermes`, `vibe`, `commandcode`, `muse`, `qwen`, `claude`).
- `aletheia audit-check --safety-scan --include-host-hygiene`: **`PASS`** on all 4 plugin files + this receipt + isolated `AUDIT_LOG.md` tail (`0` leaks, `0` bare asserts, `0` CRLF, `0` pycache).
