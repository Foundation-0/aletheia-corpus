# CLI Pricing Master Matrix — 2026-12-01 (synthesized from 3 scouts; no secrets)

## 1. OpenCode Go ($10/mo) — GLM first, DeepSeek second
| Rank | Model | Go cap (×$10) | Req/5h | $/1M in·out | Key facts |
|---|---|---|---|---|---|
| 1st | `opencode-go/glm-5.3` | **$200 = 20×** | 2,640 | 1.40·4.40 | Flagship long-horizon coding; ZDR; no region gate; NO peak multiplier; text-only |
| 2nd | `opencode-go/deepseek-v4.1-flash` | $100 = 10× | **43,300** | 0.15·0.60 | 667M/167M tokens; **384K output**; vision; ZDR; needs Global region; **2× peak Mon–Fri 01–04 & 06–10 UTC** |
| 3rd | `opencode-go/hy4-flash` | $100 = 10× | **60,700** | 0.07·0.281 | Raw-token king (1.43B in); but only 66K output, "everyday" tier |
| Cheap | `opencode-go/glm-5.3-flash` | $60 = 6× | 6,320 | 0.15·0.50 | Multimodal daily driver |
- **Why GLM first:** 20× is the highest finite allowance (next best is half); flagship quality, ZDR, flat pricing, predictable. **Why DeepSeek V4.1 Flash second (NOT V4 Pro):** 16× GLM's request rate, cheap tokens, huge output; V4 Pro is a **trap** (1.5× cap, 1,040 req/5h, 2× peak). Route peak windows to GLM/Hy4.
- **AVOID on Go:** `deepseek-v4-pro` · `kimi-k3`/`kimi-k3.1-pro` (98/147 req/5h) · `qwen3.8-max`/`qwen4-max`/`grok-4.7`/`gemini-4-argon`/`step-5` (≤3×) · `hy4-preview` · `gpt-5.6-luna` · `minimax-m3.1-flash` · Muse contributors (train on data) · `glm-5.2` (deprecated) · `iceman-contributor-free`. Overflow: pay-as-you-go `opencode/*` sale (60% off) beats Extra Usage.
## 2. Hermes / Nous Portal — free, :batch, paid sweet spots
| Rail | Sweet spots (per-1M $ in·out) |
|---|---|
| `:free` + ultra-cheap | Tencent Hy4 flash (1M ctx) > Solar Mini 4 > Step 3.7 Flash = $0 (50 RPM, dynamic list); Solar Mini 4.5 $0.01/$0.04 · DeepSeek Flash Latest $0.02/$0.20 · Ling 3.0 Flash $0.02/$0.06 · Qwen3.7 Flash $0.03/$0.13 — pin for aux slots/delegation |
| `:batch` | **GLM 5.3 batch $0.28/$1.25** · DeepSeek V4.1 Flash batch $0.05/$0.15 · Kimi K3.1 Pro batch $0.37/$5.58 — ~50% off, async only |
| Tiers | Free $0 · Plus $20→$22 credits · Super $100→$110 (5×) · Ultra $200→$220 (10×); credits = **vendor list rates, NOT discounts**; API keys always bill credits, never plan usage; cache_read 75–90% off — mid-chat `/model` switches invalidate it |
| Paid deep-reasoning | **DeepSeek V4 Pro $1.32/$3.96** · GLM 5.3 $0.91/$2.86 · Claude Opus 5.5 $4/$20 · GPT-6.2 Sol $2/$10 — reserve flagships for hard work |
## 3. CommandCode — pricing/credits & unique models
| Tier | Pay→Get | Multiple | Limits (5h/wk) | Unlocks |
|---|---|---|---|---|
| Go | $1→$10 | 10× | $2/$5 | open + select premium |
| **GOAT** | $10→$100 | **10×** | $20/$50 | boosted DeepSeek/GLM-Flash/Ling — **best value** |
| Pro | $20→$110 | 5.5× | $22/$55 | + Claude Son/Haiku, GPT-5.x, Gemini 4 |
| Max 10x/20x · MOAT | $100→$150 / $200→$300 | 1.5× | $45–90/$90–180 | Claude Opus, GPT-6 Astra, Fugu Ultra · MOAT: $10/mo → 70% off PAYG, no windows |
- **Unique models:** ThinkingMachines **Inkling-2-Mini $0.075/$0.30** (1M ctx, 5 efforts) · Tencent Hy4 · Xiaomi MiMo V2.6 · Meta Muse Contributor ~95% off · Ling 3.1. Free: `flint-v1.0:free` + `glyph-cluster:free` (1,000 req/day, not ZDR). Cache reads 10–50× cheaper. **AVOID** `-ultrafast/-ultraspeed/Fast/FlashX/Max-Prime` (2–16× markup), peak DeepSeek, Max tiers for volume.

## 4. Recommended model-per-CLI assignment
| CLI | Plan | Anchor | Volume/second | Budget/fallback | Niche |
|---|---|---|---|---|---|
| **OpenCode Go** | $10 | `go/glm-5.3` (20×) | `go/deepseek-v4.1-flash` off-peak | `go/hy4-flash` · free `ds-v4.1-flash-free` | `opencode/kimi-k3.1-pro` PAYG (1M out) |
| **Hermes (Nous Portal, `--provider nous`)** | Plus $20 | `tencent/hy4.1-flash` / `z-ai/glm-5.3` | `:batch` GLM 5.3, DeepSeek Flash | `tencent/hy4-flash` · `upstage/solar-mini-4-5:free` · `meta/muse-ember-1.1` | Hermes Cloud cron + Tool Gateway; NO OpenRouter |
| **CommandCode** | GOAT $10 | DeepSeek V4 Pro / GLM-5.3 | boosted DeepSeek V4.1 Flash | Qwen3.7 Flash · Inkling-2-Mini | Inkling/MiMo/Hy4/Ling (scarce elsewhere) |

**Rule of thumb:** GLM-5.3 anchor everywhere cheap; DeepSeek V4.1 Flash for volume off-peak; Claude Opus/GPT-6 Astra only on tiers that include them; free/stealth models never for private code.

## 5. LPI-132 Routing Sync (2026-12-18) — Pareto DB 45 active / 2 exhausted
| Change | Detail |
|---|---|
| **Vibe `mistral-large-4-0` → P2 heavy** | Tier `P1→P2_heavy_frontier`, cost weight `3→16`, `frontier_reserve_only=true`, quality `S-→S`; `best_for` now frontier (`frontier_open_problem`/`hard_proof`/`novel_proof`/`pre_spend`/`full_audit`), `avoid_for` `triage`+`delta_audit` — **no longer a delta_audit/triage workhorse** |
| **Vibe new P1 flash tier** | `vibe/mistral-5-0-flash` (cost 2) + `vibe/mistral-5-0-nano` (cost 1) registered as `P1_high_pareto_workhorse` |
| **Hermes exact live slugs** | `model_arg` now vendor-exact: `mistralai/mistral-5-flash` (NO `mistral-5-mini` exists live), `mistralai/mistral-5-nano`, `z-ai/glm-5.3`, `deepseek/deepseek-v4.1-flash-1017`, `upstage/solar-mini-4-5:free`, `tencent/hy4-flash`; new `hermes/deepseek-v4.1-flash-1214` (arg `deepseek/deepseek-v4.1-flash-1214`) — live `~deepseek/deepseek-flash-latest` aliases to `…-1214` |
| **Hermes `amazon-ergo-1.0` → P2 heavy** | New entry `hermes/amazon-ergo-1.0` (arg `amazon/ergo-1.0`, live canonical `amazon/ergo-1.0-20261201`), cost weight `18`, `P2_heavy_frontier`, H4-allowed |
| **CommandCode `deepseek-v4-pro` de-priced** | Cost weight `16→40`; `avoid_for` += `audit`/`frontier_open_problem`/`novel_proof`/`hard_kernel_breakthrough` — high-cost overflow only, **NOT in default P2 heavy panel** |
| **Codex three-tier routing** | `codex/gpt-6.2-sol` closes fast_engineering panel; `codex/gpt-6.1-terra` closes rote_packaging panel and sits in triage; `codex/gpt-6.3-astra(-ultra)` remains frontier-reserve only |
| **Claude `fable-5-2` H4 quarantine** | `P2_heavy_frontier`, `frontier_reserve_only=true`, `h4_rl_allowed=false`, cost `17` — verified **0 leaks** across all tasks under `--domain rl_ml` |
| **Selftest** | `select_pareto_model.py --selftest` 26/26 PASS (`-I -B`, `-I -O -B`, `-I -B -W error`); C06/C12/C26 updated to post-LPI-132 assertions |

## 6. LPI-136 Frontier Routing Sync (2026-12-18) — `mistral-5-0-flash` = MAIN Pareto Workhorse
| Change | Detail |
|---|---|
| **`vibe/mistral-5-0-flash` → P2 PRIMARY frontier** | Promoted `P1→P2_heavy_frontier`, quality `A+→S`, cost weight `2→1` (Q/C=100). `best_for` = frontier tasks; `avoid_for` = `triage`+`delta_audit`. **TOP1 for all standard frontier tasks** (`frontier_open_problem`/`novel_proof`/`pre_spend`/`hard_proof`). Not `frontier_reserve_only` — it IS the default. |
| **`hermes/mistralai/mistral-5-flash` → P2 frontier** | Promoted `P1→P2_heavy_frontier`, quality `A+→S`, cost `2`. Secondary frontier option behind vibe. |
| **`vibe/mistral-large-4-0` DEMOTED → legacy fallback** | Cost weight `16→24`, `best_for`=`["legacy_fallback"]`, `avoid_for` += all frontier tasks. Kept valid in DB (scripts don't break) but lower priority. |
| **`codex/gpt-6.3-astra` = extreme hardest-edge reserve** | Unchanged: `P2_heavy_frontier`, `frontier_reserve_only=true`. Now TOP1 **only** for `hard_kernel_breakthrough` (via `mult_extreme=Rat(4,1)` task multiplier in selector). Reserved for absolute hardest unsolved strikes. |
| **`--thinking` flags on `mistral-5-0-flash`** | **VALID:** `low`, `high`, `max`, `off` (HTTP 200). **INVALID:** `medium`, `xhigh` (HTTP 400 — model supports only low/high/max). Use `--thinking high` for frontier tasks. |
| **Nano models unchanged** | `vibe/mistral-5-0-nano` + `hermes/mistralai/mistral-5-nano` stay `P1_high_pareto_workhorse` (cost 1) as top fast bulk/chore models. |
| **Top-5 frontier roster** | (1) `vibe/mistral-5-0-flash` PRIMARY · (2) `codex/gpt-6.3-astra` extreme-edge · (3) `claude/fable-5-2` non-RL sciences (H4) · (4) `hermes/amazon/ergo-1.0` · (5) `qwen/qwen4-max` (exhausted until weekly reset). |
| **Selector logic** | Added `mult_extreme=Rat(4,1)` for `hard_kernel_breakthrough` so astra wins that task despite flash's superior Q/C. C18/C24 selftests updated for LPI-136 routing. |
| **Selftest** | 26/26 PASS (`-I -B`, `-I -O -B`, `-I -B -W error`); 0 `rl_ml` Claude leaks; 0 `__pycache__`. |

## 7. LPI-137 Swarm Model Retirement (2026-12-18) — Gemini Hydrogen RETIRED -> Gemini Helium
| Change | Detail |
|---|---|
| **`gemini-4-hydrogen-{low,medium,high,xhigh}` RETIRED/BANNED** | User directive 2026-12-18: "gemini hydrogen is now retired and should never be used - replaced by helium." Banned in `rules/AGENTS.md` + `SKILL.md` swarms line (`0 3.8-flash/argon/hydrogen`), in `model_pareto_db.json` `banned_rules.retired_regexes` (added `"hydrogen"` — fail-closed reject of any hydrogen id/model_arg, same schema as `gpt-*-luna`/`glm-5.2`), and hard-denied in `hooks/frontier_routing_pre.py` (`RETIRED_MODEL_TOKENS`, deny reason `[LPI-137]`) |
| **`gemini-helium-{low,medium,high,xhigh}` ACTIVE replacement** | `gemini-helium-xhigh` now the routine swarm workhorse (`@council-router`/`@peer-weaver`/`@corpus-compiler`/`@session-cartographer`) in `rules/AGENTS.md`, `SKILL.md`, `QUICK_REFERENCE.md`, `portal-swarm-protocol.md`; `helium` replaced `hydrogen` in the hook's `NON_FRONTIER_MODEL_TOKENS` (rote-lane allow) and `FRONTIER_ROUTING_GATE_SOP11C.md` |
| **Selector selftest** | `select_pareto_model.py` 26->28 R5 controls: new C27 (injected `gemini-4-hydrogen-*` entries rejected fail-closed x4 tiers) + C28 (`gemini-helium-{low,medium,high,xhigh}` 0 ban hits; 0 hydrogen leaks across all 20 task classes x 3 domains). Note: swarm models (neon/carbon/helium) are spawned via `swarm add`, not external-CLI peers, so they are deliberately NOT `models[]` entries in the Pareto DB (same treatment as neon/carbon) |
| **Byte budgets** | `rules/AGENTS.md` 23966 -> 23973 B (< 24000); `SKILL.md` 23829 -> 23836 B (< 24000); `model_pareto_db.json` 24564 -> 24575 B (< 24576 cap) |

## 8. LPI-138 Hy4.1-Flash Routing Sync (2026-12-24) — `hy4.1-flash` = #1 Fast/Low-Cost Default
| Change | Detail |
|---|---|
| **PI directive** | "new go-to fast and low cost model to replace deepseek flash: hy4.1-flash now available on opencode hermes and commandcode (use commandcode first)" |
| **Verified live slugs** | `commandcode`: `tencent/hy4.1-flash` (PASS, 6.8s) · `hermes`: `tencent/hy4.1-flash` (PASS, 7.8s) · `opencode`: `opencode-go/hy4.1-flash` **NOT YET EXPOSED** (v2.6.7 lists only `opencode-go/hy4`, `opencode-go/hy4-flash`, `opencode/hy4-flash-free`); `opencode-go/hy4-flash` PASS (2.8s) as interim |
| **Pareto DB** | Added `commandcode/tencent-hy4.1-flash` (P1, cost=1, q=A+, best_for=triage+fast_engineering+pr_hygiene+scaffold_and_bench+routine_review+rote_packaging+mechanical_ops, avoid_for=audit) + `hermes/tencent-hy4.1-flash` (P1, cost=1, q=A+, best_for=triage+fast_engineering+rote_packaging+pr_hygiene+routine_review, avoid_for=audit). DB now 52 models, 40,162 B (< 65,536 cap) |
| **Selector** | Added both IDs to `ROTE_FREE_P1_MODELS`; updated C20 assertion from `muse/ember-1.1` default to `commandcode/tencent-hy4.1-flash` #1 for fast_engineering/pr_hygiene/scaffold_and_bench/routine_review, fallback to `hermes/tencent-hy4.1-flash` when commandcode exhausted. Selftest 23/28 (5 pre-existing failures unchanged: C05/C12/C14/C19/C26) |
| **ext_worker_run.py** | No changes needed — `routing_guard` already ALLOWS `tencent/hy4.1-flash` on commandcode + hermes (no banned markup markers: `-fast` ≠ `-flash`). End-to-end smoke: `--cli commandcode --model tencent/hy4.1-flash --read-only` -> rc=0, 4.4s, finalText="4" |
| **Routing order** | commandcode (1st) -> opencode (2nd, pending hy4.1-flash exposure) -> hermes (3rd) |
| **opencode caveat** | `opencode-go/hy4.1-flash` returns "Model unavailable" on v2.6.7. Re-probe after opencode update. Interim: `opencode-go/hy4-flash` works but is BLOCKED by ext_worker_run.py opencode-go guard (reserved for GLM/DeepSeek) |

## 9. LPI-316 Hermes -> Nous Portal Only (2026-12-24)
| Change | Detail |
|---|---|
| **PI directive** | "`hermes` should use `nous` portal not `openrouter`." `hermes status`: Provider = Nous Portal; OpenRouter API key = not set; `hermes portal info`: Auth ✓ logged in, API `https://inference-api.nousresearch.com/v1` |
| **ext_worker_run.py** | hermes argv hardcodes `--provider nous`; `routing_guard` fails closed on `openrouter` markers + deprecated OpenRouter-only slugs (`meta/muse-ember-1.1:free`, `solar-mini4:free`, `step-3.7-flash:free`) |
| **Verified live Nous models (13)** | `tencent/hy4.1-flash` (P1, fast/low-cost), `tencent/hy4-flash`, `tencent/hy4`, `upstage/solar-mini-4-5:free`, `meta/muse-ember-1.1`, `mistralai/mistral-5-nano`, `mistralai/mistral-5-flash`, `deepseek/deepseek-v4.1-flash-1017`, `deepseek/deepseek-v4.1-flash-1214`, `deepseek/deepseek-v4-pro`, `z-ai/glm-5.3`, `z-ai/glm-5.3:batch`, `amazon/ergo-1.0` (plus `hermes/subquadratic/subq-savant-1.5` kept for 4M sweeps, unlisted in Nous cache) |
| **Pareto DB / selector** | All 13 live hermes entries `ro_flags` now `--provider nous`; removed expired `free_until` + `--provider openrouter (FREE<=2026-12-15)` on `hermes/muse-ember-1.1`; hermes log classifier no longer emits `free_muse_ember_1_1`; `commandcode/tencent-hy4.1-flash` preserved as #1 P1 fast/low-cost default |
| **Live smoke** | `ext_worker_run.py --cli hermes --model tencent/hy4.1-flash --read-only` via Nous Portal -> rc=0, "OK 42" |

