# Brief: `aletheia-ethos-updater` (Bake Build-in-Public PR-First Ethos & Active External-CLI Peer Collaboration Formally Into Aletheia Plugin)

## Mission (PI Standing Architectural Directive — 2026-12-06)
The PI gave two explicit, permanent directives to bake **firmly and formally into Aletheia** (`$HOME/.gemini/config/plugins/aletheia-research/`):
1. **Build-in-Public PR-First Ethos (Focus on Quality, Cut Verification/Sanitization Overhead):**
   - ALL our org repos (`siliconcordat`, `aska-physical`, `Foundation-0`, `Moissanite-Labs`, `Proven-Commons`, `ahrazzle`) are **public** ("build in public") AND already enforce **branch protections requiring PRs + peer review before merge**.
   - Therefore, the swarm MUST **push branches and open PRs freely as they work** across our org repos to capture value continuously — **focusing engineering effort on real technical/scientific quality** (real proofs, real kernels, real math/ML experiments, honest results, passing tests) rather than burning cycles on heavy meta-verification / sanitization / multi-round AST-symlink-hashlib-shadow paranoia theater!
   - **Lean Non-Negotiable Guardrails to KEEP (fast & practical, zero theater):**
     - `0` secrets/API keys (`chabi/*`, tokens), `0` Meta `HOLD_PRIVATE_TOS` raw API outputs, `0` binary weights (`WEIGHTS=0`) in git.
     - Real technical quality: passing tests, real `lake build` + `leanchecker --fresh RC=0` for Lean, honest Law-4 reporting (no fabricated numbers), and natural `apros` voice on public PRs/READMEs.
     - Reserve strict pre-spend / multi-arch blinded gates for **real paid cloud/API spend** (e.g., Modal H200 / Meta expiring credits) and **third-party external repo PRs** (`SOP-23`, PI sign-off required) — NOT as multi-round push blockers on our own branch-protected org PRs!
2. **Active External-CLI Peer Collaboration & Cost-Quality Model Diversity (Not Audit-Only!):**
   - Firmly record & elevate our **8 external CLI harnesses / 13+ model families** as **first-class active peer collaborators** across research, co-design, Lean theorem proving, code/kernel implementation, debugging, and multi-perspective synthesis — NOT merely read-only post-hoc auditors!
   - Codify and prominently reference our researched **cost-quality optimization & model-diversity routing table** across `rules/AGENTS.md`, `skills/aletheia-research/SKILL.md`, `QUICK_REFERENCE.md`, and `profiles/{engineer,shipper,council-router,verifier,probe}.md`:
     - **Devin (`3000.16`):** **`fusion`** (`gpt-6-2-astra` + `swe-2-1`: top tier for weight-space programming, HBRI, ML/kernel engineering; burn pre-reset) + **free unlimited `swe-2-1-*` / `swe-2-flash-*`**!
     - **Qwen (`0.29.0`):** **`qwen4-max`** (ONLY via `qwen` CLI — frontier math/reasoning/proving; `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..1200s`), `deepseek-v4-pro-0813`, `glm-5.3`.
     - **CommandCode (`1.93.6`):** High-diversity GOAT 10x (`deepseek-v4-pro`, off-peak `deepseek-v4.1-flash`, `glm-5.3`), **`thinkingmachines/inkling-2-mini`**, `mimo-v2.6`, `hy4`, `qwen3.7-flash` (keep existing bans: no `-ultrafast`/`-fast`/`flashx`/peak DS/`qwen4-max`/`gpt-*-luna`).
     - **Vibe (`3.1.4`, 2x Pro + `$100` API):** **`mistral-large-4-0`**, `zai-glm-5-3`/`flash`, `deepseek-v4-1-flash-1017`.
     - **Hermes (`v0.23.4`):** Ultra-low-cost diversity — `:free` (`tencent/hy4-flash:free`, `solar-mini4:free`, `step-3.7-flash:free`), `solar-mini4.5`, `deepseek-v4.1-flash-1017`, `:batch` (~50% off GLM-5.3/DS-Flash/Kimi), paid `deepseek-v4-pro`/`glm-5.3`.
     - **OpenCode (`v2.4.2+`):** Free ZDR `opencode/{deepseek-v4.1-flash-free, hy4-flash-free}` + `opencode-go` (`glm-5.3` 20x ZDR flat / `glm-5.3-flash` 6x / off-peak `deepseek-v4.1-flash` 10x when quota active).
     - **Muse (`1.4.25`):** `muse-wonder-full-1.0` / `wonder-1.0` / `ember-1.0` / `spark-1.3` (non-RL offload).
     - **Claude (`2.1.332` — STRICT `H4` KEPT INTACT!):** 0 Claude on RL/post-training/ES/LoRA-ES/quant/model-arch/inference/WSP; non-RL ONLY: `claude-opus-5-5` (UI/UX, design, systems/FV, prose), `fable-5-2`, `sonnet-5-5`.
   - Document concrete invocation patterns (`scripts/ext_worker_run.py` & direct CLI peer calls) inside `profiles/engineer.md` and `QUICK_REFERENCE.md` so ANY worker naturally collaborates with external CLI peers on hard problems instead of working isolated in a single model monoculture!

## Execution Plan (Safe, Backed Up, Validated)
1. Inspect existing plugin files (bounded slices `<=120L` via `rg -n` + `read_file`):
   - `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (MUST stay `< 24,000 B`! Trimming the excessive meta-sanitizer boilerplate in `SOP-11` gives us clean headroom while making `AGENTS.md` crisper!)
   - `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md`
   - `$HOME/.gemini/config/plugins/aletheia-research/QUICK_REFERENCE.md` (check exact path under plugin dir!)
   - `$HOME/.gemini/config/plugins/aletheia-research/profiles/{engineer,shipper,verifier,council-router,probe}.md` (respect existing profile byte caps `< 12,107 B` / `< 16 KB` so `kaizen` & loader checks pass!)
   - Check any existing cost-quality harness research docs in `$HOME/Projects/expedition/` (e.g., `rg -l "cost-quality\|commandcode\|opencode-go\|hermes.*batch"` in `cartography/` or `docs/`) so we faithfully link and preserve all prior cost-quality optimization research!
2. Back up all modified plugin files cleanly to `$HOME/Projects/expedition/scratch/aletheia_ethos_backup_dec06/` BEFORE editing.
3. Apply crisp, surgical, coherent edits across `AGENTS.md`, `SKILL.md`, `QUICK_REFERENCE.md`, and `profiles/{engineer,shipper,verifier,council-router}.md`:
   - Re-frame **SOP-11** as **"Active External-CLI Peer Collaboration, Cost-Quality Routing & Multi-Arch Verification (8 CLIs / 13+ Families)"** (making active peer collaboration + cost-quality diversity first-class, while keeping `H4` 0-Claude-on-RL intact and cutting meta-sanitizer bloat!).
   - Re-frame **SOP-11b / SOP-14 / SOP-15** as **"Build-in-Public PR-First Continuous Org Capture"** (all our org repos are public + branch-protected PR-reviewed; push branches & open PRs freely as we work; keep lean non-negotiables [0 secrets, 0 Meta raw outputs, `WEIGHTS=0`, real tests/`leanchecker`, `apros` prose]; ban verification/sanitization theater on our own org PRs; reserve heavy pre-spend gates for paid spend & 3rd-party PRs!).
   - Keep **Laws 1–5** (scientific rigor, exact oracles, honest novelty, zero smuggling) 100% intact — distinguish **scientific rigor** (keep!) from **bureaucratic sanitizer/meta-harness theater** (cut!).
4. Run ALL plugin validation & health gates:
   - Verify `wc -c rules/AGENTS.md` `< 24,000 B` and every `profiles/*.md` passes byte cap & loader tests!
   - Run `agy plugin validate --strict` (check exact invocation path in `KAIZEN_WEAVER_V5_RECEIPT.md` — `RC=0`!).
   - Run `aletheia diagnose` (`HEALTHY 100.0`, `alerts=0`!).
   - Run plugin/CLI unit tests if present (same suite `kaizen-weaver-v5` ran!).
   - Append concise changelog entry to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Write concise receipt to `$HOME/Projects/expedition/scratch/ALETHEIA_ETHOS_UPDATE_RECEIPT.md` (exact modified files, byte counts, backup path, validation RCs, SHA-256).
6. End your FINAL turn with BOTH:
   - `post_message` (`<=8L`, `<=1,500 B`, tagged `[done]`, modified files, `AGENTS.md` byte size, `agy plugin validate --strict` & `diagnose` status, receipt path + SHA-256).
   - `swarm_wait(since=<latest_seq>)` in the same turn.
