# Mission: `baseten-recursive-loom` — ALETHEION SURGE Strike 4: Live Closed-Loop *Proof-Carrying Recursive Harness* (`Baseten $100` Truss/Training/Sandboxes + `Modal ahraz-arifuddin $30` H200)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## HARD COST, TEARDOWN & SECURITY GUARDRAILS (NON-NEGOTIABLE!)
- **Budget Cap:** **`<= $20.00` total** across Wave 1 (`<=$12` Baseten out of `$100` + `<=$8` Modal out of fresh `$30` on active profile `ahraz-arifuddin`!).
- **ZERO Commodity LLM Spend on Baseten:** Do NOT call Baseten Model APIs for generic chat! Use Baseten STRICTLY for **`api.baseten.co/v1/{models (Custom Truss), training_projects, sandboxes/instances}`**!
- **MANDATORY AUTO-TEARDOWN:** Load `$HOME/Documents/aletheia/setup/chabi/b10.txt` strictly in-memory (`utf-8-sig`, NEVER print/echo/log/commit any API key!). ALWAYS shut down/delete any Baseten sandbox/Truss deployment (or scale-to-zero) and stop any Modal app cleanly on exit, verifying `0` active billable containers before `[done]`!
- **ZERO Local GPU (`K-06`):** All 31B/model GPU work runs strictly on remote Baseten / Modal GPUs!
- **ZERO Claude (`H4`)** & zero secrets/host paths in study artifacts.

## Scientific & Hackathon Objectives (HALO Flagship #1 *Proof-Carrying Loom* + `Moissanite-Labs/{weft,exo}` + `Foundation-0/wc-spec`!)
1. **Probe Baseten Infrastructure Capabilities Live (`<$0.25`):**
   - Query `api.baseten.co/v1/models`, `v1/training_projects`, and `v1/sandboxes` (check exact available endpoints, GPU types, scale-to-zero Truss support, and sandbox isolation) + verify `modal profile current == ahraz-arifuddin`.
2. **Build & Execute the REAL Closed-Loop Recursive Harness (`studies/baseten_recursive_loom/`):**
   Fuse FIVE already-verified breakthroughs from our stack into ONE live self-improving formal-verification loop:
   - **(a) Hardened `Oracle-Lock` Lean 4.36.0 Verifier (`gVisor` `O_DIRECTORY|O_NOFOLLOW` hardened `oracle_lock_fs.py` — `17/17` Blinded PASS!):** Runs `leanchecker --fresh` + `#print axioms` inside an isolated Baseten Sandbox (`v1/sandboxes`) or Modal isolated container (`0` Choice/sorry/`grind`/`ofReduceBool`).
   - **(b) Mechanical `Pure-Init` Choice-Eliminator (`EXP-PURE-INIT-AXIOM-TOMOGRAPHY` — `15/15` Blinded PASS, `56/57` rescue!):** Whenever the model emits a proof that compiles in Lean 4.36.0 ONLY via `Classical.choice` or `constructor <;> omega` struct leaks, the harness mechanically rewrites it into a **verified Pure-`Init` proof** (`leanchecker --fresh RC=0`) and logs the **exact self-supervision delta `(raw_choice_proof -> purified_pure_init_proof)`**!
   - **(c) Live Recursive Update Loop (`CISPO` + `weft` 2-Class `BetaEdit`):** Feed the newly harvested verified deltas (from real `wc-spec` R05 / unseen Lean rollouts) into a **LIVE recursive update epoch** (using Baseten `v1/training_projects` if directly invocable via API, OR Modal `ahraz-arifuddin` `1x H200` for the fast LoRA/`CISPO`/`BetaEdit` epoch while serving/sandboxing on Baseten Truss + Sandboxes — verify exact live execution on BOTH platforms!).
   - **(d) Zero-Oracle `Certified Rank-Growth` + `siliconcordat/warp` (`<5ms`) + McNemar Gate:** Gate the recursive weight update using non-oracle spectral rank-growth & alignment checks (explicitly testing BOTH benign coherent updates — inspired by our live `wc-spec` R05 step-80 `5->10/30` jump! — AND a deliberate R5 adversarial reward-hack/collapse update that MUST be caught and rolled back in `<5ms` via `warp`!).
   - **(e) Live Endpoint / HALO `EnvironmentBase` Integration:** Wire a clean, verified HALO `EnvironmentBase` + MCP tool interface (`studies/baseten_recursive_loom/halo_env/`) + Baseten Truss scaffold so the whole *Proof-Carrying Loom* plugs straight into `whitecircle/halo@competition` (`Dec 13`) AND advances `Moissanite-Labs/weft` + `exo` + `siliconcordat`!
3. **Measure Honest Closed-Loop Delta (Zero Hype — Law 4!):**
   - Measure BEFORE vs AFTER the recursive harness loop on held-out unseen Pure-`Init` Lean theorems (matched 1-turn `pass@1`, mechanical Choice-Eliminator lift, post-recursive-update `pass@1` + McNemar `p`-value, exact `warp` rollback latency on the R5 adversarial injection, and exact `$` spent on Baseten + Modal!).
   - Report honestly whether the single recursive epoch gives a statistically significant lift or `PARTIAL` (preserving locked `sft_fallback` / McNemar rollback if no improvement!).
4. **Teardown, Verify & Log:**
   - Shut down/scale-to-zero/delete all Baseten sandboxes/deployments & Modal containers; verify `ACTIVE_CONTAINERS=0`.
   - Run `3x -I -B` deterministic verification on local verifier/oracle/harness tests (`0` bare `assert`s), `aletheia mutate` 100% kill rate on core harness gate logic, `audit-check --safety-scan --include-host-hygiene` exit 0 (`WEIGHTS=0`, `PYCACHE=0`, `0` secrets/host paths), regenerate `SHA256SUMS`.
   - Write `$HOME/Projects/expedition/verification/reports/BASETEN_RECURSIVE_LOOM_REPORT.md`, update `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (exact Baseten + Modal `$` spent!), `frontier_portals.md`, and `AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, exact Baseten+Modal `$` spent, `ACTIVE_CONTAINERS=0`, report path + SHA-256 + closed-loop before/after numbers) + `swarm_wait(since=<head>)` in the same final turn!
