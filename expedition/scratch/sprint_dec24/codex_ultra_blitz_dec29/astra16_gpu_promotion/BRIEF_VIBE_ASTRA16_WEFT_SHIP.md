# Ship ASTRA-16 Study (Clean Standalone Public Package) to Moissanite-Labs/weft-loom

Source artifacts: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra16_gpu_promotion/`
Target repo: `Moissanite-Labs/weft-loom` (public org repo; branch `feat/dilated-operator-adaptive-gamma-mixed-graph`, folder `studies/dilated-operator-adaptive-gamma-mixed-graph/`).
Staging directory: `$HOME/.cache/pr_stage/astra16_weft_ship/` (NEVER `/tmp`; delete after live PR verification!).
Target receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra16_gpu_promotion/ASTRA16_WEFT_PR_SHIP_RECEIPT.md` (<= 35 lines).

## Honest Packaging Resolution (ZERO Seal Tampering, ZERO Leaks, 100% Standalone!)
A prior check found that the original host harness (`common.py` / `PREREGISTRATION.json` / `run_r4.py`) pins host-coupled sibling paths (`ROOT.parent / "astra06_..."`) and internal sprint names (`ASTRA-6`/`ASTRA-14`). **NEVER tamper with or forge a hash seal.** Instead, build a **100% honest, self-contained, zero-host-dependency public study package**:

1. **Stage in `$HOME/.cache/pr_stage/astra16_weft_ship/weft-loom`:**
   - Clone `Moissanite-Labs/weft-loom`, create branch `feat/dilated-operator-adaptive-gamma-mixed-graph` off `origin/main`.
   - Create `studies/dilated-operator-adaptive-gamma-mixed-graph/` containing:
     * **Clean empirical datasets (`data/`):** `E1.csv`, `E2.csv`, `E3.csv`, `ENERGY.csv` (inspect every CSV first and verify zero `/home/` paths and zero forbidden internal IDs!). If `NVML_TELEMETRY.json` has zero `/home/` paths and zero forbidden IDs and is `< 2 MB`, include it; otherwise include a clean `ENERGY.csv` + summary metrics table (NEVER commit > 5 MB raw files or host paths!).
     * **Clean self-contained source modules (`src/`):** Copy and cleanly decouple the core math, dynamics, and routing logic (e.g., `equilibrium.py`, `law.py`, `typed_graph_router.py` derived cleanly from `exp3_presync_mixed_graph.py` with zero sibling-directory imports, zero `/home/` paths, zero internal IDs, zero bare `assert`s).
     * **Standalone Zero-Float/Offline Public Verifier (`verify_study.py`):** Write a clean, completely self-contained offline CPU verifier (zero host dependencies, zero sibling paths, zero GPU calls, zero bare `assert`s — raise explicit `ValueError`) that independently verifies:
       1. Exact $\mathbb{Q}(\sqrt{D})$ (`Fraction`-pair) algebraic proof of the optimal gyroscopic preconditioner $\gamma^* = -\frac{bu}{a+\sqrt{a^2+b^2u}}$ and strict contraction $\rho_*^2 < \rho_0^2$ across all `160` (`144` nonzero + `16` zero-skew) test cases!
       2. Exact recomputation of ALL E1, E2, E3, and energy summary metrics & Law-4 verdicts (`E1 Operator PASS / Inertia PARTIAL`, `E2 Adaptive gamma* FALSIFIED`, `E3 Mixed Graph Routing PASS`) directly from `data/E1.csv`, `data/E2.csv`, `data/E3.csv`, `data/ENERGY.csv` using the exact sealed decision rules!
       3. Live CPU execution & exact witness replay of the standalone pre-sync serialization-invariant typed graph layer (`S_perm`, `S_relabel`, `S_interleave`, `S_mixed_batch`, degree-preserving path-rewiring contrast pairs, noncommuting $S_4$ word contrasts, `BagPool` null bound `<= 50%`)!
       4. Deterministic adversarial mutation suite (`>= 60` mutations across algebraic $\gamma^*$ cases, CSV data tables, gate logic, and graph witness verification — **`100%` kill rate, `0` survived**)!
     * **Prose Docs (`README.md`, `REPORT.md`):**
       - Clearly and honestly note in both `README.md` and `REPORT.md` that the original GPU execution harness was sealed under preregistration digest `860f36c7c41f94bae254f97582e08fcd73d7746d65be2ab0d9d02e14aee1e7d6` (passing `100/100` replay mutations on the original host), and that this public package ships the scrubbed, self-contained datasets, exact $\gamma^*$ algebraic proof, standalone typed graph router, and `verify_study.py` audit suite (`WEIGHTS=0`, zero host-specific data paths).
       - Scrub ALL `/home/<user>` paths, ALL internal IDs (`ASTRA-*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `K-06`, `Track S*`), ALL model/vendor/CLI names (`codex`, `gpt-*`, `claude`, `opus`, `gemini`, `mistral`, `vibe`).
2. **Generate `SHA256SUMS` & Run `3× R4` Parity:**
   - Generate `SHA256SUMS` covering every committed file in `studies/dilated-operator-adaptive-gamma-mixed-graph/`.
   - Run `sha256sum -c SHA256SUMS` (`0` failed).
   - Run `verify_study.py` under all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, using standard `python3` or `$HOME/.venvs/aletheia-gpu/bin/python3` — prefer stdlib-only `python3` if possible so anyone can run it without PyTorch!): confirm `rc=0`, empty stderr, byte-identical stdout SHA-256, and `>= 60` mutations killed (`0` survived)!
   - Run a grep audit confirming `0` `/home/` paths, `0` forbidden internal IDs, `0` model/vendor/CLI names, `0` bare `assert`s across the entire study folder!
3. **Mandatory `apros` Writing Gate (`SOP-24`, `0/0`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `REPORT.md`, and staged PR body (`ship_pr_body.md`) — require **`0 failure(s), 0 warning(s)`** on EVERY file!
   - Zero em dashes, zero `@`-mentions, zero stock openings; end PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`
4. **Push, Open Ready PR, Re-Verify Live & Fresh Clone, Delete Staging:**
   - Push `feat/dilated-operator-adaptive-gamma-mixed-graph` to `origin`, open Ready PR against `main` via `gh pr create`.
   - Re-fetch live PR body (`gh pr view <num> --json body --jq .body > ship_live_pr_body.md`) and verify `apros 0/0`.
   - Fresh-clone the pushed branch into `$HOME/.cache/pr_stage/astra16_weft_ship/fresh_verify`, run `sha256sum -c SHA256SUMS` + `3× R4` on `verify_study.py` (`rc=0`, identical SHA-256).
   - Delete `$HOME/.cache/pr_stage/astra16_weft_ship/` completely!
   - Write `ASTRA16_WEFT_PR_SHIP_RECEIPT.md` (<= 35 lines) with live PR URL, commit SHA, `SHA256SUMS` count, `3× R4` stdout SHA-256, mutation kill count, `apros 0/0` proof, and stage cleanup confirmation.
