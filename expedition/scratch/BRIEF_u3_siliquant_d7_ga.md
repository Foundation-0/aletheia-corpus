# Worker Brief: `u3-siliquant-d7-ga` — `U-3` (`EXP-SILIQUANT-GA-2PCT-S222-CW120R`) & Row 16 (`EXP-SILIQUANT-D7-H8D-COMMUTATOR-FIX`)

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `apros` skill `$HOME/.agents/skills/apros/SKILL.md` for PR prose).
- **STRICT `H4` (`0` Claude):** This is quantization/model-arch work — ZERO Claude CLIs or models. Non-Claude peers (`devin`, `qwen`, `commandcode`, `opencode`, `vibe`, `hermes`) are available via `ext_worker_run.py` if helpful.
- **HOST RAM GUARD (`MemAvailable ~3.9 GiB`):** **STRICTLY ZERO multi-GB local LLM loading** (do NOT load Gemma-3 12B or any multi-GB weights locally!). Keep RAM `<1.5 GiB` via exact-$\mathbb{Z}/\mathbb{Q}$, NumPy, and synthetic/small-tensor PyTorch CPU runs. Stage any Gemma-3-12B Modal/Brev benchmark script as `--dry-run`-verified only (`$0` cloud spend!).
- **SOP-11b (Build-in-Public PR-First):** Inspect `Moissanite-Labs/siliquant` open PRs (`#143`, `#144`, `#145`) first so we branch cleanly off `main` (or cleanly atop verified base) with zero conflicts!
- **No internal IDs** (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `#7xxx`), no `/home/<user>` paths, no secrets, `PYTHONDONTWRITEBYTECODE=1` (`0` `__pycache__`).

## Mission (`U-3` `EV/cost = 51/2` + Row 16 `EV/cost = 18/1`)
1. Inspect `Moissanite-Labs/siliquant`, `Foundation-0/math0#82` (`HeteroscedasticCommutator.lean` [`27651/4`, exact Cayley `(15/17, -8/17)`]), `cartography/UNLOCK_FRONTIER.md` §48, and existing `S220`/`S222` `k_bias` & `CW(3840,100)` code/notes in `$HOME/Projects/expedition/`.
2. Implement and verify in `Moissanite-Labs/siliquant`:
   - **Part 1 — Heteroscedastic Diagonal-Orthogonal Commutator Fix (`[Q, D] != 0`):** Locate the `D7`/`H8D` (or heteroscedastic Hessian/diagonal scaling vs orthogonal rotation) site in `siliquant`, fix the non-commuting order error (`Q D Q^T` vs `D` diagonalization / exact rational Cayley preservation), and verify against an independent zero-shared-code exact-$\mathbb{Q}$ oracle reproducing the `27651/4` commutator defect and `(15/17, -8/17)` Cayley identity.
   - **Part 2 — Top-2% Gather-and-Aggregate (`G&A`) Head Protection + `S220`/`S222` `K3V2` Budget Allocator:** Implement exact-$\mathbb{Q}$ bit-budget accounting and head-selection policy protecting `<=2%` Gather-and-Aggregate attention heads alongside linear-RoPE `0-bpw` `k_bias` (`1183953/500000 = 2.3679 bpw` for `S220` / `453/160 = 2.8313 bpw` for `S222` exact arithmetic verified).
   - **Part 3 — `CW(3840, 100)` (`Q = (1/10) W`, `176/176` pairs) Global-Mix vs Block-Local `I_15 \otimes H_256` Regime Benchmark:** Implement the clean `CW(3840, 100)` transform operator + exact orthogonality/incoherence verifier + controlled CPU synthetic ablation comparing **cross-block correlated spikes** (where `CW(3840,100)` must beat `I_15 \otimes H_256`) vs **block-local spikes** (where `I_15 \otimes H_256` wins — honest Law-4 regime boundary, zero cherry-picking!). Also include a `--dry-run`-verified Modal/Brev benchmark harness script ready for Gemma-3-12B when PI greenlights GPU spend (`$0` spent now).
3. Verify thoroughly:
   - Independent exact-$\mathbb{Q}$ oracle (`fractions.Fraction`) + `3x` Python test matrix (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s in core logic).
   - `aletheia audit-check` PASS (`0` leaks/host paths/pycache).
4. Ship:
   - Push feature branch & open Build-in-Public PR to `Moissanite-Labs/siliquant` with `apros` prose (`0` internal IDs).
   - Write compact `FINDINGS.md` (`<=30L`) in repo PR AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U3_SILIQUANT_DEC08.md` (`<=30L`: exact claims, formulas, ablation numbers, exact-$\mathbb{Q}$ receipts, PR URL/SHA, `sha256`).
   - Post `[done]` on the swarm board (`<=8L`, `<=1,500 B`) citing the findings path + SHA-256 + PR URL + verdict, and call `swarm_wait` in the same final turn.
