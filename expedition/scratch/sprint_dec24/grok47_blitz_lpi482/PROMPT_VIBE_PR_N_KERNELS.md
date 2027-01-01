# Phase-2 Packaging & PR N — `Moissanite-Labs/kernels`: Exact RoPE Commutant Lower Bound, Intraplane-Axis Barrier, Zero-Extra-Arithmetic Table Gauge, Hybrid MLA, & QK-Norm Grouping Optimum

FIRST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/references/SHIPPING_AND_OPS_CHECKLIST.md`! Every single external prose file (README + PR title/body + live read-back) MUST pass `verify_apros_gate.py --dupes --strict` with `0 failure(s), 0 warning(s)` (British English, ZERO em/en dashes, ZERO curly quotes, ZERO `/home/<user>` paths, ZERO internal IDs like `LPI-*`/`SOP-*`/`G3`/`Track *`, ZERO vendor/model/CLI names, include the required automated-posting blockquote in the PR body!).

## Authoritative Verified Sources (Cross-Check Everything!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/GROK_ENGINEERING_GLD_SILICON_MAP.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_grok47_physics_silicon/SYNTHESIS_PHYSICS_SILICON.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_grok47_physics_silicon/ASTRA_THEOREMS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_grok47_physics_silicon/astra_verify.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_grok47_physics_silicon/astra_cliffs.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_grok47_physics_silicon/mistral_silicon_verify.py`

## CRITICAL MATHEMATICAL CHECK BEFORE WRITING
Carefully inspect `ASTRA_THEOREMS.md` and `astra_cliffs.py` for the **exact matrix multiplication order** of the zero-extra-arithmetic precomputed RoPE table gauge (`H R_i` vs `R_i H` in row-vector vs column-vector convention!). For column vectors $q_i, k_j \in \mathbb R^2$: $(H R_i q_i)^T (H^{-T} R_j k_j) = q_i^T R_i^T H^T H^{-T} R_j k_j = (R_i q_i)^T (R_j k_j)$ (whereas for row vectors $q_i^T R_i^T H^T$ it's right-multiplication!). Verify the EXACT algebraic identity AND exact numerical score error (`< 1e-14`) in BOTH independent Python scripts so the README and code are 100% rigorous and crystal clear! Also note honestly the `8 vs 2` coefficient memory-table trade-off (same 4 multiplies + 2 adds per 2D pair, no wall-clock speed claim without GPU hardware benchmark!).

## Task (Clean Self-Contained Package + Dual R4 Parity + Live PR on `Moissanite-Labs/kernels`)
1. Shallow-clone `Moissanite-Labs/kernels` into `/tmp/pr_n_kernels_work` (`git clone --depth 1 https://github.com/Moissanite-Labs/kernels.git /tmp/pr_n_kernels_work`).
2. Create branch `feat/rope-commutant-table-gauge-mla-qknorm` and folder `studies/rope_commutant_table_gauge/` containing:
   - `README.md` (clean technical monograph in Raz's voice per `apros`, `0/0` strict gate! Present the 3-Tier Attention Commutant Dichotomy: exact RoPE commutant $(\mathbb R_{>0}\times \mathrm{SO}(2))^{d/2}$ and sharp fixed-score lower bound $\sum_m \|Q_m\|_F\|K_m\|_F/\|S\|_F$, the intraplane-axis skew barrier under weight-only folds, the zero-extra-arithmetic precomputed per-plane table gauge $H R_i / H^{-T} R_j$ [exact column-vector convention, 4 mults + 2 adds, 8 vs 2 table entries], Hybrid MLA decoupled NoPE+RoPE fold + shared GQA gauge, sharp QK-Norm editable-gain grouping optimum by equal $|\gamma_{q,i}\gamma_{k,i}|$, and the bridge to `#123` and `#124` for Key-Centering + 2-limb Ozaki + certified preimage routing!).
   - `verify_rope_commutant_gauge.py` (clean R4 verifier, **ZERO bare `assert`s**, CPU-only, byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`!).
   - `independent_oracle_rope_commutant.py` (completely independent zero-shared-code CPU verifier checking: distinct-frequency commutant exactness, nuclear-norm floor via thin SVD `||Q K^T||_*` [note the fixed `QK^T` vs `Q^T K` bug!], intraplane-axis lower bound, exact zero-extra-arithmetic table gauge invariance `< 1e-13` and $\kappa_F$ reduction `10.437 -> 6.759`, Hybrid MLA `482.8 -> 5.55`, QK-Norm grouping optimum, and BF16/FP16 top-1 flip reduction under Key-Centering + certified router!).
   - `SHA256SUMS.txt` verified via `sha256sum -c`.
3. Verify ALL gates before pushing:
   - Zero bare `assert`s in `*.py`.
   - 3-mode byte-identical parity on BOTH scripts.
   - Zero `/home/<user>`, zero secrets, zero internal IDs/vendor names (`grep -rnE '/home/|LPI-|SOP-|grok|astra|mistral|gemini|claude|codex' studies/rope_commutant_table_gauge/` returns NOTHING!).
   - `verify_apros_gate.py --dupes --strict studies/rope_commutant_table_gauge/README.md` -> `PASS` (`0 failure(s), 0 warning(s)`).
4. Push `feat/rope-commutant-table-gauge-mla-qknorm` to `origin` and open PR on `Moissanite-Labs/kernels`.
5. **LIVE READ-BACK CHECK:** `gh pr view <PR_NUM> --repo Moissanite-Labs/kernels --json body -q .body > /tmp/pr_n_live.md && verify_apros_gate.py --dupes --strict /tmp/pr_n_live.md` -> `0 failure(s), 0 warning(s)`!
6. Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/PR_N_KERNELS_RECEIPT.md` (`<=35` lines) with exact PR URL, commit SHA, R4 3-mode hashes, `sha256sum -c` output, and live `apros` `0/0` verdict.
