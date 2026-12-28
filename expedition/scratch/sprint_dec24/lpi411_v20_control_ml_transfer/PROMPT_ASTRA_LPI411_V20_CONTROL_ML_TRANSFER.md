# Stage-2 ML, State-Space & Control-Loop Transfer of `[REDACTED_SECRET:private_org_ref]#60` (Discrete Control Theory, Stability & Waterbed)

You are building an independent, exact-verified, publication-grade Stage-2 ML/Systems transfer deliverable for `Moissanite-Labs/weft-loom` (`studies/control-stability-waterbed-ml-transfer/`), transferring the proved control-theoretic laws of `[[REDACTED_SECRET:private_org_ref]#60](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/60)` into controlled synthetic CPU-only ML, state-space recurrence, routing, delayed-update, and quantized-loop regimes.

## Primary Inputs (Read First!)
1. Companion pure-math deliverable (`[REDACTED_SECRET:private_org_ref]#60` — **DO NOT MODIFY**):
   - `$HOME/Projects/expedition/scratch/sprint_dec24/v20_control_stability_waterbed/deliverable/`
   - Inspect `README.md`, `FINDINGS.md`, and `lean/` (reuse companion pure-math theory modules byte-identically under `lean/` and verify their exact SHA-256 digests in `lean/check.sh`!).
2. Recent gold-standard sibling transfer deliverable (`Moissanite-Labs/weft-loom#78`) for exact packaging/schema conventions:
   - `$HOME/Projects/expedition/scratch/sprint_dec24/lpi410_v19_packing_gyro_fab_ml_transfer/deliverable/`
3. Mandatory external writing skill (READ FIRST before writing `README.md`, `FINDINGS.md`, `REPORT.md`):
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Strict Safety, Hygiene & Scope Rules
- **CPU-Only (`CUDA_VISIBLE_DEVICES=""`):** Zero GPU usage, zero external weights, zero network access.
- **Exact Transfer & Honest Scope (`N0`/`N1`):** State explicitly in all three docs that empirical benchmarks are synthetic CPU-only transfer experiments testing whether the formal control laws appear in controlled discrete ML/SSM/feedback loops; make ZERO claims about large pretrained LLM weights or GPU wall-clock speedups.
- **Strict Cleanliness:** ZERO internal tracking IDs (`LPI-`, `SOP-`, `V20`, `V19`, `Track S`, `CS-`, `K-06`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), ZERO `/home/` host paths, ZERO em-dashes (`—`), ZERO model/vendor/CLI names, ZERO `.lake/`, `__pycache__/`, `.pyc`, or `.html` files inside `deliverable/`!
- **Python Discipline:** All scripts must use pure Python stdlib (no third-party dependencies required), ZERO bare `assert`s (AST-verified!), and produce byte-identical outputs in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`).
- **No Unbounded Processes:** Cap `OMP_NUM_THREADS=4`, never run `pkill -f`, `killall`, or `leanchecker --help`.

## Exact Deliverable Layout
Create `$HOME/Projects/expedition/scratch/sprint_dec24/lpi411_v20_control_ml_transfer/deliverable/`:
1. **`lean/` (`Init`-only Lean 4.37.1, zero Mathlib, zero `sorry`/`axiom`/`native_decide`):**
   - Reuse the companion pure-math theory modules from `$HOME/Projects/expedition/scratch/sprint_dec24/v20_control_stability_waterbed/deliverable/lean/` byte-identically (verify exact SHA-256 parity in `lean/check.sh`!).
   - Add new `Transfer*.lean` modules proving `>= 25` new `Init`-only transfer theorems bridging the exact control theorems to discrete ML/SSM/routing/delayed-update/clipped-quantization structures:
     1. Hidden unstable state modes under exact pole-zero cancellation (`bounded_output_hides_growth` $\to$ observable loss decays `(1/2)^k` while internal recurrent state norm explodes `2^k`, detected by observability Gramian probe);
     2. Routed / switched Schur-stable recurrent blocks (`[[1/2,4/3],[0,1/2]]` & transpose) diverging `9/4` per 2 steps under rapid switching vs exact stability restoration at minimum dwell time `4` (vs unstable dwell `3`), plus explicit non-monotonicity / reversal when fast regime adaptation is needed;
     3. Discrete sensitivity waterbed (`S + T = 1`, `loop_amplifies`) on residual/denoising feedback operators: suppressing low-frequency disturbance strictly forces high-frequency amplification;
     4. Organic golden-ratio 2-step delayed update stability ceiling (`K^2 + K < 1` $\iff K < \varphi^{-1}$): exact convergent separation `144/233` (stable) vs `89/144` (unstable) with irrational boundary (`no_rational_ceiling`), PLUS the counterintuitive positive regime (`delay_can_help`) where inserting a 1-step delay stabilizes an otherwise unstable oscillatory loop;
     5. Passivity vs small-gain separation (`passive_with_any_gain`): skew-symmetric/passive residual coupling remains strictly contractive at gain products where standard Lipschitz small-gain tests falsely diverge;
     6. Clipped / saturated observer-controller breakdown (`stable_parts_cycle`): combining two individually Schur-stable subsystems (state estimator + saturated update) creates an exact 4-point persistent limit cycle!
   - Provide executable `lean/check.sh` running: companion SHA-256 verification, `lake build --wfail`, `$HOME/.local/bin/leanchecker --fresh` on all `.olean`s, and independent `#print axioms` check across EVERY theorem (only `propext`, `Classical.choice`, `Quot.sound`; report exact total theorem count and axiom-free count!).
   - Clean up `.lake/` completely before sealing `SHA256SUMS` (verify `0` `.lake/` remains in `deliverable/`!).
2. **Controlled Synthetic ML / SSM Transfer Benchmark (`study.py`, `replay.py`, `verify_exact_oracle.py`, `data/*.csv`, `mode_checks.json`):**
   - Implement `>= 20` paired contrasts across `>= 16` paired deterministic seeds covering all 6 control families above — deliberately including BOTH positive transfer regimes AND honest reversals/boundaries (e.g., dwell-time lag hurting abrupt regime shifts, waterbed high-frequency penalty when over-smoothing low frequencies, `delay_can_help` reversing naive "less delay is always better", small-gain bound holding when passivity breaks!).
   - Use exact rational / integer / reproducible float arithmetic where appropriate, exact two-sided sign test p-values with exact rational Holm-Bonferroni adjustment (`fractions.Fraction`), and verify 3-mode determinism (`-I -B`, `-I -O -B`, `-I -B -W error`) into `mode_checks.json`!
3. **Honest Documentation (`README.md`, `FINDINGS.md`, `CONTROL_ML_TRANSFER_REPORT.md`):**
   - Link `[[REDACTED_SECRET:private_org_ref]#60](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/60)` cleanly in `README.md`.
   - Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` strictly!
   - Verify ALL THREE docs pass:
     ```bash
     python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict
     ```
     with **`0 failure(s), 0 warning(s)`**!
4. **Seal `SHA256SUMS` & Write Receipt:**
   - Generate `SHA256SUMS` covering every file in `deliverable/` except `SHA256SUMS`, verify `sha256sum -c SHA256SUMS` `100% OK`, confirm `0` `.lake/`, `__pycache__/`, `.pyc`, `.html`, `/home/` paths, em-dashes, or internal IDs.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/lpi411_v20_control_ml_transfer/ASTRA_LPI411_RECEIPT.md` summarizing theorem counts (reused + new + axiom-free), `leanchecker --fresh` & `#print axioms`, contrast win/loss/tie & Holm counts, 3-mode determinism, `apros 0/0`, and `SHA256SUMS` file count.
   - **Do NOT push or open a PR.** A blinded cross-family auditor will inspect `deliverable/` first.
