# Frontier Breakthrough V2 — Breaking the Clockless Silicon Area-vs-Delay-Insensitivity Pareto Wall (GPT-6.3-Astra Round 2 Adversarial Audit, Independent Synthesis & Formalization)

You are performing the **Round 2 cross-family ping-pong adversarial audit, independent verification, and release sealing** of **Frontier Breakthrough V2** (Prover-NRZ + DI-Verifier clockless silicon architecture targeting `Foundation-0/silic0n`).

## Workspace
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v2_silic0n_pareto_break/deliverable/`
- Original R1 prompt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v2_silic0n_pareto_break/PROMPT_OPUS56_FRONTIER_V2_SILIC0N_PARETO_BREAK.md`
- NOTE: `CUDA_VISIBLE_DEVICES=""` is set (CPU-only). Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`. `yosys` and `g++` are installed locally.

## Mandatory Round 2 Adversarial Ping-Pong Checklist
1. **Run & Inspect Everything Round 1 Built:**
   - Inspect `tile_datapath.sv`, `sync_tile_clockgated.sv`, `prover_nrz.sv`, `cells.sv`, `verifier_di.sv`, `baselines/`, `netlists/`, `flow.py`, `formal.py`, `theory_bounds.py`, `hazard.py`, `energy.py`, `bench.py`, `sim.cpp`, `torture.py`, and `run_all.py`.
   - Execute `run_all.py` (and `formal.py`, `hazard.py`, `energy.py`, `torture.py`, `theory_bounds.py`) to capture exact baseline behavior and fix ANY remaining failure (note R1 timed out while tweaking dual-rail flatten order in `formal.py`!).
2. **Ruthless Hardware & Formal Adversarial Audit:**
   - **Yosys Synthesis & Gate-Level SAT Equivalence:** Independently re-synthesize ALL architectures (clock-gated sync baseline, pure Dual-Rail DI baseline, Bundled-Data baseline, and invented Prover-NRZ + DI-Verifier tile) with `yosys` and prove functional equivalence via Yosys SAT (`equiv_make` / `sat -prove`) with ZERO assumptions hidden!
   - **Hazard, Metastability & `100×` Arbitrary-Delay Torture Audit:** Audit `sim.cpp`, `hazard.py`, and `torture.py` for ANY cheating (e.g., hidden global clock, silent delay clamping, skipped wire forks, unmodeled glitches/orphan transitions!). Inject adversarial worst-case skew distributions (`100×`+ gate/wire spread) and verify whether ZERO silent functional corruptions occur — and honestly characterize EVERY residual timing assumption (e.g. exact isochronic-fork or local timing margin)!
   - **Exact-$\mathbb{Q}$ Theory Bounds & Optional Pure-`Init` Lean 4 Check:** Audit `theory_bounds.py` (exact Sperner / completion-detection transition lower bounds and area/energy Pareto ratios using exact `fractions.Fraction` / `int`, zero floats!). If clean and fast (`< 60s`), formalize the core exact discrete/Sperner/prover-verifier soundness lemma in a pure-`Init` Lean 4 file `deliverable/ClocklessPareto.lean` verified via `lean` + `leanchecker --fresh` (zero `sorry`, zero custom axioms).
   - **Negative Controls:** Ensure the verification suite explicitly detects injected faults (removed verifier check, broken ack completion, injected timing hazard, tampered netlist).
3. **Release Runner & `apros 0/0` Documentation (`run_all.py`, `THEOREM_AND_LEAN_BLUEPRINT.md`, `FINDINGS.md`, `README.md`, `AUDIT_ROUND2.md`):**
   - Ensure `deliverable/run_all.py` reproduces Yosys synthesis + SAT equivalence + exact-$\mathbb{Q}$ bounds + C++ torture & energy comparison + negative controls cleanly in `<= 90s` with zero `__pycache__` or stray untracked binaries!
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing prose.
   - Write `deliverable/FINDINGS.md` (`<= 40` lines: exact head-to-head Yosys cell/gate/area table, switching energy, `100×` skew torture pass rate, SAT equivalence proof, exact Sperner/Pareto bounds, honest scope/timing assumptions, `SHA256SUMS` count) and `deliverable/README.md` ready for `Foundation-0/silic0n`.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` exits `0` (`0/0` PASS) on BOTH `README.md` and `FINDINGS.md`, with ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`), ZERO `/home/` paths, ZERO em-dashes (`—`).
   - Seal `deliverable/SHA256SUMS` covering all deliverable files and confirm `sha256sum -c SHA256SUMS` and `run_all.py` BOTH pass 100%.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v2_silic0n_pareto_break/AUDIT_ROUND2.md` ending with `VERDICT: PASS` or `VERDICT: FAIL`.
