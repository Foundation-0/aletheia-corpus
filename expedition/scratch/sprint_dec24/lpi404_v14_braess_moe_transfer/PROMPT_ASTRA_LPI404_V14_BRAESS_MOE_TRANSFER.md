# Stage-2 ML & Inference Systems Transfer Study: Braess Routing Paradoxes, N-1 Outage Cascades, Negative-Stiffness Stabilization, and Momentum/Decay Shock Walls

## Mission & Read-Only Stage-1 Pure-Math Source
Read the verified Stage-1 pure-mathematics deliverable (READ-ONLY — do NOT modify any file inside it!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/GRID_RESILIENCE_BRAESS_N1_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/lean/` (for exact verified operator identities and rational witnesses)

Now design, preregister (SHA-256 BEFORE running sweeps!), formalize (`Init`-only Lean 4.37.1), execute, and honestly test the **Stage-2 ML & Inference Systems Transfer** of those four exact network-resilience operators to Mixture-of-Experts (MoE) routing, distributed N-1 expert/link failover, inhibitory-weight coupled synchronization, and optimizer shock response under sudden distribution shifts.

Be strictly adversarial and honest: test BOTH whether each Stage-1 phenomenon genuinely emerges under matched budgets in ML/inference systems AND whether classical ML remedies (congestion-priced auxiliary losses, randomized/softmax load balancing, standard gradient clipping/Adam) defeat or neutralize the Stage-1 effect! Never spin a negative or partial result into a win.

## Three Exact Transfer Pillars (16 Paired Seeds, SHA-256 Preregistered Primary Holm Family)

### Pillar 1 — MoE Routing Braess Paradox (Wardrop `4/3` & Thermal Capacity Shrink `11/5 -> 11/6`) vs Congestion-Priced Routing
- Transfer Stage-1's Wardrop Braess window `(2/3)(be-ga) < al d < 2(be-ga)` and Thermal Braess capacity drop (`1 -> 6/5` past `11/10`, cutting safe throughput `11/5 -> 11/6` while average loss falls `3 -> 14/5`) to **finite-capacity MoE token routing / residual shortcut bridges**:
  - Construct exact multi-expert routing games where adding a fast zero-cost shortcut expert / skip pathway reduces unconstrained average latency/loss (Rayleigh), YET under greedy/selfish top-1 or unpriced softmax routing **strictly increases tail latency / dropped-token overflow** inside the exact predicted load window!
  - Compare 4 matched routing rules across 16 paired seeds: (a) greedy/unpriced top-1 router, (b) standard Switch-style auxiliary load-balance loss, (c) **exact marginal-cost (Pigouvian) congestion-priced router** derived from Stage-1's potential vs marginal-delay gap, and (d) static capacity-capped optimal flow (`LP` / oracle baseline).
  - Test honestly: does marginal-cost pricing strictly eliminate the MoE Braess paradox where Switch-style aux loss still overloads or drops tokens, AND where does soft routing / load noise neutralize the paradox anyway?

### Pillar 2 — N-1 Expert/Device Outage `LODF` & Deterministic Cascading Drop Blackout in Distributed Serving
- Transfer Stage-1's N-1 outage factor `f_e + LODF f_l`, bridge dichotomy (`bridge_iff_share_one`), and 5-node deterministic 3-round cascading blackout (from safe pre-outage loads `<= 2/3` of capacity!) to **distributed MoE / tensor-parallel inference serving meshes** under hard per-device VRAM/KV-slot capacity limits:
  - Test a 5-node and 8-node serving mesh where all devices run safely below `67%` utilization pre-failure, then suffer a single device/link outage (`N-1`).
  - Compare: (a) naive local failover / greedy rerouting (testing whether it triggers deterministic multi-round OOM/drop cascades exactly as predicted by Stage-1!), (b) uniform over-provisioning (raising headroom everywhere), (c) **Stage-1 `LODF`-certified N-1 reserve & bridge-free topology** (placing reserve capacity strictly where `LODF` sensitivity is largest), and (d) admission-controlled graceful shedding.
  - Test honestly under matched total cluster capacity: when does `LODF`-guided reserve beat uniform headroom and naive failover on surviving throughput / blackout rate, and when does simple admission shedding beat both?

### Pillar 3 — Inhibitory Negative-Stiffness Stabilization (`0 < 1 + k R`) & Momentum/Decay Shock-Response Sizing Wall (`max(P/R, P^2/(k W^2))`)
- **Part 3A (Negative-Stiffness Coupling in Multi-Head / Coupled Oscillatory Attention):**
  - Transfer Stage-1's Kuramoto mesh gap (cut margins positive yet zero locked state on a triangle at `9/5`) and exact negative-stiffness stability boundary `0 < 1 + k R` (`cos = -7/25` stable on a triangle, breaking strictly below `k = -1/R`) to coupled phase/consensus layers with **mixed excitatory (+) and inhibitory (-) attention weights**!
  - Test across 16 paired seeds whether the exact Stage-1 boundary `1 + k R > 0` predicts the stability cliff of negative-weight inhibitory heads vs generic spectral-norm / Frobenius-norm clipping (which either over-clips safe inhibitory heads or fails to stop instability when the effective resistance `R` of the remaining graph is large!).
- **Part 3B (Momentum `M`, Weight-Decay `D`, & Integral-Feedback `k` Shock Wall Under Sudden Distribution Shift `P`):**
  - Transfer Stage-1's virtual-inertia vs droop sizing law (`P <= M R` for peak rate-of-change / gradient-shock spike `R`, `P <= D W` for steady-state drift cap `W`, and integrating governor `M >= max(P/R, P^2/(k W^2))` with zero damping worst-case!) to **online SGD with Heavy-Ball momentum (`M`), weight decay (`D`), and integral/PI error correction (`k`) hit by a sudden step distribution shift `P`**!
  - Test across 16 paired seeds whether `M` and `D` are genuinely non-substitutable under simultaneous transient-spike (`R`) and steady-offset (`W`) constraints, AND test honestly where adaptive optimizers (RMSProp / Adam-style normalization) bypass or fail the linear inertia-droop wall!

## Strict Engineering, Verification & Hygiene Requirements
1. **Directories:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi404_v14_braess_moe_transfer/`
   - Seal final clean deliverable in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi404_v14_braess_moe_transfer/deliverable/`
2. **Preregistration & Statistical Discipline:**
   - Write `deliverable/PREREGISTRATION.json` and `deliverable/PREREGISTRATION.sha256` BEFORE running sweeps, specifying the 16 paired seeds, exact primary two-sided sign-test family with Holm-Bonferroni correction at $\alpha = 0.05$, exact matched budgets, and explicit falsification/kill gates.
   - Pure Python standard library (`study.py`, `replay.py`, `verify_exact_oracle.py`, `check_modes.py`), zero bare `ast.Assert` statements, clean CSV outputs (`primary.csv` + pillar CSVs).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) exits `0`, zero stderr, byte-identical CSVs & oracle stdout across modes (`mode_checks.json`, `oracle_replay.txt`).
   - **ZERO `.html` files** (CodeQL safety).
3. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put Lean project in `deliverable/lean/` (`lean-toolchain` `leanprover/lean4:v4.37.1`, `lakefile.toml`, `lake-manifest.json`, `Transfer.lean`, `Check.lean`, `check.sh`).
   - Prove the exact Stage-2 transfer theorems (MoE Braess marginal-cost Pigouvian elimination & capacity-shrink witness, N-1 `LODF` reserve sufficiency vs naive cascade counterexample, inhibitory coupling stability boundary `0 < 1 + k R` vs spectral/Frobenius heuristic failure, and momentum/decay/integral shock-sizing lower bound `max(P/R, P^2/(k W^2))`) — zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or warnings.
   - `check.sh` runs `lake build`, `leanchecker --fresh` (NEVER `leanchecker --help`!), and `#print axioms` on EVERY declared theorem confirming standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Save output to `deliverable/lean_replay.txt`.
   - Remove `deliverable/lean/.lake/` BEFORE sealing `SHA256SUMS`.
4. **External Prose & Hygiene (`apros` gate):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `FINDINGS.md`, `README.md`, and `BRAESS_MOE_TRANSFER_REPORT.md`.
   - Zero internal project IDs (`V1`..`V20`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`), zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero model/vendor/CLI names.
   - Honest `N0`/`N1` novelty accounting (classical Braess/Pigouvian pricing, `LODF`, Switch aux loss, Heavy-Ball/Adam are `N0`; combined preregistered transfer suite + `Init`-only Lean proofs are `N1`; zero `N2` claims).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files -> `0 failures, 0 warnings`.
5. **Seal Checksums:**
   - Remove all `__pycache__/`, `.pyc`, and `.lake/` directories from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (except `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` passes 100% OK.
   - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) summarizing both what survived AND what was falsified, with exact primary Holm counts and concrete numbers.
