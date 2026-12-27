# Stage-2 ML & Systems Transfer Study: Reversible Pebbling, Optimal Divide Checkpointing, and Thermodynamic/Quantization Dual Walls

## Mission & Read-Only Stage-1 Pure-Math Source
Read the verified Stage-1 pure-mathematics deliverable (READ-ONLY — do NOT modify any file inside it!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v12_reversible_pebbling_thermo/deliverable/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v12_reversible_pebbling_thermo/deliverable/REVERSIBLE_PEBBLING_THERMO_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v12_reversible_pebbling_thermo/deliverable/lean/` (for exact theorem names and verified operator identities)

Now design, preregister (SHA-256 BEFORE running sweeps!), formalize (`Init`-only Lean 4.37.1), execute, and honestly test the **Stage-2 ML/Systems Transfer** of those exact reversible-pebbling and thermodynamic-wall operators to deep-learning activation checkpointing, KV-cache rematerialization, and noisy quantized checkpointing.

Be strictly adversarial and honest: report BOTH what genuinely transfers and beats strong classical baselines AND every hypothesis that fails, ties, or reduces to known prior art (explicitly benchmark against Griewank-Walther binomial `revolve` checkpointing as N0 prior art — never rebrand classical `revolve` as novel!).

## Three Exact Transfer Pillars (16 Paired Seeds, SHA-256 Preregistered Primary Holm Family)

### Pillar 1 — Exact Divide-Recursion Activation Checkpointing vs Uniform $\sqrt{L}$, Bennett Halving, and Binomial `revolve`
- Map Stage-1's clean/dirty pebbling schedules (`2^(s-1)` clean reach, `2^s - 1 + e * 2^(s-2)` dirty reach, exact optimal divide recursion beating Bennett halving `25` vs `27` moves at `n=8, s=4`) onto exact **reverse-mode automatic differentiation (backpropagation) on residual/transformer layer chains** of depth $L \in \{8, 16, 32, 64, 128\}$ under strict activation-slot memory budgets $s \in \{2, 3, 4, 5, 6, 8\}$!
- Clearly separate TWO distinct regimes (do NOT conflate them!):
  1. **Irreversible standard backprop (one-way checkpointing):** classical Griewank-Walther binomial `revolve` (`C(s + t, s)` reach) vs uniform $\sqrt{L}$ checkpointing vs naive full recompute.
  2. **Reversible residual layers (RevNet / invertible coupling blocks + dirty/clean uncompute under finite numerical drift or explicit state-reset budgets):** where Stage-1's exact clean reversible pebbling (`2^(s-1)` reach) and optimal divide recursion strictly govern forward + uncompute moves vs Bennett halving (`25` vs `27` at `n=8, s=4`, and exact move-count gap across depths $L$ and slot budgets $s$)!
- Measure exact forward/recompute/uncompute FLOPs, peak activation memory slots, wall-time/step-count under matched bandwidth-vs-compute roof models, AND numerical gradient error (testing where RevNet float drift forces dirty checkpoints — exact Stage-1 `e = ceil(n / 2^(s-2)) - 2` minimum refresh checkpoints!).

### Pillar 2 — KV-Cache Eviction & Selective Recomputation Under Stage-1's Bandwidth-Dissipation Wall
- Map Stage-1's exact minimum clean erasures (`ceil(n / 2^(s-2)) - 2`) and Pareto work-latency floor (`Loss >= R Q^2 L^2 / T`) to **long-context KV-cache management under a hard SRAM/HBM slot cap**:
  - Compare (a) static LRU / sink-window KV eviction, (b) uniform periodic checkpoint-and-recompute, (c) Stage-1 divide-tree selective KV checkpointing + exact recomputation, and (d) low-bit quantized KV retention under matched memory bytes and matched total compute/bandwidth budgets across 16 paired seeds of synthetic long-dependency attention/retrieval tasks (where exact key recovery matters vs soft-attention noise).
  - Test honestly: WHEN does exact recomputation from optimal divide checkpoints beat LRU eviction and low-bit KV quantization, and WHERE does the Stage-1 quadratic bandwidth-latency floor (`L^2 / T`) make recomputation strictly worse than lossy eviction/quantization?

### Pillar 3 — Noisy Fault-Tolerant Dual Wall (`(A/t + B t)^2 >= 4 A B`) on Quantized vs Recomputed Checkpoints
- Map Stage-1's noisy dual floor (`A/t + B t >= 2 sqrt(A B)`, unique optimal interval/duration `t* = sqrt(A/B)`, total cost floor `2 B t_0 L`, and ancilla-bank exhaustion `floor(K/m)`) to **mixed-precision / quantized activation & KV checkpointing**:
  - Precision/compression speed or refresh interval `t` trades off two opposing errors/costs: recomputation/refresh overhead `A/t` vs accumulated quantization/rounding drift `B t` over segment length `t` (in both irreversible quantized checkpoints and reversible RevNet inverse-drift refresh!).
  - Test across 16 paired seeds whether the exact Stage-1 analytical optimum `t* = sqrt(A/B)` beats fixed-interval heuristics (`t = 1`, `t = sqrt(L)`, `t = L`) on total (error + compute) objective AND test honestly where non-linear drift (saturation, outlier spikes, or sub-additive cancellation) breaks the exact `A/t + B t` law!

## Strict Engineering, Verification & Hygiene Requirements
1. **Directories:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/`
   - Seal final clean deliverable in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/deliverable/`
2. **Preregistration & Statistical Discipline:**
   - Write `deliverable/PREREGISTRATION.json` and `deliverable/PREREGISTRATION.sha256` BEFORE running the benchmark sweeps, specifying the exact 16 paired seeds, exact primary two-sided sign-test family with Holm-Bonferroni correction at $\alpha = 0.05$, exact baselines, and explicit kill gates for each pillar.
   - Output clean, self-contained CSV tables (`primary.csv` plus pillar CSVs) and `study.py` + `replay.py` + `verify_exact_oracle.py` + `check_modes.py` using pure Python standard library (zero NumPy/PyTorch dependency required, zero bare `ast.Assert` statements!).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) exits `0`, zero stderr, byte-identical CSVs & oracle stdout across all 3 modes (`mode_checks.json`, `oracle_replay.txt`).
   - **ZERO `.html` files** (CodeQL safety).
3. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put Lean project in `deliverable/lean/` (`lean-toolchain` `leanprover/lean4:v4.37.1`, `lakefile.toml`, `lake-manifest.json`, `Transfer.lean`, `Check.lean`, `check.sh`).
   - Prove the exact Stage-2 transfer theorems (exact divide-recursion vs Bennett & uniform $\sqrt{L}$ move inequalities, exact binomial `revolve` comparison, exact refresh-checkpoint count lower bound under bounded reversible drift, exact AM-GM dual wall `t*` optimality & discrete rounding bound, and exact ancilla/buffer exhaustion floor) — zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or warnings.
   - `check.sh` runs `lake build`, `leanchecker --fresh` (NEVER `leanchecker --help`!), and `#print axioms` on EVERY declared theorem confirming standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Save output to `deliverable/lean_replay.txt`.
   - Remove `deliverable/lean/.lake/` BEFORE sealing `SHA256SUMS`.
4. **External Prose & Hygiene (`apros` gate):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `FINDINGS.md`, `README.md`, and `PEBBLING_ML_TRANSFER_REPORT.md`.
   - Zero internal project IDs (`V1`..`V20`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`), zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero model/vendor/CLI names.
   - Honest `N0`/`N1` accounting: explicitly mark Griewank-Walther `revolve`, Bennett pebbling, RevNet, and AM-GM bounds as `N0`; mark the combined paired-seed transfer suite + `Init`-only Lean proofs as `N1`; zero `N2` claims.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files -> `0 failures, 0 warnings`.
5. **Seal Checksums:**
   - Remove all `__pycache__/`, `.pyc`, and `.lake/` directories from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (except `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` passes 100% OK.
   - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) summarizing both what survived AND what was falsified, with exact primary Holm counts and witness numbers.
