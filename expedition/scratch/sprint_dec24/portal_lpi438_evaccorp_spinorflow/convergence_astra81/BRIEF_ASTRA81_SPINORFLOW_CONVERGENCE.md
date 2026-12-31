# Task: Clean-Room Operator Convergence Study — `evaccorp/spinorflow` Bare Operators × Our Stack (`weft-loom#81` Loxo-Rel, `HoloEmit`/`SiliKernels`/`SiliQuant`, `HoloSphere`/`Weft`)

## Strict License & Clean-Room Boundary (`MITNC-1.0`)
- Read ONLY our own clean-room audit report and our own repos/deliverables listed below — **DO NOT copy ANY code, prose, or implementation details from `../repo/` (`evaccorp/spinorflow`, `MITNC-1.0`)**! Work strictly from the Stage-A/B bare mathematical equations and factual measurements recorded in our own clean-room audit report (`../audit_astra79/ASTRA79_SPINORFLOW_AUDIT_REPORT.md`).
- Zero Claude models touch this track (`gpt-6.3-astra` / `mistral-5-0-flash` / clean-room math only).
- **DO NOT** edit any file outside your working directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/convergence_astra81`.

## Read-Only Reference Anchors
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/audit_astra79/ASTRA79_SPINORFLOW_AUDIT_REPORT.md` (clean-room Stage A/B bare equations for Board `loxo`, Causal LLGLAB $2\times 2$ Hermitian kernel, Type 12 $S^2$ Möbius, repaired Type 13 Poincaré ball, Cayley $SO(3)$, 16B-aligned phase-max SMEM liveness, and `K`-loop L2 arithmetic intensity).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/deliverable/` (our verified `weft-loom#81` Loxo-Rel vs RoPE + avian sync + deterministic graph co-layer package: `README.md`, `THEORY.md`, `GRAPH_AND_LIMITS.md`, `verify.py`, `reasoning.py`).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra08_evaccorp_spinor_hexode/ASTRA08_EVACCORP_SPINOR_HEXODE_REPORT.md` (our prior verified `weft-loom#91` Spinor/HexODE operator audit).
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi437_brainstorm5/cayley_fabric_work/INTERFACE_CONTRACT.md` (our `LPI-437A` 432-node Cayley fabric contract, if relevant to Braid 2 communication bounds).

## Three High-EV Clean-Room Convergence Braids (SOP-22b, Falsifiable Kill Gates)
We want genuinely new, sharp mathematical and empirical-on-CPU findings that BOTH strengthen our own stack (`weft-loom`, `SiliKernels`, `HoloEmit`, `HoloSphere`, `SiliQuant`) AND organically yield shareable discoveries/invariants for the `spinorflow` collaboration (never doing their engineering roadmap for them — only bare-operator theorems, counterexamples, braids, and matched CPU ablations!).

### Braid 1 — Exact Three-Way Operator Taxonomy & Braiding: `Loxo-Rel` (`weft-loom#81`) × Board Möbius Key-Boost × Causal $2\times 2$ Hermitian Matrix-Exponential Kernel vs. RoPE & ALiBi
1. **Exact Mathematical Comparison (Zero-Float Rational / Exact Algebraic Analysis):**
   - Compare all four positional/transport kernels on the exact same algebraic axes:
     - (A) Plain RoPE (`SO(2)` relative phase) + ALiBi (linear distance slope),
     - (B) Our `weft-loom#81` **Signed Relative Transport Loxo-Rel** (global composition, bounded two-way damping on monotone paths, exact order/non-Abelian separation),
     - (C) **Board Möbius Key-Boost** ($k' = (n(u+t)/g, s k_\perp/g)$, $m = g(1+z^2)/2$, logit $q^\top k'/\sqrt{d_h} - \delta d + \log m$): prove exact algebraic properties — does Möbius key-boost satisfy a group/semigroup composition law in $d$? What is its exact holonomy/non-commutativity when composing two displacements? Prove the exact condition under which $\log m$ acts as a key-dependent input gate vs. positional bias, AND prove whether fixing the $d=0$ identity path restores exact self-similarity!
     - (D) **Causal $2\times 2$ Hermitian Matrix-Exponential Kernel** ($W_j = D_K \exp(H_j) D_K$, $S = (\sum_j W_j)^{-1/2}$, $y = \sum_j S W_j S v_j$): analyze exact positive-definiteness, Loewner monotonicity, Baker-Campbell-Hausdorff non-commutativity between $W_i$ and $W_j$ (`[W_i, W_j] != 0` when $\kappa_x, \kappa_y \ne 0$), exact closed-form condition number of $S$ (when can $\det(\sum W_j)$ collapse and need the floor?), and exact expressivity vs scalar softmax attention on non-Abelian / parity / order-sensitive tasks!
2. **Matched CPU Expressivity & Extrapolation Ablation (Deterministic Seeds, Matched Width & Parameter Count, ZERO PyTorch — pure NumPy/C++ or Python):**
   - Test `(A)` RoPE+ALiBi, `(B)` our `weft-loom#81` Loxo-Rel, `(C)` Board Möbius Boost (with exact $d=0$ fix), `(D)` Causal $2\times 2$ Hermitian Kernel, and **`(E)` Braided Hybrid** (e.g. combining signed relative transport with exact key-direction mass or noncommuting $2\times 2$ Hermitian head coupling) on matched synthetic algorithmic benchmarks where exact truth is known (e.g. `weft-loom#81`'s order-sensitive / `S_5` / `GF(2)` / pointer-chase / long-horizon length extrapolation `L = 16 -> 256+`, plus matched null / scrambled controls!).
   - **Kill gate:** Report honestly where `(C)`, `(D)`, or `(E)` beat `(A)` and `(B)`, AND where they fail or tie! Never claim superiority without a matched-width, matched-seed win surviving OOD length extrapolation.

### Braid 2 — Certified Persistent-SMEM Live-Set & Weight-Tied `K`-Loop Pareto Frontier for `HoloEmit` / `SiliKernels` / `SiliQuant`
1. Take the exact clean-room 16B-aligned phase-max live-set formulation (`ASTRA-79` §2) + exact `K`-loop L2 arithmetic intensity formula $I_{\rm tied}/I_{\rm untied} = (K w P + X)/(w P + X)$, and extend it to **OUR ACTUAL `SiliKernels`/`SiliQuant`/`HoloEmit` target envelopes**:
   - RTX 4060 / Ada `sm_89`: `101,376 B` opt-in CTA SMEM (`99,840 B` safe), `32 MiB` L2, `8 GiB` VRAM, explicitly accounting for `SiliQuant` groupwise W8A8 / W4A8 scale metadata + KV-cache residency!
   - Prove the **exact closed-form phase-boundary curve** $(N, D, d_{\rm ff}, H, K, \text{bits})$ separating:
     - Regime 1 (True Single-CTA Persistent-SMEM — exact feasibility polygon),
     - Regime 2 (Weight-Tied L2-Hot `K`-Loop — where `I_tied / I_untied` actually exceeds `2x` AFTER accounting for KV + scale metadata + SMEM-to-L2 traffic $X$, vs where `X` swamps tying!),
     - Regime 3 (Off-Chip / Multi-Node Fabric — bridging directly to our `LPI-437A` 432-node Cayley cut bound $T \ge \max(\max_e b_e/C_e, \max_U b_{\rm req}(U)/C_{\rm out}(U), T_{\rm crit})$).
   - **Kill gate:** Construct explicit exact rational (`Fraction`) boundary witnesses on both sides of each regime transition, AND derive the **Fail-Closed Zero-Spill + FP32-Agreement Dual Pareto Certificate Schema** (eliminating both the fail-open `0`-default spill bug and the `<98%` FP32 drift loophole discovered in `ASTRA-79`) ready to drop into `HoloEmit` / `SiliKernels`!

### Braid 3 — Exact Geometry & Long-Horizon Stability: Repaired Type-13 Poincaré Ball (`r <= 0.95805`) & Type-12 $S^2$ Möbius vs. Cayley $SO(3)$ & `HoloSphere` / `CrystalSpinor`
1. Using exact rational arithmetic (`Fraction`) + controlled FP32 long-horizon drift probes (`10^4`–`10^5` steps, zero reprojection vs periodic reprojection):
   - Compare (i) pure Cayley $SO(3)$, (ii) Type 12 $S^2$ Möbius projective update (with exact denominator bound $d \ge (1-\|p\|/2)^4 \ge 1/16$), (iii) repaired Type 13 Poincaré ball contraction ($r \le 0.95805 \implies r'^2 < 0.91786$, $1/D_0 < 4.09$), and (iv) a **Clean-Room Rescaled Extreme-Field Safe Form** (normalizing $B$ by $\max_i |B_i|$ before squaring so finite fields up to `1e38` NEVER overflow FP32 squared norm and vanish, fixing the `1e20` vanishing-field pathology found in `ASTRA-79`!).
   - **Prove exact contraction / Lyapunov / Lipschitz bounds** for the repaired Type 13 ball vs Type 12 sphere, and test whether the Type 13 intrinsic radial damping naturally prevents the `1.81x` Stage 2B expansion instability observed in our earlier `weft-loom#91` (`ASTRA-08`) HexODE audit!
   - **Kill gate:** Every claimed contraction, Lipschitz, or trapping bound must be certified in exact `Fraction` arithmetic AND stress-tested against adversarial reversing/antiparallel fields!

## Required Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/convergence_astra81`
1. `ASTRA81_SPINORFLOW_CONVERGENCE_REPORT.md` — concise, rigorous report covering Braids 1, 2, 3, a crisp "What to Share Organically Upstream vs. What to Ship into Our Org Repos (`weft-loom`, `SiliKernels`, `HoloEmit`, `HoloSphere`)" table, SOP-27 T1–T4 peel, and honest `N0`/`N1`/`N2` tags.
2. `verify_spinorflow_convergence.py` — standalone exact `int`/`Fraction` verifier (zero floats, zero bare asserts in the exact-algebra core; keep any deterministic FP32 numerical drift / matched CPU ablation in a clearly separated `run_cpu_ablation.py` with pinned JSON receipts so the exact verifier stays 100% pure `int`/`Fraction`!). Must pass `-I -B`, `-I -O -B`, `-I -B -W error` with byte-identical stdout, empty stderr, and exit 2 on invalid CLI flags.
3. `mutate_spinorflow_convergence.py` — adversarial mutation suite (>= 35 distinct mutations across all 3 braids) with `0` survivors and `0` misattributed.
4. `run_r4.py` + `R4_RECEIPT.json` + `SHA256SUMS.txt` — self-verifying R4 runner (`--write` and `--check`), checking 3-mode parity, AST purity of the exact verifier, mutation kills, and `SHA256SUMS.txt`.
5. CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), zero `__pycache__`, zero edits outside your working directory, zero copied `MITNC-1.0` code/prose.
6. **Hard Time Budget Rule:** Seal all files, run `run_r4.py --write` & `--check`, `mutate_spinorflow_convergence.py`, and `sha256sum -c SHA256SUMS.txt` by minute 32 so you finish cleanly well inside the 40-minute timeout!
