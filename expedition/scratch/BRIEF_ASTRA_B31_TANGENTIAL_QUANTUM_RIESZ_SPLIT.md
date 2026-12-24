VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green PR on Foundation-0/point-charges (branch feat/split-gauge-riesz-spin-gaps) delivering (1) exact-Q / rational-interval Riesz s-energy & second-variation stability certification of the split-gauge family R_split on S^{m-1} (m=3,4,5,6; certifying E_2(sqrt(5)-2)=68 on S^3 and scanning s in {1,2,4} for phase transitions / exact obstructions on S^5), and (2) an exact-Q + C11 finite-size spectral-gap solver testing R_split non-uniform boundary gauges on 1D frustration-free quantum spin chains (AKLT, Majumdar-Ghosh, generic Knabe / Gosset-Mozgunov local Hamiltonians), proving either a strictly tighter finite-size spectral-gap threshold or a minimal exact dual obstruction certifying Gosset-Mozgunov optimality.
WHY_FRONTIER_ULTRA: Bridging exact spherical Riesz energy duality (where the optimal half-space sphere-covering split gauge t_4* = sqrt(5)-2 hits exact harmonic Riesz energy E_2 = 68 on S^3 and m=6 breaks past 1 - 1/sqrt(5)) directly into frustration-free quantum spin-chain spectral gap operator inequalities (Knabe / Gosset-Mozgunov / Lemm-Mozgunov) requires frontier algebraic-combinatorial intuition, exact sum-of-squares / Schur-complement duality over Q, and honest obstruction construction when uniform/cubic kernels are sharp.
ANTI_ROTE_CONFIRMATION: Zero rote Lean codification of known lemmas; zero standalone -certs repos; every theorem, SOS certificate, or minimal dual obstruction is a new quantitative sharp bound or counterexample backed by independent zero-float exact-Q verification and fast C11 computation.

# Astra Ultra Build 31 (Tangential Frontier): Split-Gauge Riesz Duality x 1D Quantum Spin-Chain Spectral Gaps

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/point-charges-quantum-riesz-split`
**Git Branch:** `feat/split-gauge-riesz-spin-gaps` (already checked out off `Foundation-0/point-charges`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B31_TANGENTIAL_QUANTUM_RIESZ_SPLIT_DEC12.md`

## Scientific Context & Tangential Transfer Objective
In recent work on spherical covering & half-space discrepancy, a single structural operator emerged: **Slack-Targeted Local Gauge-Split Relaxation (`R_split`)** — breaking uniform symmetry specifically on active tight faces/couplings rather than relaxing globally.
- On $S^3$ ($m=4$), the optimal half-space split gauge $t_4^* = \varphi^{-3} = \sqrt{5}-2$ satisfies the exact algebraic curve $4u^2 + v^2 = 1$ with optimal covering constant $C_4^* = 1/\sqrt{5}$ and sits at an exact **harmonic Riesz 2-energy extremum** $E_2(t_4^*) = 68$.
- On $S^5$ ($m=6$), the octahedral-split construction breaks past $1 - 1/\sqrt{5}$ toward $L_6^* = \frac{5-\sqrt{7}}{4} \approx 0.588562$ (already $41/74$ at $t=1/6$ with $z_4 = 4/3$).

This strike applies `R_split` **outside ML/LLM quantization** to two coupled physics/geometry frontiers in `Foundation-0/point-charges`:

### Part 1 — Exact Riesz $s$-Energy & Stability Phase Diagram of $\mathcal{R}_{\mathrm{split}}$ on $S^{m-1}$ ($m \in \{3,4,5,6\}$)
1. Inspect existing exact certification conventions in this repo (`charges.py`, `ia.py`, `certify.py`, `formal_pure_init/`).
2. Implement exact-$\mathbb{Q}$ (`fractions.Fraction`) and certified rational-interval (`ia.py`) evaluation of the Riesz $s$-energy $E_s(X) = \sum_{i < j} \|x_i - x_j\|^{-s}$ (and logarithmic energy $E_{\log}$) for the 1-parameter $\mathcal{R}_{\mathrm{split}}$ spherical configurations on $S^2, S^3, S^4, S^5$ across $s \in \{1, 2, 4, 6\}$ (plus exact derivatives $E_s'(t), E_s''(t)$ and full tangential Hessian spectrum!).
3. Specifically:
   - Certify $E_2(t_4^*) = 68$ on $S^3$ ($t_4^* = \sqrt{5}-2$) and prove via exact rational / algebraic interval arithmetic whether $t_4^*$ is a **strict local minimum, saddle, or global minimum** of $E_s(t)$ as $s$ varies across $s \in \{1, 2, 4, 6\}$, identifying any exact critical phase-transition exponent $s_c$!
   - Compute the exact $m=6$ split six-cube / octahedral-crown Riesz energy curve $E_s(t)$ on $S^5$ around $t=1/6$ and $t_6^*$, certifying whether the sphere-covering optimum and the Riesz $s$-energy minimum coincide or separate (report exact rational separation witness if they diverge!).

### Part 2 — Tangential Transfer to 1D Frustration-Free Quantum Spin-Chain Spectral Gaps (Knabe / Gosset–Mozgunov)
Strip all geometry vocabulary to its bare operator form: a finite-size frustration-free local Hamiltonian $H_N = \sum_{i} P_{i,i+1}$ ($P_i^2 = P_i = P_i^\dagger$) has global spectral gap lower-bounded by a local subsystem gap $\gamma_n$ via an exact quadratic operator inequality:
$$H_{\mathrm{global}}^2 - \alpha H_{\mathrm{global}} \ge \sum_{\text{windows}} w_\ell \, (H_{n,\ell}^2 - \gamma_n^{\mathrm{crit}} H_{n,\ell})$$
where uniform Knabe weights give $\gamma_n^{\mathrm{crit}} = \frac{1}{n-1}$, and Gosset–Mozgunov (2016) / Lemm–Mozgunov (2019) non-uniform cubic/edge-weighted kernels improve the threshold to $\frac{6}{n(n+1)}$ (and specialized open/periodic/AKLT/Majumdar–Ghosh thresholds).
1. Formulate the **exact-$\mathbb{Q}$ local-gap certificate problem** for both:
   - **Generic projector-algebra chains** (pure Knabe / Gosset–Mozgunov anti-commutator polynomial SOS over $\mathbb{Q}$ for $n = 3, 4, 5, 6, 7$), and
   - **Concrete physical spin chains** in exact rational matrix arithmetic: spin-1 **AKLT** chain ($P_{i,i+1}$ = spin-2 projector on $\mathbb{C}^3 \otimes \mathbb{C}^3$, dimension $3^n$, exact rational entries!) and spin-1/2 **Majumdar–Ghosh** chain ($P_{i,i+1,i+2}$ = spin-3/2 projector on $(\mathbb{C}^2)^{\otimes 3}$, exact rational entries!).
2. Apply **`R_split` (slack-targeted non-uniform local gauge-splitting on active boundary/bulk projector pairs)** to search for strictly tighter exact-$\mathbb{Q}$ finite-size gap thresholds $\gamma_n^{\mathrm{crit}}$ (and explicit gap lower bounds $\gamma_{\mathrm{AKLT}}, \gamma_{\mathrm{MG}}$) compared to uniform Knabe and Gosset–Mozgunov baselines.
3. Build a fast, memory-bounded C11 exact/certified solver + independent zero-float `fractions.Fraction` verifier (`0` shared solver code between search and verification!):
   - If `R_split` beats uniform Knabe and/or improves open-boundary / concrete AKLT / Majumdar–Ghosh finite-size gap bounds at $n \in \{3,4,5,6\}$, certify the exact rational Gram/SOS witness ($M = L D L^\top$ with $D \ge 0$ in `Fraction`, zero floating-point tolerance!).
   - Where Gosset–Mozgunov $\frac{6}{n(n+1)}$ is algebraically tight for generic chains, construct and verify the **exact minimal dual obstruction** (explicit finite-dimensional representation / positive semidefinite moment matrix proving no non-uniform weight gauge can beat $\frac{6}{n(n+1)}$ without model-specific relations like AKLT/MG, while demonstrating the exact quantitative gap unlocked when AKLT/MG relations are included!).

## Hard Engineering, Resource & Hygiene Constraints
- **Time & Resource Budget:** Target completion in **12–18 minutes**. CPU-only (`CUDA_VISIBLE_DEVICES=""`), **strictly `< 800 MiB` peak RSS**, `WEIGHTS=0`. Do NOT trigger a fresh Mathlib download/build; only add pure-Lean (`formal_pure_init`) proofs if `lake build` completes in `< 30s` with zero external fetch, otherwise keep certificates in exact-$\mathbb{Q}$ Python (`fractions.Fraction`) + C11 (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean!).
- **Verification Discipline (R1–R5):** Independent zero-shared-code exact-$\mathbb{Q}$ verifier; test under `-I -B`, `-I -O -B`, and `-I -B -W error` (zero bare `assert`s in verification logic; raise explicit `RuntimeError`/`ValueError`).
- **PR & Writing Discipline:**
  - Commit cleanly on `feat/split-gauge-riesz-spin-gaps`, push to `origin`, and open **1 clean PR** on `Foundation-0/point-charges`.
  - Write the PR description and docstrings in clean, direct technical prose (British spelling where natural, dense causal exposition, zero stock hype intros, **ZERO internal IDs** like `B31`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, **ZERO `[REDACTED_SECRET:unix_home_path]` host paths**, **ZERO secrets**).
  - Wait for or verify CI checks if quick, or report exact test matrix + PR URL + commit SHA.
- **Required Compact Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B31_TANGENTIAL_QUANTUM_RIESZ_SPLIT_DEC12.md` (`<= 35` lines): exact PR URL, commit SHA, exact rational theorems/numbers for Part 1 (Riesz $s$-energy on $S^2..S^5$ & phase transitions) and Part 2 (quantum spin-chain Knabe/Gosset–Mozgunov/AKLT/MG exact-$\mathbb{Q}$ gap certificates & obstructions), C11 throughput/RSS, test commands & verdicts, and bare-form takeaway.
