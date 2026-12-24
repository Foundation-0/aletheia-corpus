# Task: GPU Strike 3 (HF Jobs Cloud L4) — Orthogonal Non-BPB Post-Transformer Primitives (#4 Answer-Directed Bayes + #3 Non-Abelian Scans + #2 Skew-Safe Monotone Equilibrium)

## Hardware & Cloud Execution Rules (STRICT — ZERO LOCAL GPU USE!)
- **DO NOT touch local `cuda:0`!** Local RTX 3080 is busy with Strike 1. Set `CUDA_VISIBLE_DEVICES=""` locally.
- **Run ALL GPU experiments remotely on Hugging Face Jobs (`--flavor l4x1`, NVIDIA L4 24 GB, `$0.80/hr`, `--timeout 45m`, max cost `~$0.60` from remaining `~$35` WhiteCircle HF grant)!**
- **MANDATORY PRE-READ:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` first for exact `hf jobs run` / `hf jobs logs` syntax, AND read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/SOCRATIC_SEMINAR_SYNTHESIS.md` + `SEMINAR_R2_{ASTRA,NEON,MISTRAL}.md` for the exact equations and kill gates!
- **0 Claude** (H4 compliant — you are Astra 6.3). **WEIGHTS=0** (save scripts + JSON receipts + summary only).

## Three Orthogonal Non-BPB Experiments & Ruthless Kill Gates (Seeds `17, 29, 43`, single bundled or 2 short `l4x1` HF Jobs <= 40m total!)
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/` and run:

### Experiment A — Answer-Directed Bayesian Experiment Design (Astra #1 / Meta-Blind-Spot: Decision-Value vs. World-Entropy)
- **Stage-B Operator:** Given noisy observation likelihoods and posterior $p$ over worlds $W$ with downstream decision/answer $Y = g(W)$, select query action:
  $$a^* = \arg\max_a \left[ h\!\left(\mathbb{E}_p[\ell_a]\right) - \sum_y p_y\, h\!\left(\mathbb{E}_p[\ell_a \mid Y=y]\right) \right]$$
  directly maximizing $I(Y; O_a \mid H) = I(W; O_a \mid H) - I(W; O_a \mid Y, H)$, vs. passive world-entropy / InfoGain baseline $\arg\max_a I(W; O_a \mid H)$ (with high-entropy nuisance bits present!) and random/bisection baselines!
- **Answer-Reversal Test (Zero Retraining!):** Freeze the generative model, action set, and observation channel; flip the hidden answer function $g_1 \to g_2$ with ZERO retraining across 4,096 paired worlds + sham control.
- **Kill Gates:** (1) `>= 93%` answer accuracy under noise (compare against exact Bayesian limit), (2) `>= +50 pp` advantage over world-entropy InfoGain when nuisance bits exist, (3) `100%` (or `>= 95%`) first-action reversal on $g_1 \to g_2$ with `0%` sham shift, (4) `<= 5 ms/batch` on GPU.

### Experiment B — Non-Abelian Parallel Scan (Dual Fork: 3a Astra `S_5` Retractable Scope Scan + 3b Neon `SO(4)` Gauge Scan vs RoPE/RNN/Mamba)
- **Fork 3a (Astra 16-bit `S_5` Retractable Scope Scan):**
  Implement exact associative parallel Blelloch/hillis-steele group-prefix scan $G_t = M_t \cdots M_1$ on GPU (`S_5` permutation composition, with exact inverse retraction $M_t = P_{e_{p(t)}}^{-1}$ on scope close!). Test nested/interleaved scopes (`ef` vs `fe` order sensitivity, exact restoration upon scope exit, and GPU parallel speedup vs serial scan across $L \in \{1024, 4096, 16384, 65536\}$).
  - **Kill Gates:** `0` wrong image / restoration errors across `100%` of sequences, AND **`>= 1.5x` GPU speedup** over serial scan!
- **Fork 3b (Neon `SO(4)` Non-Abelian Parallel-Scan Gauge Attention vs RoPE + GRU/RNN + Mamba/Linear-SSM):**
  Implement true non-abelian `SO(4)` matrix parallel scan ($G_t = R(x_t) G_{t-1}$, NOT flat pure gauge $G_i G_j^\top$!) and train matched-param models on `S_5` word composition (train length `L=32`, evaluate **4× OOD at `L=128`**) PLUS **Mistral's R2 Dyck-4 bounded-vs-unbounded control** (honestly measuring where compact `SO(4)` succeeds on `S_5` vs where compact groups fail on deep Dyck-4 counting!).
  - **Kill Gates:** `>= 95%` exact at `4x` OOD `L=128` on `S_5` word composition, `<= 1.15x` wall-clock vs standard RoPE Transformer, AND honest comparison against GRU/RNN baseline + Dyck-4 compactness control!

### Experiment C — Skew-Safe L2-Resident Monotone Equilibrium Solver (Neon #2 + Astra/Mistral R2 Fixes)
- **Stage-B Operator:** $0 \in (I - W)z + \partial \phi(z) - Bx$ with $I - W + (I - W)^\top \succeq 2mI$, explicitly fixing ALL Round-2 catches:
  1. Pin weights strictly **`<= 4 MiB`** (fits RTX 3080 L2 & L4 L2!),
  2. Use **skew-safe resolvent / Peaceman-Rachford / Cayley-or-proximal step** (verify explicitly on Astra's skew trap $A = mI + \omega J$ with $m=1, \omega=9$ that naive forward step blows up `1.62^{K/2}` while skew-safe resolvent contracts monotonically!),
  3. Verify the **exact implicit-gradient (`+` IFT) sign** via finite-difference Jacobian check (`< 1e-5` error!).
- **Benchmark:** Train on `4x4`/`6x6` mini-Sudoku or 2-SAT constraint satisfaction and test **2× OOD size/difficulty** across unroll/solver budgets $K \in \{16, 32, 64\}$ vs matched-param fixed-depth Transformer!
- **Kill Gates:** (1) `>= +30 pp` over matched fixed-depth Transformer on 2× OOD constraint solving, (2) strictly monotonic accuracy gain across $K = 16 \to 32 \to 64$, (3) zero divergence on Astra's $(m=1, \omega=9)$ skew test, (4) memory-traffic / runtime comparison vs fixed-depth baseline.

## Deliverables
- Save HF Jobs job IDs, parsed logs, JSON receipts (`STAGE1_VERDICT.json`, `expA_bayes.json`, `expB_nonabelian_scan.json`, `expC_monotone_eq.json`, `SHA256SUMS`), planted-fault test proofs (`>= 6` faults caught), and exact scripts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/SUMMARY_STRIKE3_ORTHOGONAL.md` (`<= 45 lines`, exact numbers, PASS/FAIL on every single kill gate, HF Job IDs + exact USD cost, zero em dashes).
