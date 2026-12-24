# Self-Contained Factual Dossier: Cross-Domain Exact-Operator Convergence Analysis

INSTRUCTIONS: Do NOT call any tools, read any local files, or browse directories. All verified empirical facts are self-contained below. Produce a mathematically rigorous, concise, coordinate-free response directly (target ~120–180 lines). Strictly NO biological applications.

---

## Verified Empirical & Exact-Arithmetic Facts Across 7 Independent Tracks

### Track V2: Quantum LDPC Codes & Exact $\mathbb{Q}[i]$ Multiport Couplers
- **qLDPC Exact Distance & Farkas Impossibility:** Certified 28/29 girth-6 CSS codes ($n \in [72, 192]$, $w \in \{6, 8\}$) in zero-float C11/Python + Pure-Init Lean (34 theorems). Eleven girth-6 codes strictly exceed IBM Gross $kd^2/n = 12$ (led by `BB_192_18_14_w8` at $147/8 = 18.375$ and `BB_180_14_15_w8` at $35/2 = 17.5$). Orbit symmetry cuts `BB_72_12_6` search from 3,325 to 223 nodes. Exact integer Farkas certifies 3 quantum code impossibilities (`Rains_5_1_4`, `EvenCSS_7_1_4`, `EvenCSS_23_1_8`). Matched random nulls ($n=144$, 200 trials): 0/200 reach $k \ge 12 \land g \ge 6$.
- **$\mathbb{Q}[i]$ Coupler Sign-Flip & Resonance Cliffs:**
  - (A) 6-port check-star + 2 internal modes: exact Schur complement $Y_{\mathrm{eff}} = Y_{PP} - Y_{PI} Y_{II}^{-1} Y_{IP}$ has 6/6 positive Sylvester minors and exact Cayley identity.
  - (B) Exact-dyadic non-passive network: exact Hermitian passivity determinant $\det H = -805306363 / 1073741820 < 0$ ($v^\dagger H v = -1$), yet IEEE-754 binary64 evaluates `+0.75` (`0x3fe8000000000000`), falsely certifying passivity.
  - (C) Exact singular resonance: $\det Y_{II} = 0$ with null vector $(5, -3)$, yet IEEE-754 binary64 evaluates $-2^{-56}$ (`0xbc70000000000000`), spuriously claiming nonsingularity and fabricating an inverted admittance.

### Track V3: Frontier Mathematics — Exact Delsarte Kissing, De Groote $\mathbb{Z}$-Lifts, Mod-4 Farkas, Erdős–Straus
- **Kissing Atlas ($d=3..24$):** Zero-float rational Delsarte–Gegenbauer polynomials (`22/22` dimensions; `21/22` with exact residual $R=0$, sharp $E_8=240$, Leech $=196560$, and sharpening $d=23$ LP from $128096 \to 128095$).
- **De Groote Gauge-Fixing vs Orbit-Invariant Mod-4 Farkas Duals:**
  - Structural separation: Unrestricted $\mathbb{Z}/4\mathbb{Z}$ Hensel liftability of an $\mathbb{F}_2$ bilinear matmul tensor is $GL_m(\mathbb{F}_2) \times GL_n(\mathbb{F}_2) \times GL_p(\mathbb{F}_2)$ invariant, whereas support-preserving $\{-1,0,+1\}$ sign-liftability is NOT gauge-invariant.
  - De Groote gauge descent unlocked 6 exact $\{-1,0,+1\}$ $\mathbb{Z}$-schemes (`<2,3,4>` $R=20$, `<2,4,5>` $R=33$, `<2,5,5>` $R=40$, `<3,4,4>` $R=39$, `<3,4,5>` $R=48$, `<4,5,5>` $R=80$).
  - Conversely, exact mod-4 Farkas dual certificates ($y^\top A \equiv 0$, $y^\top b \equiv 1 \pmod 2$) prove absolute obstructions: 43-triple sign cert on pre-gauge `<3,4,4> R=39` (disappears after gauge change!), versus 33-triple sign + 237-triple unrestricted orbit-invariant certs on `<4,4,4> R=47` and `<4,4,5> R=63` proving NO $\mathbb{Z}/\mathbb{Z}_2$ lift exists anywhere in their orbits.
- **Farkas B&B Pruner:** `22,014 -> 92` nodes (`239.3x`), `0/1,000` false prunes on feasible null LPs, `11.3M` C11 certs/sec.
- **Erdős–Straus:** Algebraic mod-840 covers `834/840` (`99.286%`); C11 segmented sieve verifies all `455,052,511` primes to $10^{10}$ in `19.9s` (`<12 MiB` RSS, `0` failures).

### Track V4: Silent Binary64 Sign-Flip Cliffs & Adaptive Two-Tier C11 Guard (`10,600` Cases)
- **Unanimous 3/3 LAPACK Blindspot:** On exact binary64 inputs ($\kappa \in [10^6, 10^{16}]$, zero input rounding), `dsyevd`, `dsyevr`, and `dpotrf` unanimously agree on the WRONG sign on **15.20%** (`152/1,000`) of core matrices (up to `28.0%` on ungraded Hadamard matrices), while pure DC Laplacian M-matrices ($\theta^\top B' \theta = \sum w_{uv}(\theta_u - \theta_v)^2 \ge 0$) suffer `0/2,000` flips.
- **Power-Grid Near-Collapse:** `IEEE-57` `5.0%` (`10/200`) unanimous 3/3 false-safe unstable states (`IEEE-30` `6/200`, `IEEE-118` `6/200`, `IEEE-14` `39/200`). Live 2-bus AC-PF Newton–Raphson phantom-converges past the irrational nose $P_{\max} = (-61 + 65\sqrt{57})/128$ (`0` real roots) on `51/100` (`1e-8`) and `21/100` (`1e-12`) trials.
- **Orbital Conjunction (`5,000` trajectories):** `1 Hz` sampling misses `50.68%` (`1,267/2,500`) breaches; `f64_eci_inv` commits `10.02%` (`501/5,000`) errors; exact rational polynomial isolation commits `0/5,000`.
- **Two-Tier Adaptive Guard Performance:** Escalating only inside the certified backward-error tube cuts silent flips to **`0 / 10,600`** (`0.000%`), `0/2,000` false escalations on interior controls, **`2.50%`** (`25/1,000`) natural escalation rate, and **`+2.18%`** median amortized latency overhead (`1,528 ns` vs `1,496 ns` raw C11 Cholesky).

### Track V5: Quantized LLM Margins, Spectral Sleep Consolidation, MoE Routers & Mean-Centered FWHT
- **Hessian Cholesky Breakdown (`PC-WSC`):** Layer 0 of 8B prover has $\kappa(H_0) = 8.12 \times 10^{20}$ and fails FP64 & FP32 Cholesky at damping $a=0$; calibrated damping $a_0^* = 0.0824$ restores factorization (`-12.1%` hMSE vs `0.15`), though globally isotropic damping over-damps vs small $a=0.01$.
- **Output Margin TubeGuard (`H2`):** On quantized 8B Lean prover (`7.61%` token flips, `8,192` tokens) and 35B MoE (`40L 256E top-8`), inference-observable logit margin $\Delta(z) = z_{(1)} - z_{(2)}$ predicts silent argmax flips with **AUROC `0.921–0.946`**. Escalating the bottom `10%` margin slice catches `58.1%` of flips (`+48.0 pp` vs random, `+21.0 pp` vs entropy; `19.9x` 64-token proof survival). False-safe flips above median margin: `0.48%` on 8B dense (`0.00%` above `5.625`), rising `2.8x` to `1.34%` at 3-bit MoE due to upstream representation drift.
- **MoE Router Cliff & MC-FWHT (`H3`/`H4`):** Router swaps cause `1.70x–2.07x` L2 jumps (`3.90x` on 3+ swaps). Exact FP16 routers (`0.06%` bytes) cut flips `14–19 pp`, yet `54.5%–76.9%` still flip because `78%–81%` of router flips originate in upstream activation drift $\delta h$. Mean-centered FWHT (`MC-FWHT`) removes **92.0%** of BF16->NVFP4 perplexity loss on 35B MoE (`2.9224 -> 2.8842` vs BF16 `2.8809`), whereas uncentered FWHT worsens DC-shifted blocks via Walsh-DC re-spiking.
- **Zero-Training Spectral Sleep (`USWS-MLP`):** Centered spectral contraction $A_{\mathrm{new}} = A(\gamma I + (1-\gamma) H_{c,V}(H_{c,V}+\lambda I)^{-1})$ on MLP down-projections (`0` gradient steps, `25.3s`) lifts `Pass@4` from `37/80 -> 41/80` (`51.25%`) and beats matched-Frobenius random spectral null on calibration drift by `187.4x` (while supervised CE+KL replay sharpens `Pass@1` `19->27/80` at the strict-subset cost of `Pass@4` `41->33/80`, McNemar `p=0.0078125`).

### Track V6: Zero-Float Quantum Bootstrap & Two-Regime Hankel Wilkinson Cliff
- **Exact Moment Bootstrap:** 1D anharmonic/double-well Hamiltonian $H = p^2 + \mu x^2 + g x^4$, exact rational recursion for $m_{2s}(E, m_2)$, Hankel matrix $M^{(K)}(E, m_2) \succeq 0$, continuum box exclusion via exact integer quadratic witness $\overline{Q}_v(B) < 0$ + exact area conservation. Certified tight brackets for $g \in \{0.1, 1, 10\}$ and double-well tunneling doublets $\mu \in \{-2, -4\}$ (`0` Python/C11 mismatches across `7,984` boxes).
- **Two-Regime Hankel Cliff:**
  - Harmonic exact eigenstate $(E_0=1, m_2=1/2)$: raw FP64 `eigvalsh` falsely rejects at **$K_{\mathrm{cliff}} = 18$** ($\log_{10}\kappa_2 = 18.22$, $\lambda_{\min} = -2.47 \times 10^{-2}$), whereas `cholesky` delays the cliff to $K = 38$ and diagonally equilibrated `eigvalsh` ($D M D$) delays it to **$K = 40$**.
  - Double-well $\mu = -5$ frontier: raw FP64 `eigvalsh` hits **`33.0%`** silent sign flips at $K=18$ (`66/200`: `45` false exclusions, `21` false acceptances; $\log_{10}\kappa_2 = 19.64$) and **`51.5%`** at $K=20$ (`103/200`; $\log_{10}\kappa_2 = 22.69$). Setting a loose tolerance `reltol=1e-12` causes **`100%` false acceptance** of infeasible points at $K \in \{16, 18, 20\}$. Meanwhile diagonal equilibration + Cholesky achieves **`0/1,000`** flips through $K=20$ ($\max \log_{10}\kappa_{\mathrm{eq}} = 12.59$).

### Track V7: Blackwell `sm_120a` Hardware SASS/FMA Antisymmetry, Fused TubeGuard & 1-Bit Crest-Gated NVFP4
- **FMA Sign-Flip & Antisymmetry Cliff (`12,000` cases):** Strict no-FMA CPU vs GPU achieves `0/12,000` sign disagreements. Default `-O3 -fmad=true` (`FMUL+FFMA` / `DMUL+DFMA`) induces **`766/2,000` (38.3%)** FP32 and **`637/2,000` (31.9%)** FP64 $2\times 2$ determinant sign flips, plus **`90.25%`** FP32 and **`86.25%`** FP64 antisymmetry violations ($\det(a,b;c,d) \neq -\det(c,d;a,b)$! Witness: FP32 `(16391,16390,16394,16393)` exact `+3` -> `-1/-4`; FP64 `(268435463..466)` exact `-2` -> `+6/+8`), and amplifies `dot_margin_fp32` errors `3.65x`. `--use_fast_math` collapses orbital reciprocals to unrefined `MUFU.RCP` (`244` exact flips).
- **Mean-Centering vs Lone-Spike Obstruction & 1-Bit Crest Gate:**
  - Mean-centering eliminates `100%` (`0/3,000`) of DC-cliff `FWHT_16` failures.
  - **Honest Obstruction:** On a 1-sparse zero-DC attention-sink spike, Hadamard spreads the spike across all 16 lanes into E2M1's coarsest `[4, 6]` logarithmic gap (`33%`), worsening rel-L2 (`0.0922 -> 0.1134`) and flips (`734 -> 861`).
  - **Division-Free 1-Bit Crest Gate (`2*c_amax^2 > c_ss && 48*mu^2 < c_ss`, `0.0625 bpw` `__ballot_sync`):** Bypasses FWHT strictly on lone-spike zero-DC blocks (`100%` bypass on 1-sparse -> `-18.2%` L2, `-22.5%` flips vs `mcfwht16`; `0%` bypass on bimodal DC cliff -> `14.4x` better L2 than plain; `56.3%` bypass on 50/50 mix -> `-16.7%` L2 vs `mcfwht16`, `-10.7%` vs 3-seed random null) at **`+0.32%` latency** (`93.75%` DRAM SOL, `0` spills).
- **Fused Hardware TubeGuard (`V=151,936, B=128`):** Single-pass top-2 margin kernel adds only `+2.72%` latency over FP32 `argmax` (`1.91x` faster & `-45.8%` energy vs 2-pass; `B=1` split-V `7.55 us` FP16 / `7.83 us` FP32).

### Track V8: The Popper Machine — Exact Zero-Float Dual-Oracle Falsifier
- Evaluates strictly typed AST conjectures over 14 domains in Python (`Fraction`) + ISO C11 checked `__int128` (`6.86M` evals/sec single-threaded; `0` Python/C11 mismatches).
- Killed `1,585/2,928` (`54.13%`) conjectures (`50/50` traps, `53/209` live external-model claims including `27/161` at `confidence >= 0.80`), isolating `382` Pareto-sharp brackets (`~4,700` verified falsehoods killed/USD projected on cloud batch).

---

## Remaining Non-Bio Compute Budget
- Hugging Face Cloud GPU: `~$30` approved remaining (A100/H200/RTX-PRO-6000)
- NVIDIA Brev `sm_120` Blackwell: `~$12.40` remaining (`$0.78–$3.02/hr`, privileged `ncu`/SASS)
- Local CPU: exact ISO C11 / zero-float Python (`<64 MiB` RSS per job) + CI Lean `4.36.0` (`leanchecker --fresh`).

---

## YOUR THREE REQUIRED DELIVERABLES

1. **The Deepest Unifying Exact Mathematical Theorem (Stage A -> B, coordinate-free, ZERO vocabulary smuggling):**
   - Formulate a SINGLE exact mathematical theorem connecting ALL FIVE empirically observed sign-flip cliffs (`V2 Q[i] coupler passivity/resonance`, `V4 AC grid/orbital/LAPACK`, `V5 quantized LLM margin/PC-WSC/MoE`, `V6 Quantum Bootstrap Hankel K>=18`, `V7 Blackwell FMA 2x2 det`).
   - Specifically derive the **Universal Wilkinson-Tube Sign-Stability & Optimal Two-Tier Escalation Law**:
     (a) Exact certified safety radius $\rho_\varepsilon(x)$ guaranteeing zero sign flips outside the tube ($|\widehat{\Phi}(x)| > \rho_\varepsilon(x) \implies \operatorname{sgn}(\widehat{\Phi}(x)) = \operatorname{sgn}(\Phi(x))$), including the exact error-composition law under upstream drift $\delta h$ (explaining V5's MoE `H3`/`H5` obstruction!).
     (b) Exact structural dichotomy (expressed via group/congruence action $G$ on the representation of $x$!) cleanly separating **Conditioning-Fixable / Gauge-Ejectable Cliffs** (where an invariant-preserving transformation $g \in G$ — such as MC-FWHT, diagonal Hankel equilibration $D M D$, De Groote gauge change, or FMA-free Kahan/Dekker splitting — strictly shrinks $\rho_\varepsilon(g \cdot x) / |\Phi(g \cdot x)| < 1$) from **Intrinsic Boundary / Escalation-Required Cliffs** (where $\inf_{g \in G} \rho_\varepsilon(g \cdot x) / |\Phi(g \cdot x)| \ge 1$, such as resonant poles $\det Y_{II}=0$, AC-PF saddle-node noses $\det J=0$, exact logit ties $z_{(1)}=z_{(2)}$, or orbit-invariant mod-4 Farkas obstructions).
     (c) Optimal two-tier expected cost / escalation threshold condition.

2. **At Least 2 Surprising, Concrete Cross-Pillar Transfers We Have NOT Built Yet:**
   - Must transfer an EXACT mathematical operator (not a metaphor!) from one track above to another, with: (i) exact formula/algorithm, (ii) why it breaks an existing bottleneck, (iii) how to implement and test it immediately in zero-float Python/C11 with a sharp falsifiable kill gate and matched null control.
   - Make at least one of them immediately implementable in `<150` lines of zero-float Python + ISO C11!

3. **Top-3 Highest-+EV Next-Day Experiments (Strictly Non-Bio):**
   - Ranked by verified scientific/engineering payoff per dollar across remaining HF (`~$30`), Brev (`~$12.40`), and local C11/CI Lean capacity.
   - For each: exact hypothesis, exact budget allocation, exact falsifiable kill gate, and matched null control.
