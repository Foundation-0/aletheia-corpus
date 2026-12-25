# Frontier Research Ping-Pong — Round 4 FINAL (Adversarial Verdict, Group-Automata Tightness, Sticking-Floor Contract & Final Promotion Lock)

## Context & Mission
You are delivering **Round 4 (FINAL)** of the 4-round adversarial synthesis ping-pong.
- **Zero GPU usage.** Pure mathematics, exact rational/integer verification (`int`, `fractions.Fraction`, ZERO floats, ZERO bare `assert`s), and ruthlessly honest novelty/architecture arbitration.
- In Round 2, you proved the autonomous contraction-horizon task-quotient bound $|C|_{\min} = |Q / E_H|$ and surfaced 9 sharp kills against Round 1.
- In Round 3, your partner honestly accepted ALL 9 Round 2 kills (plus 4 independent Lean 4 verification receipts), turned the recursive Why-peel onto your OWN Round 2 theorem, and claimed 4 major new exact results (`R3-A..E`, `130,878` exact checks), while a sibling convergence weaver independently surfaced `2-bit Gray LOP3 mu_4` zero-multiplier quadrature (`P*=4`) and a Universal Mod-8 Parity Law ($d_0 \not\equiv 4L^2 \pmod 8$).
- **Your Final Mandate:** Attack Round 3's 4 challenges AND the sibling convergence results with maximum mathematical rigor, lock the exact surviving theorems vs minimal impossibility walls, assign brutally honest `N0 / N1 / N2` novelty labels, and output the definitive **Top-3 Highest-EV Next Builds** (RTX 3080 Stage-1, Lean 4 formalization, and hardware/systems target) with hard preregistered kill gates!

## Primary Files on Disk (Read Directly — Do Not Rely on Summaries)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND3_NEON_XHIGH.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/verify_round3_synthesis.py` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND3_ORACLE_OUT.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND2_ASTRA_ULTRA.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ROUND2_ASTRA_ULTRA_RECEIPT.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/convergence_weaver/FINDINGS.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/convergence_weaver/WEAVER_WAVE1_REPORT.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/FINDINGS.md` (check how the rational stereographic $\Phi_{\text{stereo}}$ chart & `CrystalSpinor-0` benchmark protocol must be updated to match the final PR-CW-TE architecture & sticking-floor contract!)

## Mandatory Round 4 Attack & Closure Agenda (Address ALL 6 Points!)
1. **Attack `R3-B` (Non-Autonomous Repeater Bound $|C|^{H+1} \ge \max_u |T_u(Q)|$ & Group-Automata Tightness):**
   - Test Round 3's Claim 1 (`A8` `H=8` repeater slashing $n=12$ from `5 -> 1` protected bit, $n=16$ at `1` bit, $n=25$ at `2` bits, walls at $n=17, 26$):
     - Is the repeater feedback actually **smuggling protected memory inside the workspace via a non-contracting timing/phase channel**, or does the workspace genuinely contract strictly in sup norm at EVERY step $t$ while the repeater refreshes the state before horizon $H$ expires?
     - **Group-Automata Tightness Test (Round 3 Challenge 1):** Beyond delay+parity (abelian/shift registers), test non-abelian finite-state group automata (e.g., $S_3$ or $D_4$ word problem of horizon $n$, or $k$-bit parity + carry-chain addition) — does $|C|^{H+1} \ge \max_u |T_u(Q)|$ remain achievable, or is there an **encoding / contraction-width / non-abelian obstruction** that separates achievable repeater memory from the pure counting bound $|C|^{H+1}$?! Find the sharpest exact theorem or counterexample!
     - **Information-Theoretic Reality Check:** Weigh the exact raw-bit accounting honestly (digital null `13/17/26b` vs repeater `1/2` protected bits + `H`-step workspace bandwidth): when does a contracting-workspace repeater genuinely beat a flat digital shift register in real hardware/neural architectures, and when is it strictly inferior?
2. **Attack `R3-C` (Rounding Duality & Sticking-Floor Dead Zone $R_{\mathrm{stick}}(q) = \lfloor \frac{1}{2(1-q)} \rfloor$):**
   - Verify exact tight bounds for round-to-nearest (ties-to-even vs ties-away-from-zero vs stochastic rounding!) on $\mathbb{Z}$ under $x \mapsto \mathrm{round}(q x)$:
     - Prove exact fixed-point set size $2 R_{\mathrm{stick}}(q) + 1$ and exact worst-case sticking radius!
     - **Sticking-Floor Contract (Round 3 Challenge 3):** Formulate the exact necessary & sufficient contract distinguishing: (a) **honest finite-horizon contraction** (requiring either truncation / outward-bias-free floor / stochastic rounding, OR explicitly accounting for the $\log_2(2 R_{\mathrm{stick}}(q) + 1)$ unintended sticky LSBs as part of $|C|$!) vs (b) **unintended LSB smuggling** where round-to-nearest hides persistent memory inside supposedly contracting activations!
3. **Attack `R3-D` (`SG-Hub v2` Rank-1 Schur-Adapted Dock + Rare-Spike `>1800x` Looseness):**
   - Verify whether `SG-Hub v2`'s Rank-1 Schur-adapted dock genuinely recovers `100%` of the `1002001/2001` SNR advantage WITHOUT introducing a new rank-collapse, estimation-variance, or out-of-distribution covariance-shift wall!
   - Characterize the exact boundary where `SG-Hub v2` succeeds vs fails under finite-sample empirical nuisance covariance estimation!
4. **Attack `R3-E` (Carrier-Demodulated Strip & Rational `[1/1]^2` Padé RK2-PCS Coupled Stability):**
   - Verify Round 3's carrier-demodulated strip eliminating $n=6, 12$ sign flips and beating $G_B$ by $(7n+3)/(n+5) \to 7\times$ monotonically — check whether ANY frequency mismatch $\Delta \omega \neq 0$ reintroduces sign flips!
   - **Coupled RK2-PCS Stability (Round 3 Challenge 2):** Test `sqrt`/div-free rational `[1/1]^2` Padé RK2-PCS under **coupled state-dependent fields** $H(s)$ (as in `D4-S2-LLG` Othello & `CrystalSpinor-0`): does it remain strictly norm-preserving, $D_4$-equivariant, and free of `implicit_midpoint_can_escape` teleportation (remember Strike 9 proved implicit midpoint teleports $-e_3 \to e_1$ at $h=4, \alpha=1$!)? Find any step-size stability wall!
5. **Adversarial Audit of Sibling Convergence Highlights (`convergence_weaver` + `crystalspinor_v0`):**
   - Stress-test the **`2-bit Gray LOP3 mu_4` zero-multiplier `P*=4` quadrature** and **Universal Mod-8 Parity Law ($d_0 \not\equiv 4L^2 \pmod 8$)**: check exactness, test for any edge case (e.g., $L = 0$, $d_0 \in \{1..16\}$, overflow/bias in shift-and-subtract dyadic $\lambda = i(1-2^{-s})$ under truncation vs round-to-nearest sticking floor!).
   - Audit `CrystalSpinor-0` (`crystalspinor_v0/FINDINGS.md`): what EXACT changes must be applied to `CrystalSpinor-0`'s RTX 3080 Stage-1 protocol so it actually tests the **final unified `PR-CW-TE` architecture** (including sticking-floor controls and non-autonomous repeater vs digital-register ablations) instead of an unhardened Round-1 prototype?
6. **Final Promotion Lock (`N0 / N1 / N2`) & Top-3 Highest-EV Next Builds:**
   - Produce a final, brutally honest table of every object/theorem across Rounds 1–4 with exact novelty tag (`N0`, `N1`, `N2` — ZERO inflated claims!), exact verified proof/oracle status, and exact minimal impossibility walls.
   - Specify the **Top-3 Highest-EV Next Builds** ranked by `(scientific + engineering impact) / cost`:
     1. **Build #1 (RTX 3080 `8 GiB` Stage-1 GPU Experiment, `<15 min`):** Exact preregistered arms, matched nulls (including digital-register & sticking-floor nulls!), and hard pass/kill gates.
     2. **Build #2 (Pure Lean 4 + `leanchecker` Formalization Target):** Exact theorem list to formalize next in `Foundation-0/math0`.
     3. **Build #3 (Real Hardware / Systems Target — `SiliKernels`/`SiliSense`/`Dory`/`Nanbeige4.3`):** Exact zero-fluff engineering deployment path!

## Independent Exact Verification Oracle (`verify_round4_final.py`)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/verify_round4_final.py` (ZERO imports from Round 1/2/3 scripts, ZERO floats, ZERO bare `assert`s — use explicit `if not cond: raise RuntimeError(...)`, pure `int`/`fractions.Fraction`).
- Verify EVERY theorem, group-automaton test, sticking-floor bound, `SG-Hub v2` perturbation test, coupled RK2-PCS stability test, carrier-mismatch test, and Mod-8 Parity / LOP3 check you claim!
- Run in all 3 isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical JSON output at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND4_ORACLE_OUT.json`.

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND4_ASTRA_ULTRA_FINAL.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/verify_round4_final.py` + `ROUND4_ORACLE_OUT.json` (`3× -I` bit-exact)
3. Concise final receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ROUND4_ASTRA_ULTRA_RECEIPT.md` (`<=30` lines: final verdicts, SHAs, exact predicate counts, minimal impossibility walls, and Top-3 Next Builds).
