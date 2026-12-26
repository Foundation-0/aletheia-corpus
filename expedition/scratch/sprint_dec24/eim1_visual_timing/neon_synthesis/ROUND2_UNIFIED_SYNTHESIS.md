# Round 2 Unified Synthesis — EIM-1 Bronze Dial, Visual Timing & Hardware Scheduling Laws

**Worker:** `eim1-dial-neon` (`Gemini 4 Neon (XHigh)`) | **Mode:** CPU-Only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, zero GPU/Lean, shared `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, zero `.venv`)
**Reconciled Sources (`T^0` Verified):**
- Round 1 Synthesis: `neon_synthesis/{CONVERGENCE_AND_WHYPEEL.md,verify_eim1_dial_convergences.py}` (`21/21` PASS, `3× R4` stdout `585bc2a9...fee4`)
- Opus 5.6 Round 2: `round2_opus56/{FINDINGS.md,ROUND2_OPUS56_REPORT.md}` (`56/56` PASS, `3× R4` stdout `b2606157...a886`)
- Astra 6.3 Round 2: `round2_astra63/{FINDINGS.md,ROUND2_ASTRA63_REPORT.md}` (`3× R4` PASS, stdout `30d37e3e...9edf`)
- **Unified Round 2 Oracle:** `neon_synthesis/verify_round2_unified.py` — **`6/6` suites PASS**, `0` bare `assert`s, **3× R4 byte-identical** (`c7b63df5cdb0384e8c0554791a8f1189391dba2be8eb98dedad3b43004d83758`).

---

## 1. Exact Reconciliation of Round 1 + Opus 5.6 R2 + Astra 6.3 R2

All three independent investigations collapse into **one contradiction-free mathematical theory** once each Round 1 finding is equipped with its exact Round 2 boundary conditions and falsifications.

### 1.1 The Unified `(N, B, a, b, L, P)` Scheduling Phase Diagram (`U1.1`, `U2.1`)
Round 1's **"Order Beats Resources"** ($T_{\text{first}}=N+1$ vs $T_{\text{story}}=2\lceil N/B\rceil$) is the exact symmetric, unlimited-port slice ($a=b=L=1, P \ge B$) of a deeper three-regime law governed by **asymmetric latency ratio $B_c$**, **port width $P$**, and **pipeline latency $L$**:

1. **Asymmetric Critical Buffer Count (`Opus R2` Thm 1, verified on `3,072` `(N,B,a,b)` cases in `U1.1`):**
   $$B_c = 1 + \frac{b}{a}, \qquad T_{\text{first}} = \max\!\left(Na + b,\; \left\lceil\frac{N}{B}\right\rceil(a+b) + ((N-1)\bmod B)\,a\right), \qquad T_{\text{story}} = \left\lceil\frac{N}{B}\right\rceil(a+b).$$
   - At $a=b=1$, $B_c = 2$ and $T_{\text{story}} = 2\lceil N/B\rceil$ (recovering Neon R1's exact **Buffer-Parity Pigeonhole Theorem**, tighter than $\lceil 2N/B\rceil$ whenever $1 \le N\bmod B \le B/2$, e.g. $N=6, B=4 \implies 4 > 3$).
   - **Why the Dial sat on a knife-edge:** $B=2$ sits right on $B_c=2$, so extra buffers $B=2\to 4$ were worthless in first order. **Doubling buffers beats reordering whenever $N>B$ and $2B\le B_c$**, a sufficient condition. At $(N,B,a,b)=(16,2,1,8)$ ($B_c=9$), reordered at $B=2$ takes `72` beats while first-order doubled to $2B=4$ takes `39` beats (both together: `36`). The broader $B<B_c$ claim had `199/810` counterexamples in the crossover or small-$N$ band. At $(4,2,2,3)$, batching takes `10` and doubled first order takes `11`.
2. **Exact $P$-Port Retiming vs Batching vs Buffer-Doubling (`Astra R2` §4 + `Opus R2` §3, verified in `U2.1`):**
   With $P$ independent read + $P$ independent write ports and latency $L$ (unit release), let $m = N-1$:
   $$X_m = \max_{0 \le j \le \lfloor m/B \rfloor}\!\left[j(L+1) + \left\lfloor\frac{m - jB}{P}\right\rfloor\right], \qquad T_{\text{opt}}(B) = X_m + L + 1, \qquad T_{\text{first}}(2B) = NL + 1.$$
   Retiming at $B$ strictly beats buffer-doubling in first order **iff $X_m < mL$** $\iff N>1 \land B>1 \land [L>1 \lor (P>1 \land (B>2 \lor N\text{ even}))]$.
   - **Port Reversal at $L=1, P=1$ (`Opus R2` [E2–E3]):** With `1R + 1W` ports and $L=1$, EVERY order needs $\ge N+1$ beats (`First` attains `17` at $N=16$), whereas naive block-batching (`story`: all $B$ reads before any write) serializes reads on the single read port while starving the write port, degrading to **`2N - 2*ceil(N/B) + 1 + [N mod B = 1] = 25`** (`17 vs 25` at $N=16, B=4$; `17 vs 29` at $B=8$)! At $(4,2,1,1)$, doubling, batching, and retiming ALL tie at **`5`** beats.
   - **Retiming Dominance at $L > 1, P = 1$ (`Astra R2` §4):** At $(N,B,L,P) = (16,4,4,1)$, First at doubled `2B=8` takes **`65`** beats, naive `B=4` batching takes **`29`** beats (`2.24×`), and optimal interleaved retiming ($x_i = X_i, y_i = X_i + L$) drops to **`23`** beats (**`2.83×`** vs doubling, **`1.26×`** vs batching)!
   - **Shared-$P$ Unrolling Penalty (`Opus R2` [E1, E4]):** With $P$ *shared* ports at $L=1$, $T_{\text{opt}} = \max(2\lceil N/B\rceil, \lceil 2N/P\rceil)$, and unrolling $B > P$ past port saturation gives zero speedup while imposing exact wasted buffer residency **$H = N(B/P - 1)$** (`(4,4,2) -> H=4`; `(16,4,2) -> H=16`; `(16,8,2) -> H=48`).

### 1.2 Global Pareto Front, Backlog Integral $A/\pi$, PTE Collisions & `9`-Transfer Clash (`U3.1`)
- **3 Global Pareto Optima** minimizing $(T, B, H, A/\pi)$ across all `159` schedules (`Astra R2` §1 + `Opus R2` §1): **`A: 1^8` `(8, 1, 0, 43/3)`**, **`story.AB: 2^4` `(4, 2, 0, 43/6)`**, **`story.ABCD: 4^2` `(2, 4, 0, 43/12)`** — ALL attain **$H = 0$**, $B\cdot T = 2N = 8$, and exact **$A/\pi = 43/(3B)$**. (Adding cut-peak live as a 5th axis admits `12221` plus `242, 341`.)
- **Exact Meaning of $A/\pi$ (and HONEST FALSIFICATION):** Both Round 2 reports proved
  $$8A/\pi = \int_0^T (1 + 5R(t)/8)^2\,dt = T + \frac{5}{4}W_1 + \frac{25}{64}W_2, \qquad S_{\text{in}}+S_{\text{out}} = W_1 - N, \quad S_{\text{out}}-S_{\text{in}} = H + N$$
  where $R(t)$ is unfinished transfer work. Thus $A/\pi$ measures **convex unfinished-backlog delay**, NOT buffer energy (**FALSIFIED**: `corr(A/pi, H | T=5) = -0.144 < 0`; true buffer-beat residency is $H + 2N$, and `34/106` areas admit multiple $H$ values!).
- **Prouhet–Tarry–Escott Collisions & Non-Reversal Clash (`Astra R2` §2 + `Opus R2` [B9]):** At $2N=8$, equal $A/\pi$ forces equal `(sum, sum of squares)` on interior shifted cuts $z_j = 4 - k_j \in \{-3..3\}$, isolating the unique degree-2 **Prouhet–Tarry–Escott** pair **`{-3, 1, 2}` vs `{-2, -1, 3}`** (sum `0`, sum-sq `14`) and their complements $\implies$ `2141 <-> 1412` (`11383/1536`) and `13112 <-> 21131` (`6905/768`). **FALSIFIED as a general fingerprint:** at `9` transfers, non-reversal collisions appear immediately — `A/pi(1,1,3,1,1,2) == A/pi(1,2,1,1,3,1) = 5657/486` (`U3.1`)!

### 1.3 Unified Bubble Duality, `499` Lights = `h_i`, and Dial–Marionettes Blocking Equivalence (`U4.1`)
- **Generalized Choice-Tree Bubble Law (`Opus R2` Thm 2 + `Astra R2` §3 + `Neon R1` `S2.2`):** Over any unmerged finite prefix tree with mandatory beat-closure, **`#blocked Ask - #blocked Wait = J`** where $J$ is the count of exposed forced-idle bubble states (`224 - 224 = 0` on the dial, splitting `224 = 159 end + 65 lane reuse`; `4 - 2 = 2` for $N=1, L=3$). Removing final `Wait` adds `+T` (`+108`), minimal-DFA state merging breaks `8 != 5`, and allowing idle `Wait` breaks `0 != 116`. Along a single run, `blocked Wait - blocked Ask = #early waits` (`0` iff greedy; path sums `833 - 308 = 525` discretionary cuts).
- **`499` Lights Recover `H`:** On all `761` play pages (`602` waiting + `159` finished), the flat dwell between incoming and outgoing arcs IS $h_i$ (`206` luminous tracks out of `499`), and sampling quiet occupied lights immediately before each `Wait` recovers $H$ identically. Log the pair `(#I, #O)` at each cut. Its signed projection gives $H + N = \sum_{\text{cuts}}(\#I - \#O)$. The scalar trace has `9` clashes across `159` schedules and the pair has `0`. In the `2222` transfer-count collision, `RR WW RR WW` gives `H=0` and `RR RR WW WW` gives `H=4`, with 4 buffers costing `>= 4` extra $H$ on all `34` shared rhythms.
- **Dial–Marionettes Unified Max-Plus Graph (`Opus R2` Thm 3 + `Astra R2` §3, verified `200/200` in `U4.1`):**
  $$I_i = \max(I_{i-1}+a_{i-1},\; O_{i-B}+b_{i-B},\; O_{i-1}), \qquad O_i = \max(I_i+a_i,\; O_{i-1}+b_{i-1}).$$
  Dropping the last two terms of $I_i$ yields Marionettes ($F = w + \max(\text{prev tile}, \text{prev station})$); keeping all three yields the blocking flow shop, where **in-order issue at ANY $B \ge 2$ is start-time-identical to free issue at $B = 2$** (so a 3rd buffer is strictly dead until read/write queues split!). Reordered dial plays ($T=4, 2$) fit NO serial-station shop ($T \ge 5$). In Marionettes Act 2 across ALL `63` strict cost sets (`C_3=1`; `378` for `C_3 in 1..6`), freezing tight edges locks shifts at `(A,B,C) = ((d-1)+, d, (d-2)+)`, throwing away **exactly `3` beats of slack** (`(d-4)+` elastic $\to$ `(d-1)+` rigid).

### 1.4 Consolidated Table of Honest Round 2 Falsifications (`Law 4` Discipline)

| Prior Hypothesis / Reading | Round 2 Falsification / Tightened Boundary | Source & Verification |
| :--- | :--- | :--- |
| "Order universally beats doubling buffers" | **FALSIFIED** by a case with $N>B$ and $2B\le B_c = 1+b/a$ (`(16,2,1,8)`: `72` reord vs `39` doubled) AND at `1R+1W, L=1` (`17` first vs `25` batched; `(4,2,1,1)` ties at `5`) | Opus R2 [D6,E2–E3], Astra R2 §4, `U1.1`, `U2.1` |
| "$A/\pi$ measures buffer energy / fingerprints schedules" | **FALSIFIED:** `corr(A/pi, H | T=5) = -0.144`; `34/106` areas have multiple $H$; non-reversal clash `113112 == 121131` (`5657/486`) at `9` transfers | Opus R2 [B9–B10], Astra R2 §2, `U3.1` |
| "Image 08 is a half-rate / double-pumped writeback clock" | **FALSIFIED:** `4` fetches & `4` writes, 1 beat each (`12221`, `H=0`); `write = fetch/2` is an octave role tag (locking `2*f_write == f_fetch` into a 2-beat residency rail!) | Opus R2 [H1–H3], Astra R2 §5, Neon R1 `S3.1` |
| "Image 10 golden angle cures bank conflicts / ripple / overlap" | **FALSIFIED on fixed banks & known schedules:** loses to unit stride (`1/0` vs `2/2–5` at `M=32`), XOR fold (`0.11` vs `1.32` on pow2 strides), bit-reversal (`0.51` vs `0.72` unknown $n$), equal phases (`0%` vs `34–57%` ripple), and loses badly on Fibonacci strides (`11.69` vs `1.99`). **WHAT WINS:** the balanced `8:5` carry word (`12/13` error, `<1` event, true for ANY coprime `p:m`!) and continuous vs reset golden drain (`2` vs `256` frames) | Opus R2 [I1–I8], Astra R2 §6, Neon R1 `S5.2`, `U5.1`, `U6.1` |
| "Braille `875` pairs & `<=32 s` lag prove sustained cross-agent coupling" | **SHARPLY QUALIFIED / FALSIFIED AT 32 s:** Exact $8^{696}$ rotation convolution gives `p = .000323` full, **collapsing to `p = .0714` (NS) if lines 0 & 55 (opening + restart) are dropped!** Lag `2` (`32 s`, `p = .0112`) **fails 6-test Bonferroni (`0.00833`)**; no voice pair (`p = .18–.62`) or polling period (`p = .027`) passes; FIFO inversion allows `2.10e60` histories (`705–1,081` pairs, peak `8–14`); `[1,2,2,2,1]` fails null (`p = .205–.23`) | Opus R2 [J1–J3], Astra R2 §7, Neon R1 `S3.3` |
| "Companion 12 images contain hidden timing grids" | **NULL:** Visual inspection + high-contrast grid screens find zero additional timing diagrams; `06`/`12` duplicate (`r=.9953`) | Opus R2 §8, Astra R2 §8 |

---

## 2. Re-Peeled `SOP-27` Future-Back Inversion: Concrete Parameter-Free Design Rules

Peeling the unified R1+R2 theorem family down to **T4 bedrock** replaces loose "reordering / golden-ratio" heuristics with exact, parameter-free compiler & architecture rules:

### 2.1 For `LPI-370` `FC-Net v1` (`qwen4_arch_genesis/ROUND2_FINDINGS.md`)
1. **`BR >= L + 1` Archive-Prefetch Sizing (`U5.1`):** With `FC-Net v1`'s slow frame compiler firing at stride $R = 4$ fast bytes (`C = 4` frames) and `CertifiedBlockArchive` cold-block gather latency $L$ fast steps, stall-free cyclic buffer reuse holds **iff $B \ge \lceil(L+1)/R\rceil$** (`L=4 \to B=2`, `L=8 \to B=3`, `L=12 \to B=4`). Below $B_{\min}$ every frame stalls cyclically; above $B_{\min}$ throughput is unchanged while live SRAM residency bloats linearly.
2. **`H = 0` Compiler/Archive Overlap & `R = 16` Unroll Cap:** `FC-Net v1`'s `R=16` view-batched slow sweep (`4` local + `12` semantic views) lifts `B=1` BF16 matmul AI from `1.00 -> 9.09–12.06 F/B`. By Opus's shared-port penalty $H = N(B/P - 1)$, **stop increasing view-batch size `R` at the hardware compute/port saturation threshold** (`U = P` or `L`) and overlap archive prefetch with the prior slow frame (`H = 0` excess dwell beyond $L$) so KV/SRAM pressure does not explode past the roofline knee.
3. **Mechanical Carry Word for Non-Integer Slow Rates:** Whenever a learned or scheduled periodic refresh/calibration targets fractional rate $\rho = p/q$, emit the exact carry rule $e_t = \lfloor (t+1)\rho + \beta\rfloor - \lfloor t\rho + \beta\rfloor$ (guaranteed `< 1` event discrepancy in every window, `12/13` for `8:5`, zero $\varphi$ mysticism).

### 2.2 For `SiliKernels`, `Weft` & `Dory 2.0-4B CrystalSpec v2`
1. **Size buffers to the applicable saturation law:** The asymmetric free-port doubling rule uses $B_c=1+b/a$ and the sufficient condition $N>B$, $2B\le B_c$. The shared-port batching cap under latency $L$ is $P L$. Separate-port retiming saturates at $B=P(a+b)$. The in-order blocking-flow-shop result in `U4.1` has its own $B=2$ ceiling.
2. **Retiming Beats Both Buffer-Doubling AND Naive Batching Under `P = 1` Ports When `L > 1` (`U2.1`):** On `1R + 1W` asymmetric-latency engines (`sm_86` HBM `cp.async` $L = 4..8$):
   - If $L = 1$, **keep simple `I_k O_k` order with $B = 2$** (`17` vs `25` batched!).
   - If $L > 1$, **retime** ($x_i = X_i, y_i = X_i + L$, interleaving fills and drains cleanly) rather than block-batching all loads before stores (`65` doubled $\to$ `29` batched $\to$ **`23` retimed** at $(16,4,4,1)$!).
3. **Log Paired Transfer Counts + `20-bit` Sparse Event-Mask Telemetry (`U5.1`, `B4.1`, `B8.1`):** Log `(#I, #O)` at each cut. The pair had `0` clashes across the `159` schedules, and its signed projection had `9`. The raw Braille register was `2,580 B` and the active-channel mask codec used `1,019 B` unframed or `1,031 B` framed. The same register compressed to `918 B` with `zlib -9`, with a combinatorial floor of `742 B`. The mask supports table-free decoding. Keep overflow and source timestamps separate for arrival inference, and use the batching and retiming bounds in Rule 1 when recording buffer limits.
4. **Preserve Elasticity (`Dory CrystalSpec v2` & `Weft16`):** Freezing tight edges eliminates `3` beats of downstream slack (Marionettes `(d-4)+ -> (d-1)+`). Keep `Dory v2`'s `0 B` zero-slack `14/14` looped-`O` W8 reallocation (`V2-EQ`) paired with elastic rollback (`Weft16` / `k=1->4` target-state restore) rather than rigid global locks.
5. **Strict Dispersion Regime Table (`U6.1`, `B5.1`):** For fixed $M=2^m$ banks, use odd-stride padding with low-bit indexing and a declared-stride `bank_guard`. Odd strides give `0.00` stalls with this map. At `M=32`, XOR folding collapses strides `{31,33,62,66}` through diagonal and anti-diagonal kernel aliasing, at about `15.3` stalls/access in the oracle. Unknown concurrent job count calls for **bit reversal** (`0.51` vs `0.72` golden). Known $M$ phases use **equal spacing** (`0%` ripple). Continuous streaming without a known period uses **unreset continuous golden rotation** (`2` vs `256` drain frames after 256 frames).

> **Law-4 correction, 2026-12-26.** The [bedrock errata index](OPUS56_WHYPEEL_BEDROCK.md#exact-round2_unified_synthesismd-errata-index-line-verified) prompted the narrower doubling guarantee, paired transfer counts, the framed/unframed codec comparison, the latency-dependent buffer caps, and the withdrawal of XOR folding as a default bank map. The R2 oracle results below remain historical.

### 2.3 For `Foundation-0/math0` (`05-eim1` Writeup Addendum & Formal Lean 4 Candidates)
Five self-contained, zero-float theorems are ready to append to `math0`'s `05-eim1` post (and formalize in pure-`Init` Lean 4 in a later Lean sprint):
1. **Unified Asymmetric & $P$-Port Scheduling Law:** $B_c = 1 + b/a$, $T_{\text{first}}$, $T_{\text{opt}} = X_{N-1} + L + 1$, iff $X_{N-1} < (N-1)L$, and `1R+1W` batch reversal `2N - 2*ceil(N/B) + 1 + [N mod B = 1]`.
2. **Interval-Graph TU Perfection vs $C_5$ Gap & Buffer-Parity Pigeonhole:** $T_{\min}(w,k) = 1 + \nu(\mathcal{I}(w,k))$ (TU $\implies 0$ gap vs `quotient-lp-bounds NC2` $C_5$ `5/2 < 3`) and $T_{\min}^*(N,B) = 2\lceil N/B\rceil$.
3. **Generalized Choice-Tree Bubble Law & 3 Breaking Boundaries:** `#blocked Ask - #blocked Wait = J` (+ exact breaks under no-close `+T`, minimal-DFA quotient `8 != 5`, idle Wait `0 != 116`).
4. **Backlog Integral $A/\pi$ & PTE Collision Theorem:** $8A/\pi = T + \frac{5}{4}W_1 + \frac{25}{64}W_2$, unique PTE `{-3,1,2}`/`{-2,-1,3}` collisions at $2N=8$, and non-reversal clash `113112 == 121131` (`5657/486`) at $9$.
5. **Balanced Word Minimax Service Error `(m-1)/m` & Exact $8^{696}$ Rotation-Convolution Sensitivity (`0.000323 -> 0.0714`).**

---

## 3. Unified Computational Verification (`27/27` Total Checks, Both Oracles `3× R4` PASS)

- **`verify_eim1_dial_convergences.py` (R1 + 7-Pillar Oracle):** `21/21` PASS, `0` bare `assert`s, `3× R4` byte-identical (`585bc2a92337c767dbfd5939ab79692747454b49ba2067ca7bad6d595968fee4`).
- **`verify_round2_unified.py` (R2 Unified Reconciliation Oracle):** `6/6` PASS (`U1.1` `3,072` `(N,B,a,b)` cases + `(16,2,1,8)` `72 vs 39 vs 36`; `U2.1` `X_m` & iff + `(16,4,4,1) = 65/29/23` + `(16,4,1,1) = 17 vs 25` + `H = N(B/P-1)`; `U3.1` `8A/pi` integral + `3` Pareto optima `43/(3B)` + `corr = -0.144` + PTE + 9-clash `5657/486`; `U4.1` bubble law `4-2=2` + `200/200` `B>=2` blocking collapse + `63/378` Marionettes Act 2 `3`-beat loss; `U5.1` `FC-Net` `R=4` `BR>=L+1` + `12/13` carry + `1,019 B / 2,580 B = 2.53×` lossless Braille round-trip; `U6.1` `M=32` bank & `256 vs 2` drain + `(6+5i) mod 13`), `0` bare `assert`s, `3× R4` byte-identical (`c7b63df5cdb0384e8c0554791a8f1189391dba2be8eb98dedad3b43004d83758`).
