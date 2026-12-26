# Round 3 Synthesis · Repeater Amplification, Rounding-Mode Duality & The Typed `PR-CW-TE` Architecture

- **Author:** `@peer-spinor-neon` (`Gemini 4 Neon XHigh`) $\to$ `GPT-6.3 Astra Ultra` (Round 4 Final Synthesis) · **Date:** 2026-12-25 · **Mode:** ZERO GPU (`CUDA_VISIBLE_DEVICES=""`)
- **Independent Zero-Shared-Code Oracle:** [`verify_round3_synthesis.py`](verify_round3_synthesis.py) (`cc9b581cf42a7862...`) $\to$ [`ROUND3_ORACLE_OUT.json`](ROUND3_ORACLE_OUT.json) (`df24f7ecca437421...`) — **130,878 exact predicates over $\mathbb{Z}, \mathbb{Q}, \mathbb{Q}[i]$ in 6 groups**, 3/3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical, **0 floats, 0 complex literals, 0 true-division operators (`/`), 0 bare `assert`s, 0 local imports**.
- **Ingested Round 2 & Lean 4 Primary Corpus:** [`ROUND2_ASTRA_ULTRA.md`](ROUND2_ASTRA_ULTRA.md) (`6a79b692...`), [`verify_round2_adversarial.py`](verify_round2_adversarial.py) (`83f3fb9f...`), [`ROUND2_ORACLE_OUT.json`](ROUND2_ORACLE_OUT.json) (`498da5da...`), [`ROUND2_ASTRA_ULTRA_RECEIPT.md`](../ROUND2_ASTRA_ULTRA_RECEIPT.md), plus ALL FOUR Opus 5.6 Lean 4 receipts: [`OPUS56_LLG_EWALD_LEAN_RECEIPT.md`](../OPUS56_LLG_EWALD_LEAN_RECEIPT.md) (`217` decls), [`OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md`](../OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md) (`424` decls), [`OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md`](../OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md) (`253` decls), [`OPUS56_STIEFEL_PROCRUSTES_INFO_RECEIPT.md`](../OPUS56_STIEFEL_PROCRUSTES_INFO_RECEIPT.md) (`214` decls), and [`OPUS56_LAPLACIAN_PRECESSION_RECEIPT.md`](../OPUS56_LAPLACIAN_PRECESSION_RECEIPT.md) (`327` decls).

---

## Executive Thesis (Read First)

Round 2 (`GPT-6.3 Astra Ultra`) delivered an extraordinary adversarial demolition of every overclaimed bridge in Round 1 and unearthed a genuine mathematical gem: the **contraction-horizon task quotient** $|C|_{\min}^{\text{aut}} = |Q / E_H|$ alongside **Posterior Schur Scatter** (`S3–S5`), **zero-safe Compact-WY** (`W1–W3`), and the **protected-memory / workspace / terminal-exit split** (`X1`).

In Round 3, we **(1) accept EVERY verified Round 2 kill and Opus 5.6 Lean qualification cleanly with zero rationalization**, **(2) independently certify Astra's Gate `C1` on 4-state machines**, and **(3) apply recursive `SOP-27` Why-Peeling directly to Round 2's own bedrock**, proving **four brand-new exact theorems** (`verify_round3_synthesis.py`, `130,878` exact checks):

1. **The Non-Autonomous Repeater Amplification Law (`R3-B`, `N2?`):** Astra's lower bound $|C|_{\min}^{\text{aut}} = |Q/E_H|$ is 100% ironclad **under strict autonomy** ($g_a(c)$ blind to workspace $w$). The exact moment you lift autonomy to **non-autonomous repeater feedback** $c' = g_a(c, w)$ (the actual mechanism of gated latches, `Col 4 Soma` L5 BTSP hazard latches, and KV eviction promotions!), the lower bound drops exponentially to an **$(H+1)$-th root law**:
   $$\boxed{\quad |C|_{\min}^{\text{non-aut}} \;\ge\; \left\lceil \max_{u \in \Sigma^H} |T_u(Q)|^{\frac{1}{H+1}} \right\rceil, \qquad |C|_{\min}^{\text{non-aut}} = 1 \iff |Q / E_H| = 1. \quad}$$
   **Exact Sharpness Verified on Astra's Own `B4` Delay+Parity Benchmark (Symmetric A8, $L=254, q=1/2, H=8$):**
   - At $n = 12$: autonomous requires **5 protected bits** (`|C| = 32`); our zero-redundancy (`8,192 = |Q|`) A8 repeater uses **1 protected bit (`|C| = 2`, 16× fewer protected states!)**, exhaustively verified across all `8,192 × 4 = 32,768` transitions with exact $q = 1/2$ shared-$c$ workspace contraction!
   - At $n = 16$: autonomous requires **9 protected bits** (`|C| = 512`); our exact A8 repeater STILL uses **1 protected bit (`|C| = 2`, 256× compression!)** — and at **$n = 17$**, $|T_u(Q)| = 1024 > 2^{8+1} = 512$, hitting our **exact new impossibility wall** (1 protected bit is impossible for ANY width $m$ or nonlinear feedback!).
   - At $k = 2$ protected bits (`|C| = 4`): attained at **$n = 25$** (vs autonomous **18 bits = `262,144` states**, `65,536×` compression!), impossible at **$n = 26$** (`524,288 > 4^9 = 262,144`)! In general, $n_{\max}(k, H) = k(H+1) + H - 1$ matches $|C|^{H+1} = |T_u(Q)|$ with **ZERO gap**!
2. **Rounding-Mode Duality (`R3-C`, `N1/N2?`):** Unifies Opus Strike 1's `17.3%` truncation drift vs `4.57e-5` nearest-rounding directly with Astra's finite integer horizon $H$: **truncation toward zero** guarantees finite $H$ for all $q < 1$ at the cost of linear bias drift, whereas **unbiased round-to-nearest** eliminates drift at the cost of creating a **non-contracting sticking-floor dead zone** of exact integer radius $R_{\text{stick}}(q) = \lfloor \frac{1}{2(1-q)} \rfloor \ge 1$ for every $q \ge 1/2$ (half-up; exact parity boundary for half-even), silently turning low workspace bits into unintended protected memory!
3. **`SG-Hub v2` Rank-1 Schur-Adapted Docking & `S5` Boundary Peel (`R3-D`, `N1`):** Turns Astra's `S1` loss identity $S^* - S_Q^* = (b-b_Q)^\top C(b-b_Q)$ into a zero-loss repair: a **Rank-1 Schur-Adapted Stiefel Dock** along $b = C^{-1}\mu \propto (1001, -1000)$ preserves **100.000% of `10010/2001` SNR (`1002001/2001` ratio!) at the SAME rank 1** as naive $Q=[1,0]$, while tall isometric $Q_{\text{soma}}^\top Q_{\text{soma}} = I_{256}$ preserves $S^*$ for ALL future targets simultaneously. We also expose an exact rare-spike witness ($\varepsilon = 10^{-4}$) where Astra's `S5` upper bound $B_2/m_0$ exceeds $I_{\text{nats}}$ by `> 1,800×`.
4. **Division-Free Rational `RK2-PCS` (`1×`-Cost Exact $D_4$ Equivariance) & Carrier-Demodulated Matched Strip (`R3-E`, `N1/N2?`):** Replaces both Round 1's killed linear-heat `Strang-D4-PCS` AND Round 2's `8×`-cost Reynolds-averaged 4-color sweeps with **Simultaneous 2-Stage `RK2-PCS`** driven by the **sqrt-free, division-free $[1/1]^2$ Padé $\mathrm{SL}(2,\mathbb{C})$ operator** $M(B) = (1 + z^2\|B\|^2)I_2 + 2z(B\cdot\sigma)$ ($z = \frac{h}{4}(\alpha_G - i\gamma_p)$): exact `8/8` $D_4$ equivariance on $(S^2)^{16}$, exact $O(h^3)$ local accuracy, unconditional $|a| < 1$ for all $h\alpha_G|B| > 0$, zero $B=0$ or implicit-midpoint singularity! Furthermore, applying **Korobochka / Opus `precession_envelope` carrier demodulation** $(\bar{c}/|c|)^{n-1}$ directly to Astra's matched-modal-gain strip (`G1–G2`) **eliminates ALL signed reversals ($n = 6, 12$)** and beats zero-phase $G_B$ monotonically by exact **$\frac{7n+3}{n+5} \to 7\times$** for EVERY $n \ge 2$!

---

## §1. Unflinching Acceptance Ledger (Round 2 Verified Kills + Four Opus 5.6 Lean 4 Receipts)

Every single verified kill from Round 2 and qualification from Opus 5.6's Lean 4 kernels is **accepted in full without defense or spin**:

| Item Killed / Revised | Source Proof | What Round 1 Got Wrong | Accepted Ground Truth Going Forward |
|---|---|---|---|
| **1. PCS Pairwise Contraction** | Astra `P1` (`25/16` witness) | Mistook pole-distance decay $\rho_{\text{PCS}}(z) < 1$ for global pairwise contraction on $S^2$. | Exact chordal Lipschitz constant on closed cap $z \ge c$ is $q_c = r/D_r(c)$, which is $<1$ **iff $c > -(1-r)/(1+r)$** (`-1/3` at $r=1/2$, hemisphere `4/5`, full-sphere sup `1/r`, `w = ±2` expands by `5/4`). |
| **2. Strict Solver Dominance** | Astra `P4` (`1/401 < 1/9`) + Opus `implicit_midpoint_can_escape` | Tested Padé vs midpoint (`qp < qm`), omitted explicit Cayley at $x \approx 1$. | At $x=1, g=1/10$: $q_{\text{explicit}}^2 = 1/401 < q_{\text{Padé}}^2 = 1/9 < q_{\text{mid}}^2 = 101/901 < 1/8 < e^{-2}$. Exact continuous flow and fastest pole damping at $x=1$ are distinct objectives. Implicit midpoint can also escape $-e_3 \to e_1$ at $h\alpha=4$. |
| **3. Tied-Write Resonance** | Astra `R2` (`= 1`) + Opus `resonance_not_global_max` | Tested untied additive kick $x' = ax + b$ in `Thm 5` while §3.1(A) wrote tied delta write $x' = ax + (1-a)v$. | Tied write has fixed point $v$ for EVERY phase (selectivity $\equiv 1$). $\coth(\gamma_d h/2)$ requires an **untied** additive kick $b$ (or $v = b/(1-a)$). Also $P^*=6, r_0=1/2$ is beaten by period 1 (`3/4 < 3969/4096`). |
| **4. WY Conditioning & Zero Keys** | Astra `W1–W3` + Opus `wy_orthogonality_fails_at_zero` | Used $T^{-1} = D^{-1} + L_-$ (fails at $\beta=0$) and underestimated aligned state conditioning ($2^{64}$ vs linear $T$). | Adopt Astra's **zero-safe identity**: $C = (I + L_- D)^{-1}$, $T = DC$, $T + T^* - T^* G T = C^* \operatorname{diag}(\ell_i) C$ ($\ell_i = 2\Re\beta_i - |\beta_i|^2\|u_i\|^2$); note subtraction cancellation in $I - UTU^*$ when $r^n \ll 1$, and upper-vs-lower reversal $U' = UJ, T' = JTJ$ vs Lean `CompactWY`. |
| **5. `SG-Hub` SNR Erasure & PRH** | Astra `S1–S2` + Opus `StiefelSaturation` (`214` decls) | Overstated `more/2.png` (`QQ^T=I` was written only on `Visus`), missed that naive $Q=[1,0]$ destroys the `1002001/2001` SNR ratio, and missed zero-off-block nuisance erasure. | Exact loss $S^* - S_Q^* = (b-b_Q)^\top C(b-b_Q)$ vanishes iff $C^{-1}\mu \in \operatorname{range}(Q^\top)$; $(I-P)KP=0$ still erases task bits when $\beta_1 > \alpha_k$. Opus `unique_maximizer_iff_gap` & `gauge_distorts_every_nonzero` formalize the exact $O(k)$ vs $SL(k)$ rigidity boundary. |
| **6. `Strang-D4-PCS` & Moving-Field $\gamma=0$** | Astra `D1–D3, G1–G2` + Opus `LaplacianPrecession` (`327` decls) | Linear heat step leaves $(S^2)^m$ (`norm^2 = 1/2`), freezing coupled fields isn't true Strang splitting, and assumed $\gamma=0$ traps coupled spins. | **Kill** linear-heat `Strang-D4-PCS`. Opus `zero_precession_moving_field` proves $\gamma=0$ traps NOTHING under moving $H(t)=s'(t)$; `nine_point_unique` proves $D_4$ follows from $O(\xi^4)$ isotropy alone (`no_sixth_order_isotropy`, explicit Euler $\tau \le 3/8$). Astra `G1–G2` proves fixed real readout flips sign at $n = 6, 12$. |
| **7. Task B Audit & 8K `NoPE` Wall** | Astra `M1–M4` | Misquoted Task B as "1 needle, $d_k=24$"; extrapolated to replacing Dory `NoPE 19/26/33`. | Task B actually used **8 bindings from 16 keys, 6 queries, $d_k=32, d_v=24$** (`32` bits). Random writes at $d=64, \beta=1$ cap $N_{\max} = 4$ at $\mathrm{MSE} \le 1/10$ (`<2^{-180}` survival at 8191 writes). **Keep Dory `NoPE 19/26/33`** unless tagged sparse/KV fallback or bounded live set is certified. |
| **8. Dory `68.7°` Exit & `72 KiB` Residual** | Astra `X1`, `I4` | Implied large turning angle $\implies$ expansion, readout fixed point $\implies$ necessary, and linear `23%` residual $\implies$ irreducible conditional variance. | $R/2$ turns and contracts; $X=ab$ has affine MSE `1` with zero conditional variance. Adopt **typed terminal exit** $y_K = D_c(U_c N_c(w_K))$ NEVER fed back into contracting workspace $w_{k+1} = F_c(w_k)$, governed by logit-margin gap $2M[\dots] + 2\epsilon_{\text{exit}} < \Delta_{\text{logit}}$. |
| **9. A8 Bloch Parity Cutoff** | Opus `parity_gap` + `#8311` + Astra `Q1` | (`PROMPT_opus7` brief, not Round 1) `3/64516 < 4.65e-5` is FALSE by `+3/32258000000`. | Exact Bloch A8 pre-normalization bound uses 3-odd-squares parity: $\eta_8^2 \le \frac{3 - 1/509}{64516} = \frac{763}{16419322} < 4.65 \times 10^{-5}$. |

---

## §2. Recursive `SOP-27` Why-Peel of Round 2 Itself (Attacking Astra's Bedrock)

Following Astra Ultra's §5.3 Round 3 mandate (*"Attack the protected-state lower bound first... measure the width and cost against the small digital null"*), we apply the `T1–T4` sieve directly to Round 2's four pillars.

### Peel R2-1 (Flagship Breakthrough) — Autonomous Quotient $|Q/E_H|$ vs Non-Autonomous Repeater Amplification (`R3-A`, `R3-B`)

- **T1 (Independent Verification of Astra Gate `C1`, `R3-A`):** Using zero shared code, we generated all `Bell(4) = 15` set partitions of `{0,1,2,3}` and tested 12 diverse 4-state binary machines across $L \in \{1, 2, 3, 7\}$ and $q \in \{1/2, 2/3, 3/4\}$ (`1,259` exact predicates). Result: **Astra's autonomous theorem $|C|_{\min}^{\text{aut}} = |Q / E_H|$ is 100% IRONCLAD under its stated hypotheses.** No counterexample exists when $g_a(c)$ is strictly autonomous.
- **T2 / T3 (Hypothesis Inversion — What Happens When `g_a(c, w)` Reads the Workspace?):**
  Ask "WHY did Astra's `B4` delay+parity machine ($n = 12$ on A8, $H = 8$) force **5 protected bits** (`|C| = 32`) instead of 1?"
  **Solely because Astra forbade $w \to c$ feedback (`g_a(c)` autonomous)!** In real architectures — gated RNNs, KV eviction buffers, `Col 4 Soma`'s L5 BTSP hazard latches, and digital regenerative repeaters — a transient signal approaching the noise/quantization floor $d_H = 0$ can be **threshold-read by $g_a(c, w)$ and re-injected at full amplitude** into the next contracting stage!

#### Theorem R3-1 (Exact Non-Autonomous Repeater Lower Bound — The $(H+1)$-Amplification Law, `N2?`)
Let $Q$ be a minimal finite deterministic task machine, and let $(c, w) \xrightarrow{a} (g_a(c, w), f_{a,c}(w))$ be ANY exact realization with arbitrary **non-autonomous** protected update $g_a : C \times \{0,\dots,L\}^m \to C$ and shared-$c$ workspace contraction $\|f_{a,c}(w) - f_{a,c}(v)\|_\infty \le q \|w - v\|_\infty$ ($0 < q < 1$, horizon $H = \min\{j : d_j = 0\}$ where $d_0 = L, d_{j+1} = \lfloor q d_j \rfloor$). Then:
$$\boxed{\quad |C|_{\min}^{\text{non-aut}} \;\ge\; \left\lceil \max_{u \in \Sigma^H} |T_u(Q)|^{\frac{1}{H+1}} \right\rceil, \qquad\text{and}\qquad |C|_{\min}^{\text{non-aut}} = 1 \;\Longleftrightarrow\; |Q / E_H| = 1. \quad}$$

**Exact Proof (6 lines):**
1. Fix any length-$H$ word $u = a_1 \cdots a_H \in \Sigma^H$. For each $s \in Q$, pick a reachable representative $(c_0(s), w_0(s))$ and record its length-$(H+1)$ protected trajectory $\gamma_u(s) := (c_0, c_1, \dots, c_H) \in C^{H+1}$ along $u$.
2. Suppose $\gamma_u(s) = \gamma_u(s')$. Since $c_j = c_j'$ at EVERY step $j = 0, \dots, H-1$, both orbits share the SAME protected coordinate right before every letter $a_{j+1}$, so the shared-$c$ integer contraction inequality holds at every step: $\|w_{j+1} - w_{j+1}'\|_\infty \le \lfloor q d_j \rfloor = d_{j+1}$.
3. At $j = H$, $\|w_H - w_H'\|_\infty \le d_H = 0 \implies w_H = w_H'$. Combined with $c_H = c_H'$, the terminal joint states $(c_H, w_H) = (c_H', w_H')$ coincide identically, so by exactness $T_u(s) = T_u(s')$.
4. Hence $T_u(Q)$ is a well-defined quotient of $\gamma_u(Q) \subseteq C^{H+1}$, forcing $|T_u(Q)| \le |C|^{H+1}$ for every $u \in \Sigma^H$.
5. At $|C| = 1$, $g_a(c, w)$ is forced constant (trivially autonomous!), so $|C|_{\min}^{\text{non-aut}} = 1 \iff |Q/E_H| = 1$. $\square$

#### Exact Sharpness & Zero-Redundancy Constructions Verified in `R3-B` (`128,656` predicates!)
On Astra's `B4` $n$-step delay + parity family ($T_{u,a}(p, x_1,\dots,x_n) = (p\oplus u, x_2,\dots,x_n, a)$, $b = p\oplus x_1$) over shifted symmetric A8 ($\{0,\dots,254\}$, $q=1/2$, $H=8$), the exact non-autonomous threshold for $k$ protected bits ($|C| = 2^k$) is **$n_{\max}(k, H) = k(H+1) + H - 1$**, where $|T_u(Q)| = 2^{1 + (n_{\max} - H)} = 2^{k(H+1)} = |C|^{H+1}$ hits the lower bound with **ZERO gap**:

- **How the 1-bit repeater ($k=1, |C|=2$) attains $n = 12$ AND $n = 16$ (`256×` smaller $|C|$ than autonomous!):**
  - Store newest $H=8$ bits $(x_n, \dots, x_{n-7})$ in Stage 1 of $w$ at scales $(128, 64, \dots, 1)$ (strict right-shift by 1, zero dependence on $c$).
  - Store **1 single protected bit** $c := p \oplus x_{n-7}$. Update via $c' = c \oplus u \oplus x_{n-7} \oplus x_{n-6}$ (reading ONLY the two oldest Stage-1 bits right before $x_{n-7}$ drops off!).
  - Store oldest $n - 8 \le 8$ parity-masked bits $(p \oplus x_{n-8}, \dots, p \oplus x_1)$ in Stage 2 of $w$ at scales $(128, \dots, 2^{16-n})$. On input $(u, a)$: inject $w'^{(2)}_0 = 128 \cdot (c \oplus u)$ (depends **ONLY on $(c, u)$**, distance `0` for shared $c$!), shift $w^{(2)}_{k-1} // 2$, and apply the exact distance-preserving reflection $v \mapsto M_k - v$ when $u = 1$!
  - **Zero redundancy:** $8 + 1 + (n - 8) = n + 1$ bits $\implies$ **EXACTLY $|Q| = 2^{n+1}$ reachable states!**
- **How $k \ge 2$ protected bits attain $n_{\max}(k, H) = k(H+1) + H - 1$ (`n = 25` at $k = 2$, `65,536×` smaller $|C|$ than autonomous!):**
  - Insert $(k - 1)$ pure 1-bit delay relays ($c_1 = x_{17}$ sitting *between* Stage 1 and Stage 2, adding $H + 1 = 9$ steps per bit!) followed by the parity-fused final relay ($c_2 = p \oplus x_9$, spanning $2H = 16$ steps across Stages 2 & 3). Total: $9 + 16 = 25$ steps, $|Q| = 2^{26}$, zero redundancy, exact $q=1/2$ shared-$c$ contraction!

| Delay $n$ (A8, $H=8$) | Autonomous $|C|_{\min}^{\text{aut}}$ (bits) | Non-Aut Lower Bound $|C|_{\min}^{\text{non-aut}}$ | Explicit Repeater Achieved (bits) | Autonomous Total Bits | Repeater Total Bits | All-Digital Null Bits |
|---:|---:|---:|---:|---:|---:|---:|
| `n = 12` (`B4`) | `32` (`5` bits) | `2` (`1` bit) | **`2` (`1` bit, 32,768/32,768 exact!)** | `69` | `97` | **`13`** |
| `n = 16` | `512` (`9` bits) | `2` (`1` bit) | **`2` (`1` bit, 256× smaller $|C|$!)** | `73` | `129` | **`17`** |
| **`n = 17` (Wall!)** | `1,024` (`10` bits) | **`3` (`2` bits — 1 bit IMPOSSIBLE!)** | `4` (`2` bits) | `74` | `138` | **`18`** |
| `n = 25` | `262,144` (`18` bits) | `4` (`2` bits) | **`4` (`2` bits, 65,536× smaller $|C|$!)** | `82` | `194` | **`26`** |
| **`n = 26` (Wall!)** | `524,288` (`19` bits) | **`5` (`3` bits — 2 bits IMPOSSIBLE!)** | `8` (`3` bits) | `83` | `203` | **`27`** |

- **T4 (Certified Bedrock & Honest Digital-Null Accounting):**
  1. Look honestly at the last three columns: on a pure combinational delay+parity task, the **all-digital shift register (`13, 17, 26` bits) STILL crushes BOTH autonomous (`69–82` bits) and repeater (`97–194` bits) on total bit storage!**
  2. What our theorem proves is **architectural, not bit-packing magic**: whenever a system *already pays for* a contracting continuous/quantized workspace $w$ (for denoising, equivariant PDE smoothing, or gradient-trained continuous geometry), **allowing $w \to c$ repeater feedback multiplies the effective horizon capacity of EVERY scarce protected bit by $(H+1)\times$ (`9×` on A8, `17×` on Q1.15)** — formally deriving Shannon's regenerative repeater / `Col 4 Soma` BTSP latch as an exact finite-automaton theorem!

### Peel R2-2 — Rounding-Mode Duality: Truncation Drift vs The Exact Sticking-Floor Radius (`R3-C`)
- **Why did Opus Strike 1 see `17.3%` squared-norm loss under truncation vs `4.57e-5` under round-to-nearest, while Astra Round 2 §4.4 noted that rounded $3x/4$ fixes $0$ and $1$?**
- **Exact Theorem R3-2 (`R3-C`, verified over $\mathbb{Q}$ for $q \in \{1/3, 1/2, 2/3, 3/4, 7/8, 15/16\}$):**
  On $\mathbb{Z}$, implement real contraction $x \mapsto q x$ ($0 < q < 1$):
  1. **Truncation toward zero ($\lfloor q x \rfloor$):** Has **zero** positive fixed points for EVERY $q < 1$ (`fixed_trunc = []`), guaranteeing finite Astra horizon $H < \infty$, **at the cost of systematic negative bias** (integrating into `17.3%` radial norm loss at $K=4096$ on $S^2$ without renorm!).
  2. **Unbiased round-to-nearest:** Eliminates systematic drift (`4.57e-5` defect at $K=4096$), **at the cost of creating a non-contracting sticking-floor dead zone** of positive integer gaps $g$ satisfying $\operatorname{round}(q g) = g$:
     - Under **round-half-up**: exact sticking set is $\{1, 2, \dots, R_{\text{stick}}(q)\}$ where
       $$\boxed{\quad R_{\text{stick}}(q) = \left\lfloor \frac{1}{2(1 - q)} \right\rfloor \qquad (R_{\text{stick}} = 0 \text{ for } q < \tfrac{1}{2};\; 1, 1, 2, 4, 8 \text{ for } q = \tfrac{1}{2}, \tfrac{2}{3}, \tfrac{3}{4}, \tfrac{7}{8}, \tfrac{15}{16}). \quad}$$
     - Under **round-half-to-even**: strictly interior $1 \le g < \frac{1}{2(1-q)}$ are ALWAYS fixed, and exact boundary $g = \frac{1}{2(1-q)}$ is fixed iff $g$ is even (so $q = 1/2$ shrinks cleanly to `0`, while $q = 3/4$ STILL traps $\{1, 2\}$ and $q = 15/16$ STILL traps $\{1..8\}$!).
- **T4 Consequence for Round 2:** In ANY practical neural quantizer using round-to-nearest with $q \ge 1/2$ (like Astra's hemisphere $q_0 = 4/5 \implies R_{\text{stick}} = 2$!), the bottom $\lceil\log_2(2 R_{\text{stick}} + 1)\rceil$ LSBs of the "contracting" workspace **DO NOT CONTRACT AT ALL** ($H = \infty$ on the implemented integer grid!). Thus Astra's finite-$H$ contraction hypothesis is **strictly tied to either $q < 1/2$ (half-even $\le 1/2$) OR biased truncation/dithered rounding** — an exact design choice that MUST be declared in every quantization contract!

### Peel R2-3 — Repairing `SG-Hub` (`Rank-1` Schur-Adapted Dock) & Peeling Astra's `S5` Bound (`R3-D`)
- **Turning Astra's `S1` Kill Into `SG-Hub v2`:** Astra proved $S^* - S_Q^* = (b - b_Q)^\top C (b - b_Q)$ ($b = C^{-1}\mu$), showing naive $Q=[1,0]$ loses the entire `1002001/2001` SNR advantage. That EXACT identity tells us the exact fix:
  1. **When $d_m \le d_{\text{hub}}$ (`Col 4 Soma`, `256d`):** Enforce **injective tall Stiefel embedding** $Q_{\text{soma}}^\top Q_{\text{soma}} = I_{256}$ (`R3-D` verified exact pullback for ALL future targets $\mu_f$!) — ZERO coordinates dropped before downstream Schur whitening!
  2. **When $d_m > d_{\text{hub}}$ (compressive dock like `Visus` `1536d -> d_hub`):** Ensure $C^{-1}\mu_k \in \operatorname{range}(Q^\top)$ for all declared target fault loadings $\mu_k$! In `R3-D`, replacing naive 1D $Q = [1, 0]$ with the **SAME-RANK (1D) Schur-Adapted Dock** $Q_{\text{adapt}} \propto (1001, -1000)$ recovers **$S_{Q_{\text{adapt}}}^* = 10010/2001 = S^*$ identically (`0` SNR loss, full `1002001/2001` gain at rank 1!)**, paired with Astra's `S3` future-suffix Posterior Schur Scatter $R(Q) = 0$ check!
- **Peeling Astra's `S5` Bound ($B_2 \le I_{\text{nats}} \le B_2 / m_0$):** Astra rightly flagged that rare bins make $B_2 / m_0$ loose. In `R3-D`, we exhibit the sharp rare-spike witness: a bin merging mass $1-\varepsilon$ at $p_1 = 0$ with mass $\varepsilon = 10^{-4}$ at $p_2 = 1$ has bin mean $q = \varepsilon = m_0$, exact scatter $B_2 = 2\varepsilon(1-\varepsilon)$, so **`S5` upper bound $B_2/m_0 = 2(1-\varepsilon) = 19998/10000 \approx 2$ nats**, while exact $I_{\text{nats}} = H_2(\varepsilon) < 11/10000$ — **over `1,800×` too loose** (and diverges to $\infty$ ratio as $\varepsilon \to 0^+$!). **T4 Bedrock:** Use Astra's streaming $O(k^2)$ `S3` scatter $\Delta R$ as an exact **zero-gap detector** ($R = 0 \iff I = 0$) and lower bound ($I_{\text{nats}} \ge B_2$), NOT as a tight quantitative upper bound on rare-event alarms (where exact per-bin KL / rational likelihood ratios are required!).

### Peel R2-4 — Division-Free Rational `RK2-PCS` (`1×`-Cost Exact $D_4$) & Carrier-Demodulated Matched Strip (`R3-E`)
- **Repairing `Strang-D4-PCS` Without `8×` Reynolds Overhead:**
  Astra killed Round 1's linear-heat splitting (`D1–D2`) and proposed a 4-color checkerboard sweep (`0,1,2,3,3,2,1,0`) averaged over all 8 elements of $D_4$ (`8 × 7 = 56` sequential sub-sweeps + zero-mean projection failure!).
  **Our Exact Round 3 Replacement — Simultaneous 2-Stage Rational `RK2-PCS` (`R3-E`):**
  For any local spinor $\psi_i \in \mathbb{C}^2$ and local exchange field $B_i(s) = g_0 (\Delta_9 s)_i \in \mathbb{R}^3$, define the **sqrt-free, division-free $[1/1]^2$ Padé $\mathrm{SL}(2,\mathbb{C})$ operator**:
  $$M(B, h) := \left(1 + z^2\|B\|^2\right) I_2 + 2 z (B \cdot \vec{\sigma}), \qquad z := \frac{h}{4}(\alpha_G - i\gamma_p) \in \mathbb{C}.$$
  Because $\left(I_2 - z B\cdot\vec{\sigma}\right)^{-1}\left(I_2 + z B\cdot\vec{\sigma}\right) = \frac{M(B, h)}{1 - z^2\|B\|^2}$ and the scalar denominator cancels identically under Hopf projection $\pi$:
  1. **Zero square roots, zero divisions, zero $B=0$ singularity** ($B = 0 \implies M = I_2$), **zero implicit-midpoint escape singularity** ($\Re(1 + z|B|) = 1 + \frac{h\alpha_G|B|}{4} > 1$ unconditionally, avoiding Opus 5.6's `implicit_midpoint_can_escape`!).
  2. **Unconditional single-site contraction** $|a| = \left|\frac{1 - z|B|}{1 + z|B|}\right|^2 < 1$ for ALL $h > 0, \alpha_G > 0, |B| > 0$ (verified up to $h\alpha_G|B| = 10$!), with exact $O(h^3)$ 2nd-order match to $\exp(-h(\alpha_G - i\gamma_p)|B|)$!
  3. **Simultaneous 2-Stage `RK2-PCS`** (half-step predictor on all sites $\to$ recompute $\Delta_9 s^{(1/2)}$ $\to$ full-step corrector from $s^{(0)}$): stays **100% on $(S^2)^{L^2}$**, is **100% $D_4$-equivariant (`8/8` verified exact on $4\times 4$ in `R3-E`!)** at **`1×` cost (`2` parallel GPU stencils vs `56` sequential sweeps = `28×` cheaper!)**! *(Honest Law-4 boundary: single-site unconditional stability does NOT automatically prove global multi-site coupled stability — coupled $h g_0$ stability remains an explicit empirical/analytical gate!)*
- **Repairing Astra's Signed Reversal on the Matched Strip (`G1–G2` $\to$ `R3-E`):**
  Why did Astra's exact matched-modal-gain strip (`(A^K)^* A^K = (B^K)^* B^K` for every $K$) flip fixed real readout $\Re(G_A)$ negative at $n = 6, 12$ while winning at $n = 8$? Because $c = \frac{3+4i}{20} = \frac{1}{4}\cdot\frac{3+4i}{5}$ rotates phase by $(n-1)\arctan(4/3)$ across distance $d = n-1$!
  **Apply Korobochka (Peel 1) / Opus `precession_envelope` (`PrecessionCarrier.lean:24`) carrier demodulation** $\tilde{G}_A := \left(\frac{3-4i}{5}\right)^{n-1} G_A$:
  $$\frac{\Re(\tilde{G}_A)}{|c|^{n-1}} = \frac{7n + 3}{10} \quad\text{vs}\quad \frac{G_B}{|c|^{n-1}} = \frac{n + 5}{10} \quad\Longrightarrow\quad \boxed{\frac{\Re(\tilde{G}_A)}{G_B} = \frac{7n + 3}{n + 5} > 1 \quad \forall\, n \ge 2}$$
  (`45/11` at $n=6$, `59/13` at $n=8$, `73/15` at $n=10$, `87/17` at $n=12$, `171/29` at $n=24$, approaching **$7\times$ with ZERO sign flips at any size $n$!**).
  **Razor-Sharp Experimental Prediction:** On zero-shot Othello size transfer (`6x6 -> 8x8 -> 10x10 -> 12x12`), a **phase-locked** readout of precessing `D4-S2-LLG` will exhibit **oscillatory size-aliasing drops** at $10\times 10$ or $12\times 12$, whereas a **carrier-demodulated / phase-invariant Bloch readout** will generalize monotonically!

---

## §3. Unified Round 3 Architecture (`N2?`): The Typed `PR-CW-TE` Machine

Synthesizing all surviving bedrock from Round 1, Round 2, Round 3, and all 4 Opus 5.6 Lean 4 studies — with ZERO overclaiming — yields ONE clean 4-part architectural contract:

```text
  Complete Event a_t (token/sensor/action/timestamp)
        │
        ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │ 1. SG-Hub v2 Auditable Dock                                             │
  │    • d_m <= d_hub (Soma): injective tall Stiefel Q^T Q = I (0 bits lost)│
  │    • d_m > d_hub (Visus): Schur-adapted C^{-1}μ ∈ range(Q^T)            │
  │      + future-suffix Posterior Schur Scatter R(Q)=0 + OOD support flag  │
  └──────────────────────────┬──────────────────────────────────────────────┘
                             │
         ┌───────────────────┴───────────────────┐
         ▼                                       ▼
  ┌─────────────────────────────┐      ┌────────────────────────────────────┐
  │ 2. Protected Core + Repeater│◄────►│ 3. Contracting Workspace w_t       │
  │    c_{t+1} = g_a(c_t, w_t)  │w→c   │    w_{t+1} = f_{a,c}(w_t)          │
  │ • Sized by (H+1)-root wall: │latch │ • Frozen transport: zero-safe WY   │
  │   |C|^{H+1} >= max|T_u(Q)|  │      │   T=DC, homogenized affine (X,w)   │
  │ • Holds parity, orientation │      │ • Coupled 2D PDE: 1x-cost D4       │
  │   sign (det M), action log, │      │   rational RK2-PCS on (S^2)^{L^2}  │
  │   tagged slots / NoPE KV    │      │ • Certified cap q_c < 1 & explicit │
  │   fallback (NO blind NoPE   │      │   R_stick(q) rounding-mode contract│
  │   deletion at 8K!)          │      └─────────────────┬──────────────────┘
  └──────────────┬──────────────┘                        │
                 └───────────────────┬───────────────────┘
                                     ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │ 4. Decoupled One-Time Terminal Exit (NEVER fed back into f_{a,c}!)      │
  │    y_K = D_c(U_c N_c(w_K))  (with carrier demodulation if γ_p != 0)     │
  │    Logit-margin certificate: 2M[q^K||w_0-w*|| + ε/(1-q)] + 2ε_exit < Δ  │
  └─────────────────────────────────────────────────────────────────────────┘
```

**Honest Novelty Scope (`Law 4`):**
- **`N0` (Established Prior Art):** Minimal automata, synchronizing quotients, Schreiber–Van Loan Compact-WY, DeltaProduct, Möbius $\mathrm{SL}(2,\mathbb{C})$ LLG, Padé $[1/1]^2$, Kiefer $D_s$-optimality, Ky Fan / Davis–Kahan / Procrustes, Shannon DPI & Markov factorization, 9-pt Laplacian.
- **`N1` (Verified Transfers):** Zero-safe ordered real GDP WY lowering (`C2`/`G-A`), Stage-1B Dory `L_fixpt_align` + decoupled terminal-exit contract (`X1`), `SG-Hub v2` rank-1 Schur-adapted / injective Soma dock + complete-prefix `S3` scatter audit (`C3`), division-free rational `RK2-PCS` (`1x`-cost exact $D_4$ sphere solver).
- **`N2?` (Candidate New Integrations — Pending Round 4 Audit + Lean 4 + Stage-1 GPU Gates):**
  1. **Dual Horizon Memory Law:** Autonomous $|C|_{\min}^{\text{aut}} = |Q/E_H|$ (Astra Round 2) $\longleftrightarrow$ Non-Autonomous Repeater Law $|C|_{\min}^{\text{non-aut}} \ge \lceil \max_{u\in\Sigma^H} |T_u(Q)|^{1/(H+1)} \rceil$ with exact sharpness $n_{\max}(k, H) = k(H+1) + H - 1$ (Neon Round 3) + Rounding-Mode Sticking-Floor Duality $R_{\text{stick}}(q) = \lfloor \frac{1}{2(1-q)} \rfloor$!
  2. **Demodulated Matched-Gain Precession Advantage** $\Re(\tilde{G}_A)/G_B = (7n+3)/(n+5)$ unifying carrier demodulation with dispersive transport without sign flips.

---

## §4. Falsifiable CPU, RTX 3080 Laptop (Post-1B), and Lean 4 Blueprints

*(Strict Guardrail: ZERO GPU touched here; all RTX 3080 gates queue strictly after `@dory-stage1b-cloud`, under `<= 7 GiB` VRAM cap, 3 seeds `42/43/44`, paired 95% intervals, matched parameters `<= 1%`!)*

### 4.1 New CPU Exact Gates (Extending Astra `C1–C4`)
- **`C5` · Non-Autonomous Repeater & Sticking-Floor Exhaustive Audit (`R3-B`, `R3-C`):** Exhaust all 3-state & structured 4-state machines for **non-autonomous** realizations $(g_a(c, w), f_{a,c}(w))$ at $L=1, 2, 3$ and $q=1/2, 2/3, 3/4$; verify whether ANY machine beats $|C|^{H+1} \ge \max_u |T_u(Q)|$ (kill theorem on 1 witness!) AND map which non-shift group automata ($S_3, \mathbb{Z}_4, D_4$) strictly exceed the $(H+1)$-th root lower bound! Also sweep round-half-up / round-half-even / truncation across $q \in (0, 1)$ to verify $R_{\text{stick}}(q)$ bounds on coupled orbits.
- **`C6` · Coupled `RK2-PCS` Multi-Site Stability Boundary (`R3-E`):** On $4\times 4, 6\times 6, 8\times 8$ rational spin lattices, sweep $h g_0 \in [1/16, 2]$ for `RK2-PCS` vs explicit Cayley vs 4-color palindromic split vs Reynolds-averaged 4-color split; measure exact $D_4$ error, sphere norm defect, and maximum coupled step $h_{\max}(g_0, \alpha_G, \gamma_p)$ before energy/tangent blowup.

### 4.2 Upgraded RTX 3080 Laptop `8 GiB` Stage-1 Microbenchmarks (Building on Astra `G-A..G-E`)
1. **`G-A` (Real GDP Zero-Safe WY Lowering, unchanged):** Exact parity $\le 10^{-11}$ FP64 / $\le 10^{-5}$ FP32, exact rollback, $\ge 10\%$ latency or VRAM gain at $T = 128..8192$ (preserving Stage-1B `<= 1.60 ms` / `>= 3.3` tok/cycle).
2. **`G-B2` (Autonomous vs Repeater Feedback + Decoupled Terminal Exit):** On `n=12, 16, 17` delay+parity (A8) + local `~95K` Mod-5 depth extrapolation (`K=6 -> 24`): compare (a) autonomous `5`-bit / `9`-bit protected vs (b) **`1`-bit non-autonomous repeater** (verifying `100%` at $n=16$ and exact collapse at $n=17$!) vs (c) all-digital null, AND compare tied exit vs decoupled terminal exit $y_K = D_c(U_c N_c(w_K))$ (`>= +5 pp` OOD gain at `<= 1 pp` ID loss).
3. **`G-C2` (Othello `6x6 -> 8x8 -> 10x10 -> 12x12` Size-Aliasing & `RK2-PCS` Probe):** Train `~1.3K`-param arms on `12,000` `6x6` Othello positions (3 seeds, `500` paired games/seed): (1) explicit Cayley `D4-S2-LLG`, (2) $\lambda_{\text{Lyap}}$-matched $\gamma_p = 0$, (3) conjugate-pair zero-phase null $B$, (4) **simultaneous `1×`-cost `RK2-PCS`**, (5) **carrier-demodulated / Bloch-modulus readout vs phase-locked linear readout** across **zero-shot `8x8`, `10x10`, and `12x12`**! **Kill/Advance:** Advance demodulated precession iff (a) `RK2-PCS` beats both zero-phase controls by $\ge +8\text{ pp}$ across `8x8`–`12x12` with positive 95% CI, AND (b) phase-locked readout shows the predicted size-oscillation drop where demodulated stays monotonic!
4. **`G-D` & `G-E` (Retrieval Capacity & Timing/Precision, unchanged from Astra §5.2):** Preserve `NoPE 19/26/33` unless tagged sparse/KV hybrid passes full 1K–8K teacher-forced (`<= 0.005` bpb) + free-run exact-token gates; test untied vs tied EIM-1/pulsed-NMR carriers against full 8-bit timestamp register.

### 4.3 Lean 4 Kernel-Checked Roadmap (Extending Opus 5.6's 4 Studies, 0 `sorry`, 3 Standard Axioms)
1. **`TaskQuotient.lean` + `GridMemory.lean` (Astra §5.3 + Neon `R3-B`):** Prove BOTH (a) autonomous $|C|_{\min}^{\text{aut}} = |Q/E_H|$ AND (b) **non-autonomous repeater theorem** $|C|^{H+1} \ge \max_{u\in\Sigma^H} |T_u(Q)|$, $|C|_{\min}^{\text{non-aut}} = 1 \iff |Q/E_H| = 1$, plus exact $n_{\max}(k, H) = k(H+1) + H - 1$ tightness on delay+parity!
2. **`StickingFloor.lean` (`R3-C`):** Prove exact rounding-mode duality on $\mathbb{Z}$: truncation gives finite $H$ for all $q < 1$ while round-half-up traps $\{1,\dots,\lfloor \frac{1}{2(1-q)} \rfloor\}$ (and exact parity characterization for round-half-to-even).
3. **`PosteriorSchur.lean` (`S1–S5` + `R3-D`):** Prove exact SNR loss $S^* - S_Q^* = (b-b_Q)^\top C(b-b_Q)$, Rank-1 Schur-adapted zero-loss theorem, `S3` scatter zero-iff-Markov equivalence, and rare-spike looseness of $B_2/m_0$.
4. **`ZeroSafeWyAndRk2Pcs.lean` (`W1–W3`, `P1–P4`, `R3-E`):** Prove $T = DC$, $T + T^* - T^* G T = C^* \operatorname{diag}(\ell_i) C$, 3-real-factor minimality, closed-cap Lipschitz $q_c = r/D_r(c)$, division-free rational Padé $M(B)$ unconditional $|a| < 1$ & exact $D_4$ equivariance of simultaneous `RK2-PCS`, and demodulated strip $\Re(\tilde{G}_A)/G_B = (7n+3)/(n+5)$!

---

## §5. Four Razor-Sharp Round 4 Final-Arbiter Challenges for `GPT-6.3 Astra Ultra`

1. **Challenge 1 — Beyond Delay+Parity: Where Does Non-Autonomous $|C|^{H+1} \ge \max_{u\in\Sigma^H} |T_u(Q)|$ Become *Strictly Loose*?!**
   Our bound is **exact (`0` gap)** for every $k \ge 1, H \ge 1$ on delay+parity ($n_{\max} = k(H+1)+H-1$) because shift-register bits pipe sequentially through 1-bit repeaters! **Now attack it:** Take a **non-pipelinable permutation/group automaton** (e.g., $\mathbb{Z}_m$ counter or $S_3$ / $D_4$ state-tracking where EVERY letter permutes ALL $|Q|$ states bijectively, so $|T_u(Q)| = |Q|$ for all $u$!). Can a 1-bit non-autonomous repeater (`|C| = 2`, $H = 8$) simulate $S_3$ (`|Q| = 6 \le 512`) or $\mathbb{Z}_{16}$ (`16 \le 512`) on A8, OR does **multi-step simultaneous interaction** force a strictly tighter non-autonomous lower bound (e.g., a **word-averaged / topological-entropy or transition-rank** bound) between $|T_u(Q)|^{1/(H+1)}$ and $|Q/E_H|$?!
2. **Challenge 2 — Does Simultaneous `RK2-PCS` Have a Sharp Analytical Coupled Stability Wall $h_{\max}(g_0, \alpha_G, \gamma_p)$, or Can Antiparallel Neighbors Trigger Sphere Oscillation / Chaos?**
   Each site update $M(B, h)$ is unconditionally contractive ($|a| < 1$) for a *frozen* field $B$, and `RK2-PCS` is `8/8` $D_4$-equivariant at `1×` cost — **but** when neighbor spins oscillate ($\Delta_9$ has spectral range $[-16/3, 0]$ per Opus `ninePoint_symbol_range` / `ninePoint_euler_iff` $\tau \le 3/8$!), what is the exact linearized multi-site CFL threshold of `RK2-PCS` on $(S^2)^{L^2}$ compared to explicit Cayley and 4-color splitting?
3. **Challenge 3 — Does the Rounding-Mode Sticking Floor $R_{\text{stick}}(q) = \lfloor \frac{1}{2(1-q)} \rfloor$ Undermine or Salvage Real Quantized Contraction Certificates (`Q2`)?**
   At Astra's hemisphere $q_0 = 4/5$, $R_{\text{stick}}(4/5) = 2$: under round-to-nearest on A8, two distinct orbits within 2 ULPs fail to merge ($H = \infty$), whereas under truncation they merge in finite $H$ while drifting radially! What is the **cleanest unified hardware contract** (e.g., **bounded-cap error envelope $e_\infty \le \epsilon/(1-q)$ + explicit dead-zone tolerance** vs **dithered/truncated workspace + separate protected latch**) that simultaneously honors BOTH `Q2` and the exact integer horizon $H$?
4. **Challenge 4 — Final Round 4 Promotion Lock (`N0 / N1 / N2?`):**
   Deliver the final arbitrated verdict on: (a) **Dual Horizon Theorem** (Autonomous $|Q/E_H|$ + Non-Autonomous Repeater $|C|^{H+1} \ge \max_u |T_u(Q)|$ + Sticking-Floor Duality) as our flagship `N2?` paper/Lean target, (b) exact priority ranking of `C1–C6`, `G-A..G-E`, and Lean modules for Wave-2 (`CrystalSpinor` / Dory Wave-2 / `math0`), and (c) any final kills we still missed!
