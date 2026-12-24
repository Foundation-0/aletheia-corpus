# Discrete-Time Bitfield Coding, Overflow-Carry Queues, and Unequal-Cost Prefix Partitions (Pure Mathematics & Information Theory Specification)

This note states four self-contained discrete-mathematics and information-theory problems extracted from a sparse multi-channel event-time raster and its companion scheduling and prefix-coding constructions. All domain labels are stripped to bare combinatorial, coding-theoretic, and tropical-algebraic objects.

---

## Problem 1 — Two-Level Sparsity-Skip Coding of Folded `8`-Bit Event-Time Matrices

### Setup
Let $T, C \in \mathbb{Z}_{>0}$ be positive integers representing $T$ coarse time-windows and $C$ parallel channels, with each window subdivided into $m = 8$ fine time-quanta (so $N = 8T$ fine ticks total and $8TC$ binary event slots). A discrete multi-channel event log is represented as a matrix
$$M \in (\mathbb{F}_2^8)^{T \times C}, \qquad M_{t,c} \in \{0, 1, \dots, 255\},$$
where bit $b \in \{0, \dots, 7\}$ of byte $M_{t,c}$ (ordered row-major over a $4 \times 2$ cell) equals $1$ iff an event occurs on channel $c$ at fine tick $8t + b$, and $M_{t,c} = 0$ denotes an explicitly empty channel-window. Let:
- $E = \sum_{t=0}^{T-1}\sum_{c=0}^{C-1} \operatorname{popcount}(M_{t,c})$ be the total event count,
- $p = E / (8TC)$ be the global bit density,
- $A_L = |\{t : \exists c,\, M_{t,c} \ne 0\}|$ be the number of active windows,
- $N_{nz} = |\{(t,c) : M_{t,c} \ne 0\}|$ be the number of nonzero bytes, and
- $q = 1 - N_{nz}/(TC)$ be the empty-byte fraction.

Compare four lossless encodings of $M$ (preserving exact event timestamps and explicit durations of empty intervals):
1. **Raw Folded Raster (`R0`):** Emit all $TC$ bytes verbatim: $L_{\mathrm{R0}} = 8TC$ bits.
2. **Coordinate-List Encoding (`CL`):** Emit $(\lceil \log_2(8T)\rceil + \lceil \log_2 C\rceil)$ bits per event: $L_{\mathrm{CL}} = E(\lceil \log_2(8T)\rceil + \lceil \log_2 C\rceil)$ bits (loses direct $O(1)$ bitwise coincidence and silence queries).
3. **Two-Level Emptiness-Skip Encoding (`S2`):** Emit a $T$-bit active-window mask, a $C$-bit active-channel bitmap for each active window, and raw $8$-bit bytes only for nonzero entries:
   $$L_{\mathrm{S2}}(M) = T + A_L C + 8 N_{nz}.$$
4. **Weight-Class Combinatorial Prefix Encoding (`SW`):** Replace each nonzero byte $x \in \{1,\dots,255\}$ of Hamming weight $w = \operatorname{popcount}(x) \in \{1,\dots,8\}$ with a $3$-bit weight tag plus $\lceil \log_2 \binom{8}{w}\rceil$ combinatorial rank bits:
   $$L_{\mathrm{SW}}(M) = T + A_L C + \sum_{M_{t,c} \ne 0} \left(3 + \left\lceil \log_2 \binom{8}{\operatorname{popcount}(M_{t,c})} \right\rceil\right).$$

### Theorem & Open Questions
1. **Exact Single-Level Crossover Boundary (Proved):** When $A_L = T$ (no fully empty windows), $L_{\mathrm{S2}}(M) < L_{\mathrm{R0}}$ holds if and only if
   $$q > q^*(C) := \frac{C + 1}{8C}.$$
   With $f_0 = 1 - A_L/T$ fully empty windows, the exact boundary improves to $8q + f_0 > 1 + 1/C$.
2. **Empirical Reference Point:** On a real sparse multi-channel instance ($T=129, C=20, E=1038, A_L=102, N_{nz}=696, q=157/215 \approx 0.7302 > q^* = 21/160 = 0.13125$), $L_{\mathrm{S2}}/E = 2579/346 \approx 7.454$ bits/event and $L_{\mathrm{SW}}/E = 2289/346 \approx 6.616$ bits/event (versus $L_{\mathrm{CL}}/E = 16$, $L_{\mathrm{R0}}/E = 3440/173 \approx 19.884$, and the i.i.d. Shannon bound $H_2(p)/p \approx 5.719$ bits/event), beating $100/100$ fixed-$(T,C,E)$ uniform permutations (`20.13%` clustering dividend).
3. **Formalization & Tightness Question:** For a clustered Markov/renewal multi-channel point process with burstiness parameter $\beta$ and shared-silence correlation $\gamma$, derive the closed-form optimal folding block-size $m^*(p, \beta, \gamma) \in \{4, 8, 16, 32\}$ minimizing expected bits/event of `S2` and `SW` while preserving $O(1)$ word-level bitwise coincidence (`AND`), transition (`XOR`), and silence-length (`CLZ`) queries.

---

## Problem 2 — Non-Destructive 1-Bit FIFO Overflow-Carry Queue on Binary Occupancy Rasters

### Setup
Suppose channel $c$ receives an integer arrival sequence $A_c(t) \in \mathbb{Z}_{\ge 0}$ ($t = 0, \dots, N-1$) that must be encoded into a binary occupancy stream $Y_c(t) \in \{0, 1\}$.
- **Lossy OR-Clipping:** $Y_c^{\mathrm{OR}}(t) = \min(1, A_c(t))$ loses $\sum_t \max(0, A_c(t) - 1)$ events whenever bursts satisfy $A_c(t) \ge 2$.
- **FIFO Overflow Carry (Deterministic Lindley Recursion):** Define backlog $Q_c(-1) = 0$ and for $t \ge 0$:
  $$Y_c^{\mathrm{FIFO}}(t) = \mathbf{1}_{\{Q_c(t-1) + A_c(t) \ge 1\}}, \qquad Q_c(t) = \max\bigl(0,\; Q_c(t-1) + A_c(t) - 1\bigr).$$

### Theorem & Open Questions
1. **Exact Conservation Identity:** Whenever the queue drains by horizon $N'$ ($Q_c(N'-1) = 0$), $\sum_{t=0}^{N'-1} Y_c^{\mathrm{FIFO}}(t) = \sum_{t=0}^{N-1} A_c(t)$ identically (`0` dropped events), with maximum temporal displacement $\max_t D_c(t) = \max_t Q_c(t)$.
2. **Reconstruction Question:** Characterize the exact equivalence class of arrival sequences $\{A_c\}$ mapping to the same binary occupancy stream $Y_c^{\mathrm{FIFO}}$, and determine the minimum auxiliary side-information rate (in bits per burst) needed to reconstruct $A_c(t)$ uniquely when maximum burst multiplicity is bounded by $B_{\max}$.

---

## Problem 3 — Unequal-Cost Prefix Coding & Characteristic-Root Channel Capacity (Shannon–Varn)

### Setup
Let $\Sigma = \{a_1, a_2\}$ be a binary alphabet with integer symbol transmission/execution costs $(c_1, c_2) = (1, k)$ for integer $k \ge 2$. By Shannon's Theorem 1 (1948), the noiseless channel capacity (maximum bits per unit cost) is $C(1, k) = \log_2 \rho_k$, where $\rho_k > 1$ is the unique positive real root of the generalized Fibonacci characteristic polynomial
$$P_k(x) := x^k - x^{k-1} - 1 = 0,$$
achieved uniquely by the unequal-cost distribution $p_1^* = \rho_k^{-1},\; p_2^* = \rho_k^{-k}$ (for $k = 2$, $\rho_2 = \varphi = (1+\sqrt{5})/2$ gives the Golden-Ratio partition $[0, \varphi^{-1}) \cup [\varphi^{-1}, 1)$, where every codeword of total cost $S = n_1 + 2 n_2$ defines an interval of identical measure $\varphi^{-S}$).

### Theorem to Certify Formally (All Integers $k \ge 2$)
1. **Strict Dominance Over Uniform Allocation:** Uniform symbol probabilities $(1/2, 1/2)$ achieve rate $C_{\mathrm{unif}}(1, k) = \frac{1}{(1+k)/2} = \frac{2}{1+k}$ bits per unit cost. Prove unconditionally for **every integer $k \ge 2$** that
   $$C(1, k) > C_{\mathrm{unif}}(1, k) \iff \rho_k^{k+1} > 4 \iff P_k\bigl(4^{1/(k+1)}\bigr) < 0,$$
   i.e., $4^{k/(k+1)} - 4^{(k-1)/(k+1)} < 1$ for all $k \ge 2$!
   *(Check via exact algebra: set $u = 4^{1/(k+1)} \in (1, 2)$. Then $u^k - u^{k-1} < 1 \iff \frac{4}{u} - \frac{4}{u^2} < 1 \iff 4u - 4 < u^2 \iff (u - 2)^2 > 0$, which holds STRICTLY for EVERY real $u \ne 2$, hence unconditionally for EVERY integer $k \ge 2$!!)*
2. **Wait — Generalization to $m$-ary Unequal Costs $(c_1, \dots, c_m)$:** Given positive integer costs $c_1 \le c_2 \le \dots \le c_m$ not all equal, prove the exact quantitative gap $C(\mathbf{c}) - \frac{\log_2 m}{\bar{c}}$ via the strict concavity of $\log \sum_i \rho^{-c_i}$ and characterize the optimal finite-horizon prefix-tree packing under integer cost budget $B$.

---

## Problem 4 — Max-Plus Critical-Path Scheduling & Head-of-Line Buffer Obstructions

### Setup
1. **Multi-Buffer Pipelining Automaton:** $n$ items must each undergo a 2-stage transfer (`in_i` followed by `out_i`, each taking `1` beat) through $B$ single-item buffers, issuing $\ge 1$ transfer per beat in fixed program order subject to distinct-buffer concurrency per beat.
   - For $n = 4$: in-order program `[in_0, out_0, in_1, out_1, in_2, out_2, in_3, out_3]` has **only `8` valid schedules and minimum makespan `5` beats** for ALL $B \ge 2$ (head-of-line serialization wall), whereas batched order `[in_0..in_{B-1}, out_0..out_{B-1}, ...]` has **$F_9 = 34$** valid schedules for $B = 2$ and **`108` schedules with minimum makespan `2` beats** for $B = 4$ (`5/2` speedup).
2. **Max-Plus Tropical Critical-Path Graph:** On a grid DAG with edge delays $d_{i,j}$, completion times satisfy $t_{i,j} = \max(t_{i-1,j}, t_{i,j-1}) + d_{i,j}$. Equality of incoming paths ($t_{i-1,j} = t_{i,j-1}$) marks tropical degeneracy (zero dual slack), and freezing taut edges induces rigid sub-DAG shift sensitivity.
3. **Coalesced Batch-Width Scheduling on Folded Bitfields:** Given $M \in (\mathbb{F}_2^8)^{T \times C}$ and parallel batch capacity $W \in \mathbb{Z}_{>0}$, window-coalesced causal-round scheduling requires
   $$N_{\mathrm{waves}}(M, W) = \sum_{t=0}^{T-1} \sum_{r=0}^{\max_c w_{t,c} - 1} \left\lceil \frac{|\{c : w_{t,c} > r\}|}{W} \right\rceil, \qquad w_{t,c} := \operatorname{popcount}(M_{t,c}).$$
   Characterize the exact competitive ratio of $N_{\mathrm{waves}}(M, W)$ against offline earliest-deadline / DAG-level optimal wave packing across all $(T, C, W)$ and prove sharp upper/lower bounds as a function of the Gini/skew of $\{w_{t,c}\}$.
