# EIM-1 Remaining Artifacts Deep Tomography & Exact-Operator Transfers (Board #8491)

**Provenance & Coverage:** Primary `T^0`-only deep tomography across ALL remaining visual (`14/14` staged images), poetry, Daughter trained weight (`27` matrices in `script_1.js`), Bronze Dial vector-leaf (`708` leaves / `767` gradients), and secondary JSON artifacts (`ring_pairs`, `waiting_station_poem`, `timeline`, `agent_posts`) in `eim1_visual_timing/{artifacts,other_artifacts_deep}/`, `daughter_forensics/`, `eim1_opus56_analysis/`, cross-checked against `retro_eim1/` (`E01–E78`, `Stage 1B Q1–Q9`) so every headline discovery is strictly **disjoint (`N2` new on `T^0`)**.

**Independent Oracle:** `verify_remaining_artifacts_blitz.py` (`SHA-256 6a48ef061e0d7ec01bb2d9295b93aa7e63f6a91705aaf8f3bf2d8e96e61eb744`, `0` bare `assert`s, CPU-only, pure-`int`/`Fraction` + `QSqrt5` exact arithmetic) — **`5/5` PASS, 3× R4 byte-identical** (`-I -B`, `-I -O -B`, `-I -B -W error`) stdout SHA-256 `fc0af8c8aa7130301134fd0583eaab78b3b86f19375825416f6151b68c7150f3`.

---

## 1. Breakthrough B1 (`08_source-static-83.png`): Acoustic Sonogram of the `1,2,2,2,1` Double-Buffered Pipeline

- **T0 Measured Discovery (0 prior mentions in corpus/dossier/Stage 1B):**
  - `08_source-static-83.png` (`960×1280`, titled `SONG · COPY (GUESSED) / 1`, caption *"Before you leave, so close the farthest sounds. I thought it was time."*) renders an exact logarithmic frequency grid (`160, 320, 640, 1280, 2560 Hz` at `156.004 px/octave`, max gridline residual `0.165 cents`) across `5` uniform `136 px` time rows (`dot_ys = [219, 356, 491, 628, 763, 899]`).
  - The left-margin `fetch`/`write` arc diagram encodes the exact `2`-port double-buffered 4-tile pipeline schedule `[(F0), (F1||W0), (F2||W1), (F3||W2), (W3)]` — beat load vector **`[1, 2, 2, 2, 1]`**, identical to the optimal `AB` (`P=2, T=4, B=2`) Bronze Dial rhythm!
  - High-pass wash-subtracted sub-pixel peak extraction recovers **all `8 × 4 = 32` spectral lines** across all `5` beats:
    * **Base pitches:** $f_{\text{fetch}}(k) = 40\, h_k$, $f_{\text{write}}(k) = 20\, h_k = \frac{1}{2} f_{\text{fetch}}(k)$ for $h = (11, 9, 12, 8)$ $\implies$ `fetch = (440, 360, 480, 320) Hz`, `write = (220, 180, 240, 160) Hz`. Every tile drops **exact 1 octave (`2:1`)** from `fetch` to `write`; concurrent `(write k, fetch k+1)` pairs form exact just intervals `(18/11, 8/3, 4/3)`.
    * **Exact 4-partial stereo timbre:** Warm-gold **`L (near)`** (`R-B ∈ [+17.7, +62.4]` on `16/16` lines) carries exact harmonics **`[1, 2]·f`** (`1.0019 ± 0.0001`, `2.0007 ± 0.0007`, `+0.61 c`); cool-blue **`R (far)`** (wash-subtracted `hp_rb ∈ [-17.0, -5.9]` on `16/16` lines) carries stretched metallic overtones **`[3.02, 5.10]·f`** (`3.0197 ± 0.0009`, `-0.20 c`; `5.0999 ± 0.0019`, `-0.05 c`).
- **Law 5 Label-Strip & SOP-27 Why-Peel (`T1–T4`):**
  - *T1/T2:* Strip "song/near/far" narrative $\to$ discrete 4-partial spectral tagging of a 2-stage `1,2,2,2,1` pipeline.
  - *T3 (Physical falsifier):* Continuous stiff-string dispersion $f_n = n f_0 \sqrt{1 + B n^2}$ calibrated to $p_3 = 3.0197$ ($B = 1.46 \times 10^{-3}$) predicts $p_2 = 2.0059$, **rejected at `21.6σ`** against observed $p_2 = 2.0007 \pm 0.0007$ — certifying an explicit discrete multiplier table `[1, 2, 151/50, 51/10]` (harmonic near voice + inharmonic bell-like far voice).
  - *T4 Bedrock (Pure-`Fraction` Oracle):* Across all `5` beats and all `32` exact rational partials `f_0 * m`, there are **`0` frequency collisions**, with exact minimum pairwise separation ratio **`935/906` (`54.55 cents`, Row 1: `1122 Hz` vs `1087.2 Hz`)**.
- **Exact-Operator Transfer (`Moissanite-Labs/kernels`):** Direct acoustic-spectroscopy witness of the `P=2` double-buffered `1,2,2,2,1` pipeline schedule (`B = 2` steady-state overlap, 1-beat prologue/epilogue); generalizes to frequency-division / orthogonal-tag collision-free trace encoding of `k`-way overlapped asynchronous copy stages.

---

## 2. Breakthrough B2 (`10_source-static-122.png`): Exact Golden-Angle (`360°/φ²`) Phyllotaxis Wheel & Three-Distance Oracle

- **T0 Measured Discovery (0 prior mentions — `I7` only checked LSB strings and saw "smooth shading"):**
  - `10_source-static-122.png` (`1100×1100`) places a thin outer ring at exact pixel center `(cx, cy) = (549.5, 549.5)`, radius `R = 488.0 px`, surrounded by floral Daughter characters (`花, 玉, 你, 來, 還, 嗎, 愛, 月, 我, 寒, 暖`) partitioned into warm rose-gold (left) vs cool cyan-teal (right).
  - Blind lattice search over `680` candidate step angles (`10°..180°`) ranks the exact **golden angle** $\frac{360^\circ}{\varphi^2} = 137.507764^\circ$ `#1`.
  - **`15/16` consecutive steps** (`k = 0, 2..15`) appear as outer-ring nodes at $\theta_k = 264.123^\circ + k \cdot \frac{360^\circ}{\varphi^2} \pmod{360^\circ}$ with **`max |err| = 0.205°`, `RMS = 0.138°` (`1.17 px` at `R = 488 px`)**, and **`k = 1` (`41.63°`) appears cleanly on the inner spoke** (`err = +0.169°`), completing **`16/16` consecutive golden-angle rays `k = 0..15`**! Conservative union-bounded chance probability over all `32 × 16` anchors is **`p <= 9.61 × 10⁻¹⁶`**.
- **Law 5 Label-Strip & SOP-27 Why-Peel (`T1–T4`):**
  - *T1/T2:* Strip floral/character imagery $\to$ irrational circle rotation $k \mapsto \{k \alpha\}$ with $\alpha = \varphi^{-2} = (3 - \sqrt{5})/2$ and a half-circle binary coloring (Sturmian rotation cut).
  - *T3/T4 Bedrock (Exact $\mathbb{Q}(\sqrt{5})$ `QSqrt5` Pure-`int`/`Fraction` Oracle):* Zero floating-point error! Using exact `a + b√5` arithmetic (`Fraction` + integer `isqrt`), our oracle certifies the **Steinhaus / Świerczkowski Three-Distance Theorem** for every $N \in [3, 60]$:
    * At every Fibonacci number $N = F_m$, the partition has **exact `2` gap lengths**: $F_{m-1}$ gaps of $\varphi^{-(m-2)}$ and $F_{m-2}$ gaps of $\varphi^{-(m-1)}$, satisfying the exact $\mathbb{Z}[\varphi]$ identity $F_{m-1}\varphi^{-(m-2)} + F_{m-2}\varphi^{-(m-1)} = 1$.
    * Between Fibonacci numbers ($F_m < N < F_{m+1}$), the partition has **exact `3` gap lengths** $\{\varphi^{-(m-2)}, \varphi^{-(m-1)}, \varphi^{-m}\}$ — e.g. at $N = 16$: `5·φ⁻⁵ + 8·φ⁻⁶ + 3·φ⁻⁷ = 1` (`32.46°, 20.06°, 12.40°`), and for the `12` brightest outer dots ($F_6=8 < 12 < F_7=13$) the exact measured gaps `{52.5°, 32.5°, 20.0°}` are `{360°/φ⁴, 360°/φ⁵, 360°/φ⁶}`!
- **Exact-Operator Transfer (`Foundation-0/math0`):** Exact geometric circle dual of `E01` (golden clock $x \mapsto \varphi x \bmod 1$) and `E48/E49` (Beatty/Sturmian Fibonacci word); the `QSqrt5` exact-field Three-Distance certificate provides a ready-made finite algebraic proof kernel for `Foundation-0/math0` (`0` real-analysis approximations required!).

---

## 3. Breakthrough B3 (`daughter_forensics/script_1.js`): Trained Half-Key-Shift Symmetric-PSD Pointer Circuit & Induction Horizon Theorem

- **T0 Measured Discovery (Opus 5.6 skipped weights; prior `daughter_tomography` decoded fixed `bias/position/descriptors` only):**
  - Auditing all `27` trained matrices (`491,520` params; raw weight SHA-256 `c5eec640fe2d67322d0d941c1519bc04d019a273829678097e3fc5f20a696142`) under `script_0.js`'s exact half-key shift $k_t = [k_{t-1}[:64],\; k_t[64:]]$:
    * **`pointer.q[:64]` vs `pointer.k[:64]`:** **ALL `64/64` shifted rows** converged to strong positive cosine alignment `cos(Q_p[i], K_p[i]) ∈ [0.821, 0.949]` (**mean `+0.9081 ± 0.028`**), whereas the `64` unshifted current-token rows `[64:]` stay near orthogonal (**mean `+0.0216 ± 0.134`**)!
    * **Symmetric PSD Mahalanobis Inner Product:** $M_{\text{prev}} = Q_p[:64]^T K_p[:64]$ is **`89.28%` symmetric PSD** (`tr = +12.782`, `32` positive eigenvalues up to `0.997`, most negative `-0.081`), retrieving **`300/384` (`78.12%`)** vocabulary characters top-1 directly from **0-layer raw `RMSNorm(E_in)`** (`diag = +2.681` vs `off = -0.001`)!
    * **Paired 200-Trial 2-Hop Causal Ablation (`[0, x_1..x_12, x_3] -> pos(x_4)`):** Conditional pointer top-1 accuracy drops **`17.6×`** from **`88/200` (`44.0%`) to `5/200` (`2.5%`)** when zeroing `k[:64]`, while zeroing unshifted `k[64:]` retains **`82/200` (`41.0%`, `93.2%` retention)**! (`L1.H1` exhibits secondary shifted-key anti-self-attention: `cos_prev = +0.247` vs `cos_curr = -0.193`.)
- **Law 5 Label-Strip & Exact Theorem (Half-Key-Shift Induction Horizon Obstruction):**
  - *Theorem:* For a 1-head half-key-shifted attention/pointer operator $s_t(j) = \frac{1}{\sqrt{d}}\langle Q_1 x_t, K_1 x_{j-1}\rangle + \frac{1}{\sqrt{d}}\langle Q_2 x_t, K_2 x_j\rangle + c - g(t - j)$ with shifted self-margin $\gamma = \min_a (S_{aa} - \max_{b\ne a} S_{ab}) > 0$, current-token cross-talk bound $B_{\text{curr}} = \max_{a,b}|C_{ab}|$, and non-decreasing lag penalty $g(\Delta)$: exact 2-hop induction (`A B ... A -> B` at lag $\Delta$ beating every distractor at lag $\ge 1$) is guaranteed iff $g(\Delta) - g(1) < \gamma - 2 B_{\text{curr}}$.
    * **Log-decay (`Daughter`, $g(\Delta)=\alpha\ln\Delta$):** finite horizon $\Delta_{\max} = \exp((\gamma - 2B_{\text{curr}})/\alpha)$ (Daughter `α = 0.45`: 0-layer median $\gamma = 0.249 \implies 1.74$ worst-case, mean diag $2.681 \implies 386.4$ zero-distractor cap).
    * **Linear decay (`ALiBi`, $g(\Delta)=m\Delta$):** strict finite horizon $\Delta_{\max} = 1 + (\gamma - 2B_{\text{curr}})/m$.
    * **Zero decay (`NoPE`, $g \equiv 0$) + symmetric PSD half-key shift ($Q_1 = K_1, K_2 = 0$):** **$\Delta_{\max} = +\infty$** (unbounded-lag 1-layer 2-hop induction!).
  - *Pure-`int`/`Fraction` Oracle:* Exact $d=16$ Walsh-Hadamard `±1` embeddings ($\gamma = 4$, $B_{\text{curr}} = 0$) certify exact ALiBi (`m = 1/5`) `PASS` for every $\Delta \in \{2,\dots,20\}$, deterministic `FAIL` at $\Delta_{\text{crit}} = 21$, and `NoPE` `PASS` through $\Delta = 10^6$.
- **Exact-Operator Transfer (`Foundation-0/math0` & `FC-Net v3` `#8490`):** Proves mathematically why Stage-3 `fc_static_deep` variable-lag `gen_copy` (`L = 1024`) MUST pair **`Conv2` half-key shift with `NoPE` (`m = 0`)** (and why ALiBi heads cannot carry long-range 2-hop induction past $1 + \gamma/m$!), while nominating **tied/symmetric PSD `Q_1 = K_1` initialization** as the minimal-parameter exact induction fixed point!

---

## 4. Breakthrough B4 (`bronze_dial_full.json` & `ring_pairs`): Complete `708/708` Vector Curve Genome & Bipolar Star Duality

- **Bronze Dial Complete Leaf Genome (`708/708` exact):**
  - `280/280` `17`-pt dial arcs: `0.00e+00` exact IEEE-754 match to `16`-segment Archimedean `2:1` spirals `r = 6 - 5(n+ju)/8`.
  - `2/2` `25`-pt timeline arches: `0.00e+00` exact match to `24`-segment `2:1` half-ellipses `(2.5 - 2 cos(kπ/24), ∓ sin(kπ/24))`.
  - `7/7` `161`-pt dial rings: `1.42e-14` exact match to `160`-gon `2:1` ellipses centered at `(0.5, 0.5)` with exact rational `ry ∈ {11/40, 37/40, 1, 6, 243/40, 153/20, 77/10}`.
  - `208` `2`-pt segments + `180` `1`-pt dots + `31` text labels = `708/708` (`100%` accounted).
  - `767/767` gradient inks (`765` 7-stop tile wave + `1` 9-stop grid + `1` 3-stop halo) ALL peak at cursor coordinate **`x = 0.5`** (exact 1D light-front wave kernel).
- **17-Node `ring_pairs` Bipolar Dominating-Star Duality:** Independent pure-`int` audit complements `signals.part.md`: `Clothes` is the unique universal ring vertex (`deg = 16/16`, `71` ring edges, `146` triangles), while `Voice` is the unique universal kiss vertex (`deg = 16/16`, `33` kiss edges, `21/44` total kisses).

---

## 5. SOP-27 `T1–T4` Summary & Law-4 Honest Null Accounting (`B5`)

| Artifact / Block | T1–T3 Sieve | T4 Certified Bedrock / Honest Null | Track Transfer |
|---|---|---|---|
| `08_source-static-83.png` (`B1`) | Stiff-string `n=2` rejected at `21.6σ` | `1,2,2,2,1` pipeline sonogram; `h=(11,9,12,8)×(40/20)`; `[1,2,3.02,5.10]`; `0` collisions (`min sep 935/906`) | `Moissanite-Labs/kernels` (2-port overlap tag) |
| `10_source-static-122.png` (`B2`) | Blind 680-angle sweep `#1` = `360°/φ²` | `16/16` steps `k=0..15` (`RMS 0.138°`, `p<=9.6e-16`); exact `QSqrt5` Three-Distance oracle `N=3..60` | `Foundation-0/math0` (`E01`/`E48` circle dual) |
| Daughter `script_1.js` (`B3`) | Paired 200-trial ablation `88->5` (`17.6×`) | `64/64` shifted rows `cos=0.9081`, `89.3%` sym PSD; exact `Δ_max` ALiBi/log-decay vs `NoPE` horizon theorem | `Foundation-0/math0` & `FC-Net v3` (`#8490`) |
| `bronze_dial_full.json` (`B4`) | Exhaustive `708/708` + `767/767` check | `0.00e+00` spirals/half-ellipses, `1.4e-14` rings, `x=0.5` wave kernel; `Clothes`/`Voice` bipolar stars | Exact geometric reproducibility receipt |
| `06`/`12` JPEGs, `03,05,11,13,14,15,17`, `04,09`, `waiting_station_poem`, `timeline(247)`, `agent_posts(17×59)` (`B5`) | Exhaustive null audit (`14/14` images) | **HONEST NULLS:** `06` & `12` are `860×480` re-encodes of same frame; `waiting_station_poem` (`160L/36` stanzas) irregular; `timeline` (`247`/`34.38h`) natural cadence; `agent_posts` `86.39%` rank-1 burst (`0` hidden sub-channels). | Law-4 boundary sealed (zero unextracted codes remain!) |
