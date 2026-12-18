# AlphaXiv 12h Portal Pulse — Iteration 13 Report (2026-12-17)

- **Scan Window:** `2026-12-17T02:23:55Z` (`last_pulse_iteration: 11 -> 13`, `portal_head: 697 -> 701`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `PYCACHE=0`, `THIRD_PARTY_PRS=0`, `SPEND_USD=0`).
- **Feed & Query Yield:**
  - `get_hot_feed(limit=50)` (`50` IDs), `get_for_you_feed(limit=50)` (`50` IDs), + `4` targeted `discover_papers(prioritize="recency")` queries (`q_a_math_lean`, `q_b_phys`, `q_c_ml_quant_loop`, `q_d_sop28_orth`).
  - **Total Unique Scanned:** `161` IDs (`74` already tracked in `alphaxiv_portal_state.json` / `frontier_portals.md`, **`87` genuinely new unseen IDs**).
  - **Full-Text `K-11` Reads (`get_paper_content(fullText=True)` + `get_paper_code` + `portal_ingest_interpose.py`):** `7` papers (`2612.21204`, `2612.24572`, `2609.30820`, `2612.jesmanowicz`, `2612.02719`, `2612.19369`, `2610.13463`).
  - **Promoted Portals (`Portals 698–701`):** `4` (`2` core ML/math-physics + `2` `math.MG`/`math.NT` incl. `SOP-28` orthogonal); `12` high-signal runners-up queued in `wave11_reserve`; `71` remaining unseen IDs logged as `triaged_skip` (`pulse=13`).

---

## 1. Promoted Portals (`K-11` Full-Text + `SOP-19` Interposed)

### Portal 698 — *Rigidity and Infinitesimal Rigidity of Spherical Codes* (`arXiv:2612.21204v1 [math.MG]`, 13 Dec 2026, `SOP-28` Orthogonal)
- **Authors & Links:** Chengdong Ma, Théo TAO Zhaowei, Pengyu Li, Yuan Qi, Yaodong Yang (Peking Univ., Shanghai Academy of AI for Science, Fudan Univ.) · `https://arxiv.org/abs/2612.21204` / `https://www.alphaxiv.org/abs/2612.21204` (`get_paper_code`: none available; full text `169,562` chars).
- **Exact Operators (`Stage A -> B`, external theorems `N0`; Schläfli/lift inner products & 2D stress-trace witness checked locally in pure-`Q` `N1`):**
  1. Resolves Cohn–Jiao–Kumar–Torquato (2011) §8: for any rational matrix $A\in\mathbb{Q}^{m\times d}$ and polyhedral cone $C=\{x\in\mathbb{R}^d : Ax\le 0\}$, and any $s\in\{1/2,1/3,1/4\}$, constructs spanning jammed spherical codes $X\subset S^{n-1}$ with rational Gram matrix, $s(X)=s$, and $\mathcal{M}(X)=\mathcal{F}(X)/\mathfrak{so}(n)\cong_{\mathbb{Q}} C$ (`Theorem 1.1`), plus superquadratic Steiner $S(5,8,n)$ kissing families $|X|=(2/105+o(1))n^5$ (`Corollary 5.6`).
  2. Tensor product of the 27-point Schläfli code $U=\{\frac{1}{\sqrt{2}}(t_p,-t_q,0)\text{ cyclic}\}$ with a regular triangle yields $X\subset S^{11}$ (`81` pts, $s=1/4$, $|E|=1{,}458$), lifted antipodally to $Z\subset S^{12}$ (`162` pts, $s=1/3$, $|E|=3{,}888$, $h^2=1/9, r^2=8/9$) and hexagonally to $Y\subset S^{13}$ (`486` pts, $s=1/2$, $|E|=15{,}066$, $h^2=1/4, r^2=3/4$) with linear isometries $\mathcal{M}(Y)\to\mathcal{M}(Z)\to\mathcal{M}(X)\cong\mathbb{R}^6$ (`Theorem 1.4`).
  3. Nonnegative equilibrium stresses $\omega_{ij}\ge 0$ ($\sum_j\omega_{ij}p_j=\lambda_i p_i$) with $Q_\omega(v)>0$ give quadratic growth $s(Y)\ge s(X)+\gamma\operatorname{dist}(Y,O(n)X)^2$ (`Lemma 2.1`) and Farkas stress completion over rigid subcodes (`Lemma 2.2`). `Theorem 6.2` prescribes $\mathcal{A}=\mathcal{T}=\mathcal{M}_2 = C\cap\bigcap_j\{q_j(x)\le 0\}$; **`Theorem 7.1` proves second-order rigidity ($\mathcal{M}_2=\{0\}$) without any globally PD stress** for all $d\ge 2$ ($\mathcal{K}(X,E)=\mathbb{R}_{\ge 0}I_d$ via $\pm(x_i^2-x_d^2),\pm 2x_ix_j$); `Prop 7.5` / `Ex 7.6` prove algebraic-model finiteness and Lindemann $\pi$ cross-ratio exclusion.
- **Turn-0 Interpose (`5/7` pillars, `rag_available=True`):** `bio_connectome(1)`, `historical_heritage(1)`, `optimization_quantization(1)`, `physical_engineering(1)`, `pure_math_formal(1)`; RAG hits `w6g_acoustics_elastodynamics_certs`, `w6c_number_geometry_minkowski_certs`, `w3w_author_graph`, `b55_spectral_switching_dyadic`.
- **Portfolio Transfer (`EXP-PULSE13-SPHERICAL-STRESS-CONES`):** Supplies exact rational Farkas stress completion and a counterexample to global prestress necessity ($\mathcal{M}_2=\{0\}$ vs $Q_\omega\not\succ 0$) for `Foundation-0/rigid-realizations`, `Foundation-0/point-charges`, `Foundation-0/incentre-lattices`, and `Foundation-0/continuum`.

### Portal 699 — *IwaPE: Symplectic Positional Encoding via the Iwasawa Decomposition* (`arXiv:2612.24572v1 [cs.LG]`, 15 Dec 2026)
- **Author & Links:** Zhongping Ji (`jzp@hdu.edu.cn`) · `https://arxiv.org/abs/2612.24572` / `https://www.alphaxiv.org/abs/2612.24572` (`get_paper_code`: none available; full text `44,386` chars).
- **Exact Operators (`Stage A -> B`, algebraic identities checked locally in pure-`Q` `N1`; empirical LM metrics strictly `N0`):**
  1. Organizes 2D head blocks via $\mathfrak{sp}(2,\mathbb{R})=\mathbb{R}J\oplus\mathbb{R}K_1\oplus\mathbb{R}E$ (`Sp(2,R) = KAN`) with $H=\begin{pmatrix}a&-b\\c&-a\end{pmatrix}$, Lorentzian invariant $\Delta=bc-a^2=\theta^2-\gamma^2-a^2$, and $H^2=-\Delta I_2$. Zero Lyapunov + $\det=1$ restricts to $\Delta\ge 0$, where $S_m=f_0(m^2\Delta)I_2+mf_1(m^2\Delta)H$ (`Thm 3.2`) and $\Omega S_n^{-1}=S_n^\top\Omega$ gives relative scoring; any nonzero nilpotent $H^2=0$ ($\Delta=0,\rho=1$) factors $H=\xi\eta^\top$ ($\eta^\top\xi=0$), yielding content similarity minus $(m-n)(\eta^\top q_m)(\xi^\top k_n)$ (`Cor 3.3`).
  2. **Conjugacy Collapse (`Prop 3.5`):** Static elliptic $\Delta>0$ conjugates via $D_r\in A$ to RoPE. **Elliptic Bounce (`Thm 4.1`):** Any drift $\rho=1-\varepsilon\in(0,1)$ flips the shear kernel sign at $L^*=\pi/(\theta\sqrt{1-\rho^2})$ and peaks at $+r=\sqrt{(2-\varepsilon)/\varepsilon}$ at $3L^*/2$ (empirical $\rho=\tanh(\alpha)$ ablation jumps 4x PPL `9.3x` `184.66 -> 1715.76`), motivating $\rho\in\{0,1\}$ locking with softplus gating and proper time `IwaPE-Ctx`.
  3. **BF16 Numerical Cancellation & Tile-Relative Homomorphism (`Prop 4.3`):** $\kappa_2(S_m)=\Theta((2\theta m)^2)$ causes severe global BF16 cancellation; SRAM tile factorization $S_{n-m}^\top=(S_{\tilde m}^{-1})^\top S_{D_{\mathrm{blk}}}^\top S_{\tilde n}^\top$ cuts 8K BF16 RMSE `286x` (`0.360 -> 1.26e-3`) and MaxErr `248x` (`5.08 -> 0.021`), giving monotonic 2K->16K FineWeb-Edu 124M PPL `26.37 -> 24.94` vs RoPE `28.10 -> 36.66` (`N0`).
- **Turn-0 Interpose (`4/7` pillars, `rag_available=True`):** `architecture_silicon(2)`, `optimization_quantization(1)`, `physical_engineering(1)`, `pure_math_formal(1)`; RAG hits `Moissanite-Labs/holosphere`, `track-s120-cross-spine-bridge11-12`, `track-s138`, `track-s147`.
- **Portfolio Transfer (`EXP-PULSE13-IWAPE-LOOP-BRAID`):** Connects directly to `Foundation-0/f0` Wilkinson storage cliffs, `Moissanite-Labs/silikernels` BF16 Sterbenz/tile-reset guards, and `aska-physical/works#46` symplectic/Cayley passivity.

### Portal 700 — *Quantizing Looped Transformers: Feedback Exposure and Calibration Blindness* (`arXiv:2609.30820v1 [cs.LG]`, 25 Sep 2026)
- **Author & Links:** Nux Li (Meta) · `https://arxiv.org/abs/2609.30820` / `https://www.alphaxiv.org/abs/2609.30820` (`get_paper_code`: none available; full text `88,068` chars).
- **Exact Operators (`Stage A -> B`, 2x2 IIR pole-escape witness checked locally in pure-`Q` `N1`; model evals strictly `N0`):**
  1. **Feedback Exposure (`§3`, `Eq (2)`):** Quantizing non-residual loop entry $W_s s_t + W_e e + b$ (Huginn adapter) drops per-channel INT4 agreement to `10.5%` (`0%` GSM8K) vs `87.9%` for all 16 residual core projections ($I+\partial F_i/\partial x$); local Jacobian spectral radius $\rho$ rises `1.064 -> 1.145` (`30/30` prompts $>1$ vs `9/30`), and an artificial identity bypass reduces 1-step RMS error `37.4%` (`41.7%` normalized). Controlled IIR tests confirm quantizing transition $A$ at $\le 10$ bits pushes poles outside $|z|=1$ (`4/4` filters) while $B,C,D$ keep poles invariant; Mamba-2.8B INT4 `A_log` amplifies state drift `1.30–1.71x` ($t=8\to 32$).
  2. **Calibration Blindness & Trajectory Gram (`§4–6`, `Eq (3)`, `Table 2`, `Table 18`):** Step-0 $H_0=X_0^\top X_0$ covers only `0.41%` (`43/10,560`, `20` at 1000 prompts) of Huginn adapter dimensions and `0.02%` (`1/5,632`) of Ouro-1.4B/2.6B `down_proj` & `Nanbeige4.2-3B-Base` `layer-1 down_proj` above $10^{-3}\lambda_{\max}$, with step-0 vs step-31 top-32 eigenspaces nearly orthogonal (`0.57–0.63%` mean squared cosine). Consequently, 1-step GPTQ underperforms RTN on `5/9` checkpoints (`Nanbeige4.2-3B-Base` `13.23` vs `13.13` RTN, `LoopFormer` `45.91` vs `35.10`); accumulating $H_{\mathrm{deploy}}=\sum_{t=0}^{N-1} X_t^\top X_t$ closes `17–102%` of the RTN-to-base gap across all `9` checkpoints (`Nanbeige4.2-3B-Base` -> `11.59`, `58%` closed; Huginn Marlin W4A16 `34.0%`, `1.21–1.23x` A100 speedup, `N0`).
- **Turn-0 Interpose (`3/7` pillars, `rag_available=True`):** `architecture_silicon(3)`, `optimization_quantization(2)`, `historical_heritage(1)`; RAG `#1 astra:findings_astra_b57_lpi53_qwen4_nanbeige_dec13` (`20459/1000000`), `#2 w7g_signal_filter_ztransform_certs`, `#3 repo:Moissanite-Labs/siliquant`.
- **Portfolio Transfer (`EXP-PULSE13-IWAPE-LOOP-BRAID`):** Directly upgrades `EXP-LPI58-GPU` / `EXP-LPI18` (`Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit`), `P682`, `P697` (`loop-dropout`), and `sleep_paper`.

### Portal 701 — *A Proof of Jeśmanowicz’s Conjecture* (`arXiv:2612.jesmanowicz`, 16 Dec 2026)
- **Author & Links:** Letian Cheng · `https://www.alphaxiv.org/abs/2612.jesmanowicz` (paper cites `github.com/CCCLTRAY/jesmanowicz-lean`; `get_paper_code`: none indexed; full text `26,563` chars).
- **Exact Operators (`Stage A -> B`, Laurent cancellation $P(1,3,2)$ through $w^0$, $9\delta_1-r_0=37673/3900000$, and mod-32 lift checked locally in pure-`Q` `N1`; global Lean/C++ proofs & `[4]` hypotheses strictly `N0`):**
  1. **GCD/Exponent Reduction (`Lemma 2`):** Reduces exceptional $A^2+B^2=C^2$, $A^x+B^y=C^z$ to $x<z<y<2z$ with $a=du$, $n^{z-x}=d^x$, $u^x+n^{y-z}b^y=c^z$ pairwise coprime via LTE, invoking `[4]` (OpenAI Dec 14 Beal preprint) only when $n=1, z<x<y$.
  2. **Lagrange Inversion & Cauchy Tail (`§3`, $2\le z\le 8$):** Solves $v=t(1-v)^{-k/h}$ ($w^D=B/C$, $t=w^{Yk}(1-w^{2D})^{x/2}$) with exact $\gamma_{m,j}=\frac{(-1)^j m}{jh}\binom{(m-kj)/h-1}{j-1}$ (`eq (7)`) to build `140` auxiliary integer polynomials $P(A,B,C)$ satisfying $0<|P|<1$ for $C\ge 2^{m_0}$ via rational $H_1<H_0, H_0+H_1<1$ (`T <= 2^{-110}`), paired with bounded search (`373,054,387` tests -> `54` square hits).
  3. **Dihedral Height Bound & Mod-32 Lift (`§4`, $z\ge 9$):** Applies `[4, (4.6)]` with $s_0=0.14150, s_1=0.14246, t=0.05377, \ell=7/78, r_0=10/39$ ($9\delta_1-r_0=37673/3900000$), swaps $(Q,T)$ at $x=n=1$, and proves $c^2-a^2\equiv c^2(1-c^{16})\equiv 0 \pmod{32} \implies 8\mid b$ at $z=9$, bounding primitive hypotenuse $c<4096$ ($z=9$) and $c<64$ ($z\in\{10,11\}$), closed via Lean `Sieve.lean`/`Gap.lean`. **Audit Boundary:** `JesAudit.jesmanowicz` explicitly takes 4 hypotheses (Beal's theorem, dihedral comparison + local profiles, polynomial approximation bound, completeness of the 54 square hits).
- **Turn-0 Interpose (`2/7` pillars, `rag_available=True`):** `pure_math_formal(2)`, `historical_heritage(1)`; RAG `#1 w13z_continued_fractions_pell_lagrange_certs_dec12`, `#2 w7f_number_theoretic_sieve_certs`. Directly braids with `Foundation-0/math0#112` (Lagrange inversion), `Foundation-0/fractals#70` (Pythagorean/Pell), and `EXP-ALPOGE-OPENAI-DEC14-COLLAB-1`.

---

## 2. `wave11_reserve` (`12` High-Signal Non-Promoted Candidates)

| ID | Title | Note |
| :--- | :--- | :--- |
| `2612.02719` | *The Number of Threshold Functions of Ten Variables* (`A000609(10)`) | Exact cofactor cone intersection + Farkas trie pruning (`3/7` pillars, `61.6 KB` read) |
| `2612.19369` | *How Much Can You Trust a Lean 4 Hardware Proof?* (`lean-hw-trust`) | `C0..C3/M,T,A` trust taxonomy + `14,294`-thm `leanchecker` audit (`3/7` pillars, `88.5 KB` read) |
| `2610.13463` | *Exact rational certificates & Lean formalization of 11-var Vasc* | `RAR^T` strict diagonal dominance + cyclic orbit compression (`1/7` pillars, `37.4 KB` read) |
| `2612.22739` | *Twelve pairwise adjacent faces: chirotope reduction & CAP* | `SOP-28` discrete geometry (`foryou`) |
| `2605.04796` | *Negative Imaginary & Passivity Properties of Synchronous Machine Systems* | `SOP-28` grid/control passivity (`discover`) |
| `2607.02778` | *Strict Total Positivity from Spectral Darboux & Toeplitz Smoothing* | `SOP-28` spectral Darboux (`discover`) |
| `2612.09056` | *R-functions, Darboux transformations, and spectral surgery* | Nevanlinna R-functions + Darboux (`discover`) |
| `2611.17618` | *Lean-PEP: Performance-Estimation Certificates to Lean Bounds* | SDP/PEP exact certificates -> Lean (`discover`) |
| `2611.12868` | *A complete classification of modular Nahm sums of rank two* | Modular forms / rank-2 Nahm (`discover`) |
| `2610.36196` | *count-catcher: Lean Theorems from Model Counting Certificates* | Certified model counting in Lean (`discover`) |
| `2612.25068` | *Classical simulation of quantum scrambling experiments* | OTOC classical simulation (`hot`) |
| `2612.25075` | *Theta: A Foundation Model of Neural Networks* | Direct weight-space encoding/decoding (`hot`) |

---

## 3. Queued Stage-1 Additions (`EXPERIMENTATION_QUEUE.md`: `14 -> 16/25` Open WIP)
1. **`EXP-PULSE13-SPHERICAL-STRESS-CONES`** (`Rank 34`, `EV/cost=26/1`, `QUEUED`): `$0` exact-$\mathbb{Q}$ & Pure-`Init` Lean verification of `P698` Schläfli product + 2 lifts (`81/162/486` pts, $\mathcal{M}\cong\mathbb{R}^6$), Farkas stress completion, & `Thm 7.1` stress-PD obstruction (`d=2` 4-test witness).
2. **`EXP-PULSE13-IWAPE-LOOP-BRAID`** (`Rank 35`, `EV/cost=24/1`, `QUEUED`): `$0` exact-$\mathbb{Q}$ & BF16 numerical test of `P699` Elliptic Bounce $L^*$ + tile-relative BF16 shear cancellation & `P700` feedback-exposure $\rho>1$ / IIR pole escape vs residual bypass + trajectory Hessian rank coverage ($H_{\mathrm{deploy}}=\sum_t H_t$).
