# Phase-1 Discovery Map: `sigilante/lean-ski` (`paper-ski-in-ski`), `arXiv:2602.00361v2`, `arXiv:2605.15284v2`, and `arXiv:2612.44397v1`

- **Phase-1 Discipline:** Strict Two-Phase Wall (`LPI-479`): zero Lean boilerplate, zero Mathlib imports, zero third-party PRs, zero external outreach (`SOP-23` hold). Pure T0 raw excavation, Law-1 cartography, Stage A -> Stage B bare-operator extraction, cross-corpus collision, `SOP-27` Why-Peeling (`T1–T4` False-Bedrock Sieve), independent zero-float exact Python oracle (`probe_leanski_2602_2605_2612.py`), and `SOP-22b` forward unlock horizon (`U-1..U-5`).
- **Epistemic Status Tags:**
  - **`[N0]`** — Verified raw T0 observation or exact machine-checked integer/rational witness (`17,760` checks in `probe_leanski_2602_2605_2612.py`, R4 3/3 byte-identical SHA-256 `95a21b65cb585f122a1b944abe41640ff771a30c516c544215a4c10bbf6e15a5`).
  - **`[N1]`** — Proven mathematical obstruction, algebraic counterexample, or structural theorem candidate ready for formalization (no unverified floating-point heuristics).
  - **`[N2]`** — Open hypothesis, empirical attribution requiring new experiment/ablation, or forward unlock target.

---

## 0. Executive Summary & Per-Portal Verdicts

| Portal | Raw T0 Target | Sharpest Discovery / Obstruction | Epistemic Tag | Verdict |
|---|---|---|---|---|
| **P1** | `github.com/sigilante/lean-ski` (+ `sigilante/paper-ski-in-ski`, open PR `#273`, 7 branches, 2,393 files) | **(1)** Complete `16/16` exact classification of all size-3 `{S, F}` single-combinator basis candidates (`6` bases incl. intensional-extraction surprise `F S F`, `10` non-bases incl. subtle `S (S F)` blocked by new `SafeSSF` invariant — extending `SFBasis.lean` from size `<= 2` to `<= 3`); **(2)** Exhaustive `0/733` order-2/3 left-identity magma obstruction proving why `no_W_in_SBI` & `no_B_in_SCWTI` lack `Fin 3` models; **(3)** Exact `BCKW` contraction-budget phase transition (`#W <= 1` SN; `#W = 2` conserved-yet-universal ping-pong cloner `ToChurch` refuting literal `>= 7` `W`-atom reading of `bckw_census.py` Claim 3; `#W = 3` unbounded growth). | `[N0]` / `[N1]` | **`ESCALATE_TO_PROVER`** *(pure-Init combinatory theorems; zero overlap with `lean-ski`)* |
| **P2** | `arxiv.org/html/2602.00361v2` (*Quantum Generator Kernels*) | **(1)** Exact pure-algebraic empty-interval contradiction in Eq. `(35)` under `W -> sW` (`LHS = c1'/(rg) > RHS = c2' Gamma s^2` for small `s`, with `E_act -> log r` opposite to claimed `-> 0`); **(2)** Two-sided exact refutation of Theorem F.5 (`E_act = 0` at `K = I_2` refutes lower bound; `E_act -> eta log 4 -> inf` at `Gamma = 1` refutes `O(1)` upper bound); **(3)** Exact Cartan stabilizer collapse `su(2^eta) = k_|Psi> (+) m_|Psi>` proving `(2^eta - 1)/(2^eta + 1) -> 100%` of generators are first-order dead on fixed `|Psi>` (exact `Q`-ranks `2, 6, 14` vs `3, 15, 63`, refuting Sec. 3's `4^eta - 1` vs `2^(eta+1) - 2` DOF claim); **(4)** Classical `2^eta`-dim quadratic fidelity kernel strictly dominates QGK simulation cost (`Table 5` / Thms H.4–H.5). | `[N0]` / `[N1]` | **`ESCALATE_TO_PROVER`** *(sharp exact linear-algebraic / Lie-algebraic counterexample study; `HOLD_NO_PR` externally)* |
| **P3** | `arxiv.org/html/2605.15284v2` (*Tadpole: Autoencoders as Foundation Models for 3D PDEs with Online Learning*) | **(1)** Exact 3D Kolmogorov `E(k) ~ k^(-5/3)` UV-enstrophy vs. IR-energy split above spatial downsampling cutoff (`E_UV/E_tot = 1/21` vs `Z_UV/Z_tot = 256/273` at `K=512, k_c=64` — `19x` amplification), explaining `Latent Dynamics` 26x–80x NRMSEES blow-up (`69.12` vs `2.64`), skip-connection `68%` drop, and LoRA-vs-`S` frequency/pixel split; **(2)** Exact 3D Helmholtz–Hodge Leray projection off-diagonal energy share (`1/3` at `k=(1,1,1)`) proving single-channel autoencoders violate `div u = 0` on `1/3` of diagonal error; **(3)** Hidden Appendix A.6 confounders: `Tadpole-B-FPFT` (`5.81`) worse than `Scratch` (`5.18`) on TBL, and `Swin3D` scratch beats ALL Tadpole models on pixel NRMSE on BOTH TBL (`3.29 < 3.68`) and Iso (`15.43 < 16.50`). | `[N0]` / `[N1]` / `[N2]` | **`HOLD_NO_PR`** *(strong empirical/architectural diagnostic; escalate Fourier/Leray obstruction only as coupled fluid-operator lemma)* |
| **P4** | `arxiv.org/html/2612.44397v1#S5.SS1` + full paper (*ReDAPT: Recurrent Depth Adaptation for Large Reasoning Models*) | **(1)** Exact algebraic proof of Section 5.1 OPD-only loop collapse (`0.07%`/`1.46%` vs `73.96%`/`80.00%`): DOPD Eq. `(3)-(4)` & `(7)` collapses all `v* not in Top_16(b)` to exact `0` gradient (`r(bot)=0`) and suppresses `v* in Top_16(b)` by `b(v*)/m_b` (`160x` smaller than SFT `1 - b(v*)` at `b(v*)=1/1000`); **(2)** Exact Table 9 submodular Pass-1 collapse (`4.65x` at 4B, `9.63x` at 8B) + Pass 2–3 redundancy (`24.21%`/`27.58%`) + Pass-2 dual-path synergy (`G_11 > G_10 + G_01`) explaining Table 6's `010 > 111` anomaly; **(3)** Exact Theorem A.2 vacuity threshold (`gamma < tau => RHS < 0`) and Proposition A.1 / Table 8 frozen-coda T2 confounder. | `[N0]` / `[N1]` / `[N2]` | **`RE_ENTER_PORTAL`** *(direct collision with looped-transformer `AttnRes` & VOPD tracks -> run pass-selective / untied-LoRA OPD ablation `U-4`)* |

---

## 1. Step 0 Anti-Dupe & Law-1 Cartography

- **Anti-Dupe Check `[N0]`:** Full scan of existing portal discovery maps and `epistemic_rag.sqlite` confirmed zero prior discovery maps or theorem derivations for any of the four portals (all four appeared only as unprocessed intake queue URLs).
- **Law-1 Exhaustive Enumeration of `sigilante` (`Portal 1`) `[N0]`:**
  - Public repository census includes `sigilante/lean-ski` (`2,393` files; `7` branches: `master`, `bare-shift`, `eta-lift`, `hnf-death`, `jet-fs-sat`, `kiri/tree-computability`, `p2-calls`; open PR `#273` `Add Ski.TreeComputability` on `kiri/tree-computability`; closed PRs `#264–#272`; open issues `#73, #180–#183`) and companion `sigilante/paper-ski-in-ski` (`84` files, `3` branches, `2` closed PRs; `PAPER.md`, `NEXT-STEPS.md`, `bckw_census.py`, `census.py`).
  - **Already mechanized in `lean-ski` (DO NOT DUPLICATE):** `SFBasis.lean` (`X2 = S F` unique size `<= 2` basis, one size-3 witness `X3 = F (F S)`, `leftSF`, `rightSF`, `sizeSF`), `SFExactPhase.lean` (`{F}` SN, `{S}` min div 7, `{S, F}` min F-essential div `8`, size-3 `TreeTerm` `2/2` bases, unique 5-node `I_t`), open PR `#273` `TreeComputability.lean` (constructive Rice, `WN/SN/conv` undecidability, `no_quote_all_conv`, `SKI -> {Delta} <-> {S, F}`), and `WeakBases.lean` / `CubeInterior.lean` / `SI3Decidability.lean` (8-vertex non-erasing 3-axis cube with Laws 1–5, `M2`, `M3`, `M_SB`, `M_SBCWJ`, `NoLinRightNest`, `NoW_SBI`, `phi(n) >= n` in `{S, B, W, I}`, Rosser `{I, J}`).
- **Law-1 Companion Links for Portals 2–4 `[N0]`:**
  - `2602.00361v2`: full HTML parsed (`2,472` lines), all formal statements extracted (`Prop 3.1`, `Alg 1–2`, `Defs C.1–C.3`, `Prop C.4`, `Prop D.1`, `Props F.1/F.3/F.4`, `Def F.2`, `Thm F.5`, `Prop G.1`, `Assump H.1`, `Lemmas H.2–H.3`, `Thms H.4–H.5`, `Tables 2–6`).
  - `2605.15284v2`: full HTML parsed (`2,959` lines), companion project page `tum-pbs.github.io/tadpole/` & GPU spectral solver `TorchFSM`, all tables extracted (`Tables 1–15`, `Appendix A.1–A.10`, `B.1.1–B.1.3`).
  - `2612.44397v1`: full HTML parsed (`4,059` lines), Section 3 (`Eqs 1–4`), Section 5 (`#S5.SS1`–`5.3`, `Tables 3–7`), Appendix A (`Prop A.1`, `Thm A.2`, `Prop A.3`, `Eqs 5–16`, `Tables 8–12`).

---

## 2. Portal 1 — `sigilante/lean-ski` & `sigilante/paper-ski-in-ski`

### Stage A — Author's Own Terms `[N0]`
- `lean-ski` builds a constructive (`{propext, Quot.sound}`, zero `Classical.choice`) Lean 4 library covering: (i) Jay's intensional `{S, F}` calculus (`SFBasis`, `SFExactPhase`, PR `#273` `TreeComputability`), proving `X2 = S F` is the unique single-combinator basis of size `<= 2` and exhibiting one size-3 witness `X3 = F (F S)`; (ii) a 3-axis conservation-law cube of non-erasing combinator bases between pure `S` and `lambda-I`-complete `{S, B, C, I}` (`WeakBases`, `CubeInterior`, `SI3Decidability`); and (iii) pure-`S` head-reduction machinery (papers S28–S37) and Plonky3-verified SKI execution.
- `paper-ski-in-ski` exhibits a 618-atom fueled SKI self-interpreter (`whnfF`), a 240-atom structural equality `EQ5` over Scott-encoded 5-tag paths, and a `BCKW` structural-rule census (`bckw_census.py`: `B=70, C=31, K=21, W=7, I=9`) arguing that weakening (`K`) enables Scott representation while contraction (`W`) enables iteration, with Claim 3 asserting that the `7` surplus variable occurrences force at least that many contractions in any `BCKW` abstraction.

### Stage B — Bare Mathematical Operators & Untouched Exact Discoveries

#### Discovery 1A — Complete `16 / 16` Exact Classification of Size-3 `{S, F}` Single-Combinator Basis Candidates `[N0]/[N1]`
Extending `SFBasis.lean` from size `<= 2` (`4` terms, `1` basis `S F`) to **all `2^3 * C_2 = 16` size-3 `{S, F}` terms**, exact `SFStep` verification (`probe_leanski_2602_2605_2612.py [1A]`) yields a sharp **`6` vs. `10` dichotomy**:

| Size-3 Term `X` | Class | Exact Certificate / Blocking Invariant | Copies (`S` / `F`) | Validated `SFStep`s (`S` / `F`) |
|---|---|---|---|---|
| `F (F S)` | **BASIS** *(known `X3`)* | Pair extractor `X y z -> z F S` | `4` / `5` | `3` / `6` |
| `F (S F)` | **BASIS** *(NEW)* | Mirror pair extractor `X y z -> z S F` | `7` / `4` | `6` / `3` |
| `F S F` | **BASIS** *(NEW — surprise!)* | **Intensional self-factorization:** extensionally `K F` (`X X -> F` in 1 step), then live `F` factors `X = (F S) F` to extract `S`! | `12` / `2` | `9` / `1` |
| `S S F` | **BASIS** *(NEW)* | `S S F z -> S z (F z)` exposes factorable `F` | `6` / `5` | `22` / `32` |
| `S F S` | **BASIS** *(NEW)* | `S F S z -> F z (S z)` exposes factorable `F` | `10` / `9` | `22` / `18` |
| `S F F` | **BASIS** *(NEW)* | `S F F z -> F z (F z)` exposes factorable `F` | `6` / `4` | `9` / `5` |
| `S S S`, `S (S S)` | NON-BASIS (2) | `PureS_sf` (closed under `SFStep`, excludes `F`) | — | `1,916` / `1,816` steps checked |
| `F F F`, `F (F F)` | NON-BASIS (2) | `PureF_sf` (closed under `SFStep`, strongly normalizing, excludes `S`) | — | `14` / `9` steps checked |
| `F S S`, `F F S` | NON-BASIS (2) | `ConstS_SKI`: `(F a S) x -> S`; `F` erased on 1st arg, SKI-embeddable | — | `17` / `17` steps checked |
| `F (S S)` | NON-BASIS (1) | `PairSS_SKI`: `X y z -> z S S`; `F` erased, SKI-embeddable | — | `16` steps checked |
| `S (F S)`, `S (F F)` | NON-BASIS (2) | `KI_SFa_SKI`: `X y z -> (F a z)(y z) -> z` (`K I`); `F` erased, SKI-embeddable | — | `16` / `16` steps checked |
| **`S (S F)`** | **NON-BASIS (1 — NEW!)** | **`SafeSSF_NoAtom` mutual invariant `(V, P)`** *(see below)* | — | **`1,561` non-det. steps / `400` states, `0` violations** |

- **Why `S (S F)` is the Crown-Jewel Subtle Obstruction `[N1]`:** Unlike the 9 trivial non-bases, `X = S (S F)` genuinely exposes live `F` and performs nontrivial `F_comp` factorizations (`X y z -> F (y z) (z (y z))`, and `X X X w -> w X X`). Yet it **never** generates `S` or `F`: define mutual syntactic classes `V` (`X`, `F a` with `a in P`, `((S F) z) w` with `z, w in V`, and `p q` with `p, q in V`) and `P` (terms in `V` that are neither atoms, `X`, nor `F a`). Every `S`-redex from `X` produces `(((S F) z) (y z)) -> ((F (y z)) (z (y z)))`, where `y z in P` always has a **non-atomic left child**. Hence `F_atom` never fires, `F_comp` on `a in P` unpacks `(u, v)` with `u, v in V` (never bare `S` or `F`), and no term in `V` is ever an atom!
- **Why `F S F` vs. `F S S` Reveals the Exact Intensional/Extensional Split `[N1]`:** Extensionally, `F S F =_ext K F` and `F S S =_ext K S` are symmetric constant combinators. Intensionally, `F S S` only produces `S` (cannot inspect `F S S` to recover `F`), whereas `F S F` produces `F` (`X X -> F`), which immediately unlocks structural inspection of `X = (F S) F` to extract `S`!

#### Discovery 1B — Exhaustive Order-2 & Order-3 Left-Identity Magma Obstruction (Why `lean-ski` Needed Syntactic Invariants) `[N0]/[N1]`
- In `WeakBases.lean` and `CubeInterior.lean`, four vertex separations use tiny finite applicative magmas (`M2`, `M3`, `M_SB`, `M_SBCWJ` of orders `2` and `3`), whereas `no_W_in_SBI` and `no_B_in_SCWTI` relied exclusively on syntactic invariants (`NoW_SBI`, `NoLinRightNest`).
- **Exact Census (`probe_leanski_2602_2605_2612.py [1B]`):** Fixing `I = 0` (`0 * x = x`, without loss of generality) and exhaustively enumerating ALL `4` order-2 magmas and ALL `729` order-3 magmas (`733` total):
  - **`0 / 733` separate `{S, B, I}` from `W`:** all `2` order-2 and all `8` order-3 magmas admitting `{S, B, I}` ALREADY contain a `W`-element inside the submagma generated by `{S, B, I}`!
  - **`0 / 733` separate `{S, C, W, T, I}` from `B`!**
- **Honest Non-Collision Check with Laver Tables (`definition#79` / `opus_strike02_shtuka_laver_tensor`) `[N0]`:** Laver tables `A_1, A_2, A_3` satisfy left-distributivity `x*(y*z) = (x*y)*(x*z)` and their opposites `A_n^op` satisfy right-distributivity `(x*y)*z = (x*z)*(y*z)` (the uncurried `S`-law). Exact verification confirms **`S_in_A_n = []` and `S_in_A_n^op = []`** for `n = 1, 2, 3`: currying right-distributivity into an `S`-combinator requires a *left* identity, whereas `A_n^op` has only a *right* identity (`N - 1`). Clean negative collision logged (zero forced parallels).

#### Discovery 1C — Exact Three-Regime `BCKW` Phase Transition by Contraction Budget `#W` `[N0]/[N1]`
For any `BCKW` term `t`, let `#W(t)` be the count of `W` atoms. Under `B, C, I`, `Delta(#W) = 0`; under `K`, `Delta(#W) <= 0`; under `W f x -> f x x`, **`Delta(#W) = #W(x) - 1`**. This single exact identity forces a sharp three-regime phase transition:
1. **`#W <= 1` (Strictly Strongly Normalizing):** The sole `W`-redex has `#W(x) = 0`, so `Delta(#W) = -1`, dropping permanently into affine `BCK` (which is strongly normalizing). No loop or self-interpreter is possible.
2. **`#W = 2` (Conserved `#W <= 2` YET Turing-Complete / Universal!):** Any `W`-redex inside a term with `#W <= 2` has `#W(x) <= 1`, so `Delta(#W) <= 0` — **`#W(t) <= 2` is an exact reduction invariant!** Yet `#W = 2` is **already universal**: the explicit ping-pong state cloner `ToChurch := lam n f x. W H (Pair W (Pair H f)) n x` (with `H` pure linear `BCKI`, `#W(H) = 0`, `#W(ToChurch) = 2`) converts every Scott numeral `n` into Church numeral `f^n x` in exact `120n + 9` steps (`n >= 1`, verified for `n = 0..6`) while strictly conserving `max_W = 2` at every intermediate step! The same ping-pong pattern compiles the entire `paper-ski-in-ski` self-interpreter with **exactly `2` `W` atoms**, refuting any literal `>= 7` `W`-atom reading of `bckw_census.py` Claim 3!
3. **`#W = 3` (Unbounded `#W` Growth):** `W I (Pair W W) -> (Pair W W)(Pair W W)` increases `#W` from `3 -> 4` in 2 steps (`Delta(#W) = 2 - 1 = +1`), breaking `#W` conservation.

### SOP-27 T1–T4 Sieve (Portal 1)
- **T1 (Statement Integrity):** `SFBasis.lean`, `WeakBases.lean`, `CubeInterior.lean` are constructively sound; `paper-ski-in-ski/bckw_census.py` Claim 3 conflates *per-component affine abstraction occurrences* (`7`) with *minimum `W` atoms in general `BCKW`* (`2`).
- **T2–T3 (Confounder / Representation Artifact):** `F S F` refutes the extensional heuristic that a constant-`F` combinator cannot be a basis; `S (S F)` refutes the opposite heuristic that exposing live `F` suffices for basis completeness.
- **T4 (True Bedrock):** Intensional self-factorization (`F S F`), the `SafeSSF` non-atomic left-child obstruction (`S (S F)`), and the `Delta(#W) = #W(x) - 1` `BCKW` conservation threshold at `#W = 2`.

---

## 3. Portal 2 — `arXiv:2602.00361v2` (*Quantum Generator Kernels*)

### Stage A — Author's Own Terms `[N0]`
- QGK embeds `x in R^d` into `eta` qubits (`N = 2^eta`) via a single matrix exponential `U_phi(x) = exp(-i sum_{j=1}^g phi_j(x) H_j)` on fixed `|Psi> = H^(x eta)|0>^(x eta)`, where `phi(x) = Wx + b` is learned via Kernel Target Alignment (KTA) and `{H_j}_{j=1}^g` partitions the `4^eta - 1` generalized Gell–Mann basis of `su(2^eta)` into `g = 3*2^eta - 6*(eta mod 2) + 3` Variational Generator Groups (VGGs) of size `Gamma_eta` (`Eqs 1–5, 16`).
- Core theoretical claims: (i) Section 3: unitary encoding exposes `4^eta - 1` directions vs. `2^(eta+1) - 1` for amplitude encoding; (ii) Proposition D.1 / F.1 / F.3: strict partition preserves linear independence of VGGs; (iii) Theorem F.5 (`Eqs 27–30`) & Appendix G (`Eqs 35–36`): two-sided rank-aware expressibility bounds on `E_act(K) = D_KL(lambda_+(K) || (1/r) 1)`; (iv) Theorems H.4–H.5 (`Eqs 43–46`): classical QGK simulation `O(4^eta + n gamma g^2 + n 8^eta + n^2 2^eta)` beats classical kernels `O(n^2 d)` for `eta <= 5` (`gamma = 1, n = 10d`) or `gamma > (2 + sqrt(4 + 2^eta))/3`.

### Stage B — Bare Operators & Exact Mathematical Defects (FOUR Independent Findings!)

#### Defect 2A — Exact Pure-Algebraic Empty-Interval Contradiction in Eq. `(35)` `[N0]/[N1]`
Appendix G Eq. `(35)` asserts, for fixed constants `c1', c2' > 0`, rank `r = rank(K_{W,b})`, and group weights `m_i(W) = |G_i| ||W_{i,:}||_2^2`:
$$\frac{c_1'}{r}\frac{\sum_i |G_i|\|W_{i,:}\|_2^2}{\left(\sum_i \sqrt{|G_i|}\|W_{i,:}\|_2\right)^2} \;\le\; \mathcal{E}_{\mathrm{act}}(\mathbf{K}_{W,b}) \;\le\; c_2'\frac{\sum_i |G_i|^2 \|W_{i,:}\|_2^4}{\sum_i |G_i|\|W_{i,:}\|_2^2}.$$
Under uniform scaling `W -> s W` (`s > 0`, balanced groups `|G_i| = Gamma`, uniform row norms `||W_{i,:}||_2 = s`):
- **LHS is scale-invariant (`s^2 / s^2 = 1`):** `LHS = c1' / (r g)`.
- **RHS scales quadratically (`s^4 / s^2 = s^2`):** `RHS = c2' Gamma s^2 -> 0` as `s -> 0+`.
- **Contradiction `[N0]`:** For every `0 < s < sqrt(c1' / (c2' r g Gamma))`, **`LHS > RHS` (empty interval!)** — verified explicitly in `probe_leanski_2602_2605_2612.py [2B]` (e.g., at `eta = 4, c1' = 1, c2' = 100, s = 1/6528002`: `LHS = 1/13056 > RHS = 125/10653702528001`).
- **180-Degree Inverted Physics:** As `s -> 0+`, `U_{sWx+b} -> U_b` (constant state), so `K_{sW,b} = 1 1^T + O(s^2)` collapses toward rank-1 mass concentration `lambda_1 -> 1`, driving **`E_act(K_{sW,b}) -> log r` (its MAXIMUM)** while the claimed upper bound `c2' Gamma s^2 -> 0`! The "proof sketch" in Theorem F.5 misapplies Pinsker's inequality (which bounds KL from *below* by `L_1^2`, not from above) and conflates generator variance `propto s^2` with spectral spikes.

#### Defect 2B — Two-Sided Exact Refutation of Theorem F.5 (`Eqs 27–30`) `[N0]/[N1]`
1. **Lower-Bound Counterexample:** Take `eta = 1`, `g = 3`, `phi(x_1) = (0,0,0)` (`|+>`) and `phi(x_2) = (0,0,pi/2)` (`exp(-i (pi/2) sigma_z)|+> = -i|->`). Exact rational inner product `<+|-> = 0` yields `K = I_2`, `r = 2`, `lambda_+ = (1/2, 1/2)`, hence **`E_act(K) = 0 < c1 / 6` for ALL `c1 > 0`** (and trivially at `r = 1` for any constant bounded distribution: `K = 1 1^T => E_act = 0 < c1 / g`).
2. **Upper-Bound Counterexample at `Gamma_eta = 1` (`g = 4^eta - 1`):** Eq. `(29)` claims `E_act(K) <= c2 * 1 = O(1)` independent of `eta`. Yet for `r = 4^eta` inputs drawn from `[-eps, eps]^g` with `eps -> 0+`, the PSD Gram family `K_r(eps) = (1 - eps) 1_r 1_r^T + eps I_r` has `lambda_1 = 1 - (r-1)eps/r` and `lambda_{2..r} = eps/r`. With exact rational Taylor proof `e^2 < 8 => ln(2) > 2/3` and `eps = 1/r^2`, `probe_leanski_2602_2605_2612.py [2B]` proves:
   $$\mathcal{E}_{\mathrm{act}}(K_r(1/r^2)) > \left(1 - \frac{1}{r^2}\right)\frac{2(2\eta - 1)}{3} - \frac{2(r-1)^2}{r^3} \;\xrightarrow{\eta \to \infty}\; +\infty$$
   (exceeding `1, 4, 9, 20` at `eta = 2, 4, 8, 16`), directly refuting `E_act = O(1)`.

#### Defect 2C — Exact Cartan Stabilizer Collapse (`(2^eta - 1)/(2^eta + 1) -> 100%`) Refuting Section 3's `4^eta - 1` DOF Claim `[N0]/[N1]`
- First, the Jacobsthal grouping identity `4^eta - 1 = Gamma_eta * g_eta` with `Gamma_eta = (2^eta - (-1)^eta)/3` and `g_eta = 3(2^eta + (-1)^eta)` is **verified exact** for all `eta >= 1` (`[N0]`).
- However, Section 3's core motivation — that unitary encodings on `su(2^eta)` expose `4^eta - 1` degrees of freedom compared to `2^(eta+1) - 1` for amplitude encoding — fails on QGK's pure-state fidelity kernel `k(x, x') = |<Psi| U^dagger(x') U(x) |Psi>|^2` evaluated on a **fixed initial state `|Psi>`**:
  - Embedded states `rho(x) = U(x)|Psi><Psi|U^dagger(x)` live on the symmetric space `CP^(N-1) = SU(N) / S(U(1) x U(N-1))`, whose real manifold dimension is **`2N - 2 = 2^(eta+1) - 2`** — identical to amplitude encoding up to global phase!
  - By the Cartan decomposition `su(N) = k_|Psi> (+) m_|Psi>`, the stabilizer subalgebra `k_|Psi>` (`H|Psi> proportional to |Psi>`) has exact dimension **`(N - 1)^2 = (2^eta - 1)^2`**. Exact Gaussian elimination over `Q` (`probe_leanski_2602_2605_2612.py [2A]`) confirms `rank(d psi_0) = 2, 6, 14` (`2N - 2`) and `nullity = 1, 9, 49` (`(N - 1)^2`) for `eta = 1, 2, 3`.
  - The first-order dead fraction of `su(2^eta)` is **`(2^eta - 1)/(2^eta + 1)`** (`3/5` at `eta=2`, `7/9` at `eta=3`, `15/17 = 88.2%` at `eta=4`, `31/33 = 93.9%` at `eta=5`, `-> 100%`).
  - Even after Jacobsthal VGG compression (`g_eta = 3*2^eta +- 3`), **`g_eta > 2^(eta+1) - 2` for every `eta >= 1`**, guaranteeing at least `g_eta - (2N - 2)` linearly redundant VGG directions at first order (`1/3` for all odd `eta`, `21/51 = 7/17` at `eta=4`, `69/195 = 23/65` at `eta=6`).
  - Crucially, the Veronese map `|psi> |-> |psi><psi|` spans the exact same `4^eta`-dimensional Hermitian space for **plain amplitude encoding** (`2N - 2` parameters, `O(N)` cost) with zero `O(8^eta)` matrix exponential!

#### Defect 2D — Apples-to-Oranges Complexity Confounder in Lemma H.2 & Theorems H.4–H.5 `[N0]/[N1]`
- QGK's `O(n^2 2^eta)` Gram matrix beats raw classical `O(n^2 d)` solely because `2^eta < d = gamma g`.
- A **classical `2^eta`-dimensional quadratic fidelity kernel** `k(x, x') = |<W_tilde x, W_tilde x'>|^2` (`W_tilde in C^(2^eta x d)`) achieves the **identical rank ceiling `4^eta`** at cost `O(n d 2^eta + n^2 2^eta)` — **strictly dominating QGK** (`O(4^eta + n d g + n 8^eta + n^2 2^eta)`) on every benchmark (`probe_leanski_2602_2605_2612.py [2C]`: saves `315,360,256` ops on MNIST and `309,760,256` ops on CIFAR-10 by eliminating the `O(n 8^eta)` matrix exponential and `g > 2^eta` overhead!).
- Meanwhile, on quantum hardware (Table 3), compiling generic `exp(-i sum phi_j H_j)` at `eta = 4` takes `1,321` depth / `396` two-qubit gates (scaling `Omega(4^eta)`), whereas "state compilation" presupposes classically computing `exp(-i H(x))|Psi>` first.

### SOP-27 T1–T4 Sieve & Cross-Collisions (Portal 2)
- **T1 (Proof Integrity):** **FAILED** on Theorem F.5 and Eq. `(35)` (both sides refuted; Eq. `(35)` algebraically self-contradictory). Proposition D.1 / F.1 / F.3 (column linear independence of disjoint `0/1` partition matrix) and Proposition G.1 (representer theorem for fixed `(W, b)`) are tautologically valid but do not carry the paper's main claims.
- **T2 (Confounder):** Complexity advantage in Theorems H.4–H.5 is a pure dimensionality-compression artifact (`2^eta` vs `d`), strictly beaten by classical `2^eta`-dim quadratic projection; Sec. 3's `4^eta - 1` DOF advantage is illusory on fixed-state fidelity kernels due to Cartan stabilizer collapse.
- **T4 (True Bedrock):** Only the **non-unitary / non-linear `exp(-i H(x))` inductive bias** (vs. classical linear/RBF kernels at matched `2^eta` rank) remains as an empirical question, completely stripped of its broken theoretical bounds.
- **Cross-Collision:** Directly collides with our `LPI-448` / Cartan symmetric-space decomposition discipline (quotienting by stabilizer `k` before counting effective parameter dimension!).

---

## 4. Portal 3 — `arXiv:2605.15284v2` (*Tadpole: Autoencoders as Foundation Models for 3D PDEs with Online Learning*)

### Stage A — Author's Own Terms `[N0]`
- Tadpole pre-trains a P3D hybrid Conv+Transformer VAE (with adversarial discriminator, no skip connections, bottleneck compression `16/8/4` for S/B/L) on single-channel `64^3` random crops generated on-the-fly (`~202 TB` equivalent) by `TorchFSM` (GPU Fourier pseudo-spectral ETDRK2/4 solver) across 7 unconstrained semi-linear 3D PDEs (`Diffusion`, `Hyper-Diffusion`, `Burgers`, `KdV`, `KS`, `Fisher-KPP`, `Swift-Hohenberg`, Table 11).
- Downstream dynamics fine-tuning (`Tadpole-DFT`) freezes the backbone, adds LoRA adapters to encoder/decoder, re-introduces scalar-gated (`gamma`) skip connections, and inserts a lightweight latent transformer `S` across all state channels. Evaluated on 3D turbulent flows (`Iso`, `TBL`, `TCF`, `MHD`) via enstrophy-spectrum error (`NRMSEES`) and pixel `NRMSE`.

### Stage B — Bare Operators & Physical/Mathematical Obstructions

#### Discovery 3A — Exact 3D Kolmogorov UV-Enstrophy vs. IR-Energy Split (Explaining `Latent Dynamics` 26x–80x Blow-Up & Skip-Connection `68%` Drop) `[N0]/[N1]`
- Pre-training minimizes flat pixel `L^2` (`sum_k |u_hat(k) - u_hat*(k)|^2`, weight `1`) through a spatial downsampling bottleneck with wavenumber cutoff `k_c = K / s_axis`, while downstream turbulence evaluation (`NRMSEES`) weights Fourier shells by **`||k||_2^2`** (enstrophy `Z = (1/2) sum ||k||^2 |u_hat(k)|^2`).
- For 3D Kolmogorov inertial scaling `E(k) ~ k^(-5/3)` on `[1, K]` with downsampling `s_axis = 8` (`probe_leanski_2602_2605_2612.py [3A]`):
  - At `K = 64, k_c = 8`: **`E_UV / E_tot = 1/5` (`20.0%`)**, whereas **`Z_UV / Z_tot = 16/17` (`94.1%`)** (`80/17 ~ 4.7x` amplification).
  - At `K = 512, k_c = 64`: **`E_UV / E_tot = 1/21` (`4.76%`)**, whereas **`Z_UV / Z_tot = 256/273` (`93.77%`)** (**`256/13 ~ 19.7x` amplification!**).
- **Exact Structural Explanation of Three Tadpole Anomalies:**
  1. **Why pure `Latent Dynamics` blows up `26x` (`69.12` vs `2.64` NRMSEES on TBL; `80x` at step 1: `51.84` vs `0.65`) while pixel NRMSE stays `11.30`:** The bottleneck discards `~94%` of UV enstrophy phase; the adversarial decoder hallucinates plausible UV amplitudes without deterministic triadic phase evolution `d_t u_hat(k) = -i sum_{p+q=k} (u_hat(p).q) u_hat(q)` (Mori–Zwanzig subgrid non-commutativity `Pi_{<=k_c} o Phi_dt != Phi_dt^lat o Pi_{<=k_c}`).
  2. **Why scalar-gated skip connections drop NRMSEES by `68%` at near-zero parameter cost (Fig. 8):** They restore the UV identity transport channel bypassing the low-pass bottleneck.
  3. **Why LoRA rank dominates `S` capacity on `NRMSEES`, whereas `S` matters more on pixel NRMSE (Sec. 5.3 & App. A.5):** `S` lives *inside* the low-pass bottleneck (governing IR cross-channel coupling), while LoRA modifies the high-resolution conv layers *outside* the bottleneck (governing UV local differential transport!).

#### Discovery 3B — Exact 3D Helmholtz–Hodge Leray Projection Obstruction (`div u = 0`) `[N0]/[N1]`
- All 7 pre-training PDEs lack divergence-free constraints (`div u = 0`, `div B = 0`), and pre-training processes single channels independently (`[B*C, 1, 64^3]`).
- Yet for incompressible Navier–Stokes (`Iso`, `TBL`, `TCF`) and MHD, the Leray–Helmholtz projection `P_ij(k) = delta_ij - k_i k_j / ||k||^2` is **inherently cross-channel**. Exact rational verification (`probe_leanski_2602_2605_2612.py [3B]`) gives `P^2 = P`, `Tr(P) = ||P||_F^2 = 2`, with **exact off-diagonal Frobenius energy share `1/3` at `k = (1,1,1)` (`1/4` at `(1,1,0)` and `(1,2,3)`)**.
- Consequently, any channel-separable decoder error `e = (1, 0, 0)` on a divergence-free mode `u_hat(1,1,1) = (1, -1, 0)` injects **`1/3` of its error energy directly into unphysical non-zero divergence `div u != 0`**. Removing `S` (the sole cross-channel module in Tadpole-DFT) makes the network 100% channel-separable, explaining the observed `4x` error explosion in Fig. 8.

#### Discovery 3C — Hidden Appendix A.6 Benchmark Confounders & `1-PDE` Spectral Blow-Up `[N0]`
Exact rational audit (`probe_leanski_2602_2605_2612.py [3C]`) exposes three critical anomalies downplayed or omitted from the main-text figures:
1. **`Tadpole-B-FPFT` (`5.81`) is WORSE than `Tadpole-B-Scratch` (`5.18`)** on TBL 10-step NRMSEES (Table 3) — proving naive autoencoder pre-training can actually *hurt* dynamics fine-tuning without LoRA's frozen-basis regularization!
2. **`Swin3D` trained from scratch (`50.3M`) BEATS EVERY SINGLE Tadpole variant** on physical-space pixel NRMSE on **BOTH** TBL (`3.29` vs best Tadpole `3.68`, Table 4) **AND** Iso (`15.43` vs best Tadpole `16.50`, Table 6), and beats `Tadpole-B-LoRA-32` (`3.16 < 3.37`) on TBL NRMSEES (Table 3) — yet `Swin3D` was excluded from main-text Fig. 5!
3. **`1-PDE` (KS-only) Zero-Shot Blow-Up (`112.36` vs `3.35` for 3 PDEs on Iso = `33.5x`, Table 2):** Driven by KS's narrowband instability peak `k_* = 1/sqrt(2)` on `L = 64` and value range `[-25, 25]` (Table 12) vs. broadband `k^(-5/3)` turbulence.

### SOP-27 T1–T4 Sieve & Cross-Collisions (Portal 3)
- **T1–T2 (Benchmark Selection / Confounder):** Main-text Fig. 5 omits `Swin3D` (scratch), overstating Tadpole's physics-space dominance; `Tadpole-DFT` gains are strongly confounded between P3D architecture + LoRA freeze + skip re-introduction vs. autoencoder pre-training itself (since FPFT underperforms scratch on TBL).
- **T3–T4 (True Bedrock):** Autoencoder bottlenecks are structurally incompatible with UV-dominated enstrophy dynamics (`94%` UV phase loss) and nonlocal Helmholtz–Hodge constraints (`1/3` cross-channel Leray share) unless bypassed by skip connections + cross-channel latent coupling `S`.
- **Cross-Collision:** Direct operator link to our `LPI-467` / `LPI-469` / `NavierStokes.lean` incompressible fluid operator track and `portal:P010` / `LPI-361b` Helmholtz–Hodge decomposition track!

---

## 5. Portal 4 — `arXiv:2612.44397v1#S5.SS1` + Full Paper (*ReDAPT: Recurrent Depth Adaptation for Large Reasoning Models*)

### Stage A — Author's Own Terms `[N0]`
- ReDAPT converts post-trained reasoning LLMs (`Qwen3-1.7B/4B/8B/30B-A3B`, `OLMo-3-7B-Think`, `Ministral-3-8B-Reasoning`) into 3-pass looped transformers using `LoopRes` (`prelude P -> 3 shared passes of 2-block core F(h, B_{s-1}; W, phi_s) -> coda C(Read(h, B_2, B_3))`, Eq. `1–2, 16`), trained via Stage 1 SFT (`6k–12k` steps) followed by Stage 2 Direct On-Policy Distillation (`DOPD`, Eq. `3–4`: tilted target `q` over top-16 student tokens `K` + lumped tail `bot` with `r(bot)=0`, `r(v) = log T^+(v) - log T^-(v)`, squared log-ratio loss `ell(theta)`).
- **Section 5.1 (`#S5.SS1`) Core Empirical Discovery:** Applying OPD directly to the converted 3-pass model **collapses accuracy to `0.07%` (4B) and `1.46%` (8B)** (vs. `67.47%` / `69.72%` non-recurrent OPD, Table 3a) and creates an inverted depth curve (`1-pass 36.49%/49.34% >> 2-pass 7.92%/35.14% >> 3-pass 0.07%/1.46%`, Table 3b), with activation ratio `A_3/A_1 = 0.74` (Table 4). Adding Stage 1 SFT inverts the depth curve (`1-pass 0.17%/0.07% << 3-pass 67.22%/72.99%`), flips `A_3/A_1` to `1.14`, and enables SFT+OPD to reach `73.96%` / `80.00%` (`70.04%` / `76.54%` 5-benchmark avg, Table 1).
- **Section 5.3 Anomaly (Table 6):** Updating ONLY Pass 2 to OPD weights (`010`) **beats updating all 3 passes (`111`) on 4 of 5 benchmarks** (Qwen3-4B: AIME25 `79.06` vs `76.35`, AIME26 `83.65` vs `82.71`, HMMT25 `63.23` vs `62.81`, LCB v6 `60.50` vs `60.11`).

### Stage B — Bare Operators & Exact Algebraic Mechanism

#### Discovery 4A — Exact Algebraic Proof of the Section 5.1 OPD-Only Loop Collapse (`0.07%` / `1.46%`) `[N0]/[N1]`
The paper documents Section 5.1 empirically without deriving the exact gradient obstruction from Eq. `(3)–(4)`. Differentiating Eq. `(4)` through the softmax logits `z_v` at `p_theta = b` (using Eq. `(7)`):
$$-\frac{\partial \ell_{\mathrm{DOPD}}}{\partial z_v}\bigg|_{p_\theta = b} = \begin{cases} \dfrac{b(v)}{m_b}\Bigl(r(v) - \sum_{u \in K} b(u) r(u)\Bigr), & v \in K = \mathrm{Top}_{16}(b), \\[6pt] \mathbf{0} \;\text{ (no individual signal; lumped in }\bot\text{ with } r(\bot)=0\text{)}, & v \notin K. \end{cases}$$
Compare against Stage-1 SFT cross-entropy on a ground-truth token `v*`: $-\partial \ell_{\mathrm{SFT}} / \partial z_{v^*} = 1 - b(v^*)$:
1. **Hard Support-Truncation Wall (`v* not in Top_16(b)`):** At 3-pass conversion, uniform `LoopRes` readout drops `B_1`, jumping next-token loss by **`+0.817` nats/token** (net `+0.672` nats/token, Table 8 — multiplying perplexity by `~1.96x` per token and pushing true reasoning tokens `v*` out of `Top_16(b)`). For every `v* not in Top_16(b)`, **DOPD's individual restoring gradient is IDENTICALLY ZERO**, whereas SFT supplies restoring gradient `1 - b(v*) -> 1`!
2. **Proportional Probability Suppression (`v* in Top_16(b)` with small `b(v*)`):** Even when `v*` barely stays inside `Top_16(b)` (e.g., `b(v*) = 1/1000, r(v*) = +5, m_b = 4/5`), `probe_leanski_2602_2605_2612.py [4A]` verifies `g_DOPD(v*) = 999/160000` vs `g_SFT(v*) = 999/1000` — an exact **`160x` restoring-gradient suppression**!
3. **Why OPD-Only Actively Makes `B_3` Harmful (`+0.145 -> -0.040` nats/token, Table 8):** Because on-policy rollouts from the corrupted 3-pass student drift off the teacher-anchor support (`T^+` and `T^-` evaluated on garbled prefixes), the shared gradient `g = g_1 + g_2 + g_3` cannot route `B_1` through `B_2 -> B_3`; instead it suppresses pass-3's readout contribution (`A_3/A_1` stuck at `0.74`, `B_3` gain flips negative `-0.040`).

#### Discovery 4B — Exact Table 9 Submodular Collapse & Dual-Path Bottleneck Explaining `010 > 111` (Table 6) `[N0]/[N1]`
Exact rational analysis of Table 9 (`probe_leanski_2602_2605_2612.py [4B]`) exposes the exact interference geometry of weight-tied OPD updates `g = g_1 + g_2 + g_3`:
- **Pass-1 Marginal Collapse:** Updating Pass 1 alone (`000 -> 100`) lowers cached OPD loss by `8.64` (4B) / `7.80` (8B); once Passes 2–3 are updated (`011 -> 111`), Pass 1's marginal drop collapses to **`1.86` (4B, `144/31 ~ 4.65x` collapse)** and **`0.81` (8B, `260/27 ~ 9.63x` collapse)**!
- **Pass 2–3 Submodular Redundancy:** `(L_000 - L_010) + (L_000 - L_001) - (L_000 - L_011)` equals **`19.32` (`24.21%` of `I`) at 4B** and **`22.56` (`27.58%` of `I`) at 8B**, with second-order cross-interaction `K = 21.53` (4B) / `24.43` (8B).
- **Why Pass 2 (`010`) Beats All-3 (`111`) on 4/5 Benchmarks:** In the LoopRes DAG (`Eq. 1–2, 8`), Pass 1 has no direct readout (`g_1 = U_1^T J_2^T w_2`), while Pass 3 has no downstream recurrence (`g_3 = U_3^T R_3^T a`) and acts purely as cached-prefix logit calibration (largest cached loss drop `57.63`, hurting OOD generalization when merged into `W`). **Pass 2 (`B_2`) is the unique dual-path bottleneck** feeding BOTH `Read` directly (`R_2`) AND Pass 3 recurrently (`J_3^T R_3^T`), exhibiting **exact super-additive synergy** in Table 10a (`G_11 = 15.94 > G_10 + G_01 = 11.42` at 4B; `17.71 > 11.66` at 8B; cosine `+0.67` / `+0.74`).

#### Discovery 4C — Exact Theorem A.2 Vacuity Threshold & Proposition A.1 T2 Confounder `[N0]/[N1]`
1. **Theorem A.2 Vacuity (`probe_leanski_2602_2605_2612.py [4C]`):** Setting `epsilon = 0` in Theorem A.2 Eq. `(9)` simplifies algebraically to `(I_2 + I_3)/I >= (1 - tau/gamma)/(1 - tau^2)`. While exact and sharp at `gamma = 1` (`1/(1 + tau)`), it hits `0` at `gamma = tau` and becomes **strictly negative (vacuous)** for all **`gamma < tau`** (e.g., `tau = 1/2, gamma = 1/3 => RHS = -2/3`), while finite step smoothness `epsilon = L/G` already degrades the bound to `53.3%`/`48.3%` vs. actual `89.17%`/`90.46%`.
2. **Proposition A.1 / Table 8 Frozen-Coda T2 Confounder:** Proposition A.1 compares exit 3 against a per-window Bayes oracle over earlier exits `{1, 2, *}` while **holding the 3-pass-trained readout `(q, c, g)` and coda `C` frozen**. Because SFT trained `(q, c, g, C)` exclusively on `(h, B_2, B_3)` (which simultaneously collapsed 1-pass accuracy from `49.34%` to `0.07%` in Table 3b!), the Table 8 oracle gap `Gamma = +0.025/+0.035` is confounded by readout co-adaptation rather than isolating pure information gain of `B_3` (unlike Table 1's non-recurrent SFT+OPD control, which genuinely verifies recurrence gain: `76.54%` vs `70.34%` at 8B).

### SOP-27 T1–T4 Sieve & Cross-Collisions (Portal 4)
- **T1–T2:** Theorem A.2 is algebraically sound but vacuous for `gamma < tau`; Proposition A.1 is readout-co-adaptation confounded; Table 1's non-recurrent SFT+OPD baseline IS a clean control confirming real looped-depth reasoning gains.
- **T4 (True Bedrock):** (i) Top-`K` zero-reward tail truncation (`r(bot)=0`) + probability weighting (`b(v)/m_b`) mathematically blocks on-policy distillation from crossing distribution-shift barriers at loop conversion; (ii) weight-tied updates suffer destructive pass-1/pass-3 interference around the unique pass-`(T-1)` dual-path bottleneck.
- **Cross-Collision:** Direct typed match to `portal:P191` (`MoLT` / `AttnRes` depth-attention), `portal:P236` (`dlouapre/looped-transformers`), and `portal:P205` (`arXiv:2611.30325v1` Verifiable On-Policy Distillation `VOPD`) — `LoopRes`'s Eq. `(16)` `Read` is literally depth-axis `AttnRes` over recurrent pass states!

---

## 6. Cross-Portal Structural Synthesis

Two deep bare-operator laws recur across these seemingly unrelated portals:
1. **Projected-Support Blindness (`Portal 2` × `Portal 3` × `Portal 4`):** Whenever an optimization or representation operator projects onto a restricted subspace before measuring the downstream functional — fixed-state Cartan quotient `su(N) -> CP^(N-1)` (`P2`: `88%–99%` first-order dead subspace), low-pass spatial bottleneck before UV-weighted enstrophy (`P3`: `94%` UV phase destruction + `1/3` Leray divergence violation), or top-16 student support truncation with `r(bot)=0` before off-support loop adaptation (`P4`: exact `0` restoring gradient off-support) — **gradient/representational capacity vanishes orthogonally to the true task geometry**, producing catastrophic collapse (`E_act` inversion, `Latent Dynamics` `69.12` blow-up, `OPD-only` `0.07%` collapse) unless bypassed (direct tangent parameterization `m_|Psi>`, skip connections + cross-channel `S`, off-policy mode-covering SFT).
2. **Exact Conservation Thresholds Separating Trivially Bounded from Universal Regimes (`Portal 1`):** Both in `{S, F}` single-combinator bases (`S (S F)` conserving `SafeSSF` vs. `F S F` breaking extensionality via 1-step `F` extraction) and in `BCKW` (`#W <= 1` SN vs. `#W = 2` conserving `#W <= 2` yet achieving full Turing universality via ping-pong cloning), exact syntactic invariants pinch off the exact razor edge between normalization/non-universality and universality.

---

## 7. `SOP-22b` Forward Unlock Horizon (`U-1` – `U-5`)

- **`U-1` (`ESCALATE_TO_PROVER`, Portal 1 — Size-3 `{S, F}` Classification + `SafeSSF` Theorem):** Mechanize the complete `16 / 16` size-3 `{S, F}` single-combinator basis theorem (`6` explicit basis witnesses including `F S F` + `10` non-basis conservation proofs including `SafeSSF_NoAtom` for `S (S F)`) as a pure-`Init` constructive Lean 4 study (`{propext, Quot.sound}` only, zero overlap with `sigilante/lean-ski`).
- **`U-2` (`ESCALATE_TO_PROVER`, Portal 1 — Exact `#W = 2` Conserved-Yet-Universal `BCKW` Phase Transition & Order-3 Magma Obstruction):** Mechanize the `Delta(#W) = #W(x) - 1` conservation law, `#W <= 1` strong normalization, explicit `#W = 2` universal ping-pong cloner (`ToChurch` / Turing-complete interpreter compiler using strictly `2` `W` atoms), and exhaustive `0/733` order-2/3 left-identity magma non-separability for `{S, B, I} vs W` and `{S, C, W, T, I} vs B` (and check order `4` via SAT/exact solver to find the *exact* minimal finite-magma separation order `>= 4` or prove none exists!).
- **`U-3` (`ESCALATE_TO_PROVER`, Portal 2 — Cartan Stabilizer Quotient & Theorem F.5 / Eq. `(35)` Counterexample Suite):** Formalize the exact Cartan tangent rank theorem `rank(d psi_0) = 2^(eta+1) - 2`, stabilizer nullity `(2^eta - 1)^2`, Jacobsthal VGG nullity lower bound `g_eta - (2^(eta+1) - 2) > 0`, and exact rational refutations of Eq. `(35)` (empty interval) and Theorem F.5 (both bounds), plus propose the **Cartan-Quotiented QGK** (restricting generators directly to the `(2N-2)`-dimensional orthogonal tangent space `m_|Psi>` to eliminate all `(N-1)^2` dead stabilizer directions!).
- **`U-4` (`RE_ENTER_PORTAL`, Portal 4 — Pass-Selective / Untied-LoRA OPD & Tail-Aware DOPD Fix):** Test two exact predictions on looped reasoning models (`portal:P191` / `portal:P236` / `portal:P205` stack): (i) **Pass-`(T-1)`-concentrated or per-pass untied LoRA OPD** (decoupling `g_1, g_2, g_3` so Pass 2's dual-path gain is not degraded by Pass 1 / Pass 3 interference — directly exploiting Table 6's `010 > 111` anomaly!); (ii) **Off-support teacher top-`k` union (`A = Top_16(b) U Top_16(T^+)`)** or small forward-KL anchor during loop conversion to eliminate the `r(bot) = 0` hard support wall without full 12k-step SFT!
- **`U-5` (`HOLD_NO_PR` / Coupled Fluid-Operator Track, Portal 3 — Spectral-Weighted & Leray-Projected Autoencoding):** Replace flat pixel `L^2` single-channel VAE pre-training with Sobolev `H^1` (enstrophy-weighted `1 + alpha ||k||^2`) loss + exact Fourier Leray projection layer `P_ij(k)` on multi-channel incompressible synthetic flows, closing both the `94%` UV phase bottleneck and the `1/3` cross-channel divergence obstruction.

---

## 8. Independent Exact Oracle Verification Receipt `[N0]`

- **Script:** `probe_leanski_2602_2605_2612.py` (standalone, zero shared code, strictly `int` & `fractions.Fraction`).
- **AST Hygiene Audit:** `float_literals=0`, `float_calls=0`, `bare_asserts=0`, `home_leaks=0`.
- **R4 3/3 Byte-Identical Execution:**
  - `python3 -I -B`: `95a21b65cb585f122a1b944abe41640ff771a30c516c544215a4c10bbf6e15a5`
  - `python3 -I -O -B`: `95a21b65cb585f122a1b944abe41640ff771a30c516c544215a4c10bbf6e15a5`
  - `python3 -I -B -W error`: `95a21b65cb585f122a1b944abe41640ff771a30c516c544215a4c10bbf6e15a5`
- **Total Explicit Exact Checks Passed:** **`17,760`** (`0` failures).
