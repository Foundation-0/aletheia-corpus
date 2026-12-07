# Portals 378–380 Excavation Report: `LuminaBench/solved-conjectures`, `arXiv:2611.37942v1` (`PocketRL`), & `kolinhuang0427/open-math-results` (`oeis-A360949`)

- **Worker:** `@scout-p378-380` | **Date (UTC):** `2026-12-03` | **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, public-only, zero CAPTCHA/paywall bypass, zero edits to shared ledgers)
- **Methodology:** Aletheia Laws 1–5; `SOP-9` (full branches/PRs), `SOP-10` (symmetric GitHub + HF author portfolios), `SOP-16` (historical corpus interposition), `SOP-17` (bounded disk-first artifacts), `SOP-18` (cycle-safe nested-link DAG), `SOP-19` (`Turn-0` 7-pillar domain-stripped interposition), `SOP-22` (`CS-31` forward-unlock horizon), `SOP-23` (upstream bug/axiom/vacuity catches)
- **Nested-Link DAG:** `$HOME/Projects/expedition/scratch/PORTAL_378_380_DAG.json` (`57` nodes: `3` depth-0, `29` depth-1, `25` depth-2; `54` edges; `acyclic: true`; `13` GitHub repos & `5` HF model families audited)

---

## 1. Executive Summary & Novelty / License Verdict (`Law 4`)

| Portal | Primary URL / Artifact | Public & License Status | Prior-Art / Novelty (`Law 4`) | Top Structural Discovery & Verification Result |
|---|---|---|---|---|
| **P378** | [`LuminaBench/solved-conjectures`](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/fourth-difference-log-convexity) (`fourth-difference-log-convexity`) | `isPrivate: false`, **`MIT`**, `1` branch (`main`), `0` PRs, `75` solves (`+65` since `Track S191`) | `N0` (upstream proof) + **`N1`** (3 `SOP-23` audit catches) | Proof & Lean `4.33.1` kernel are **sound** (2-ray positive invariant cone $(u_n, v_n)$ + deg-6/10 shifted-power polynomial positivity; `[propext, Classical.choice, Quot.sound]`, `verify.py` exit `0`), **but** catches 3 `SOP-23` bugs: mislabels `A005773` (directed animals) as "meander numbers", `build_repo.py` crashes on `32/75` DOI entries, and `verify_all.sh` leaves `Spec.lean` uncompiled/unbound. |
| **P379** | [`arXiv:2611.37942v1`](https://arxiv.org/html/2611.37942v1) + [`dualverse-ai/pocketrl`](https://github.com/dualverse-ai/pocketrl) | `CC BY 4.0` paper; `isPrivate: false`, **`Apache-2.0`** code & HF weights (`112★`) | **`N2`** (paper + `Apache-2.0` system vs `LoGRA`/`GaLore`/`Flora`/`FlashOptim`) | **ActGRA** (Halko QR activation-fitted gradient subspace $S = GQ$, `45.5%` vs `7.3%` random retention, Flora momentum transport) + **packed 4-bit stochastic `RoundingRemainder`** ($h(w)/16$ + `+8` carry, `2.5 B/weight`) + **zero-copy vLLM aliasing** cuts 7B RLVR memory `84%` (`113 -> 18 GiB`), directly colliding with `wc-spec` `P4`, `SiliTrain` `Track S214`, and `transverse-interp`. |
| **P380** | [`kolinhuang0427/open-math-results`](https://github.com/kolinhuang0427/open-math-results/tree/main/targets/oeis-A360949) (`oeis-A360949`) | `isPrivate: false`, **`licenseInfo: null` (NO LICENSE)**, `1` branch (`main`), `0` PRs, `385` targets | `N0` (upstream proof + Lean `4.36.0`) | **Legally quarantined from code vendoring (`license: null`)**, mathematically verified: 3-stage `A(x) = 1+2B(x) -> F_2[[x]]` even/odd split -> $y^2 C^2 + (1+y)C + 1 = 0$ matching Thue–Morse (`A161674`) via Frobenius $T(y^2)=T(y)^2$. `verify.py`, `check-check-3.py` pass exit `0`; `OeisA360949.lean` (`1,257L`, `4.36.0`) has `0` `sorry`/`native_decide`/custom axioms. |

---

## 2. Portal 378 — `LuminaBench/solved-conjectures/solves/fourth-difference-log-convexity`

### 2.1 Branch, PR & Symmetric Org Portfolio (`SOP-9`, `SOP-10`)
- **`LuminaBench/solved-conjectures`:** `isPrivate: false`, `MIT`, `22` stars, `1` fork, `1` branch (`main @ 9701aeb`), `0` PRs, `0` issues, **`75` solves** (all `Lean 4.33.1`; drivers: `gpt-6.2-astra` `72`, `unknown` `3`; referees: `gemini-4-neon-high` `55`, `claude-opus-5-5-high` `16`, `claude-opus-5-5-medium` `1`, `unknown` `3`; outcomes: `41` Proof, `19` Counterexample, `11` Disproved, `2` Disproof, `1` Family Theorem, `1` Exact Classification).
- **Delta vs `Track S191` (`main @ 7b767c50`):** Grew from `10` solves (`2026-11-28`) to **`75` solves (`+65`)**; `fourth-difference-log-convexity` verified `2026-12-02`.
- **`LuminaBench` Org Public GitHub (`5/5` `isPrivate: false`):** `solved-conjectures` (`MIT`, 22★), `formal-conjectures` (`Apache-2.0`, 0★; `2` branches: `main` & **`proof/green-75-alon`** `+104` commits ahead / `113` files, linked via `upstream.json` to `google-deepmind/formal-conjectures#8339`), `lumina-sfx` (`333★`, `other`), `lumina-taste` (`5★`, `other`), `lumina-physics` (`3★`, `other`).
- **`LuminaBench` Hugging Face:** `0` public models, datasets, spaces, or collections (`HTTP 404` on org page, `[]` on HF API).

### 2.2 Exact Mathematical Structure & Live Verification
- **Target Claim (Zhao, *Integers* 25 (2025) #A100, `doi:10.5281/zenodo.17535297`, Conjecture 1):** For $a_0=a_1=1$ and $(n+2)a_{n+2}=2(n+2)a_{n+1}+3n a_n$ ($n\ge 0$, OEIS `A005773`), $b_n = \Delta^4 a_n > 0$ and $H_n = b_n b_{n+2} - b_{n+1}^2 > 0$ for all $n \ge 3$ (sharp cutoff: $H_2 = -20 < 0, H_3 = 135, H_4 = 366$).
- **Exact Cone-Ray Operator (`Proof.lean` L22–130, `paper.tex` L22–70):** Defines ratio-error coordinates
  $$u_n = (6n+3)a_n - (2n+2)a_{n+1}, \qquad v_n = (2n+1)a_{n+1} - 6n a_n,$$
  with transition invariants $u_0=v_0=1$, $u_{n+1}=v_n$, $(n+2)v_{n+1}=3n u_n + 2n v_n$ proving $u_n, v_n \ge 0$ (`u_n + v_n > 0` via $3(a_n, a_{n+1}) = u_n(2n+1, 6n) + v_n(2n+2, 6n+3)$). Propagating the two boundary rays from $n = t+5$ ($t \ge 0$) across $6$ steps with denominator $T = \prod_{j=2}^6(n+j)$ renders $3T b_n = u_n X_0(t) + v_n Y_0(t)$ and $(3T)^2 H_n = C_{00}(t)u_n^2 + C_{01}(t)u_n v_n + C_{11}(t)v_n^2$, where $X_0, Y_0$ (deg `6`) and $C_{00}, C_{01}, C_{11}$ (deg `10`) have strictly positive integer coefficients in the shifted power basis $t \ge 0$.
- **Live Verification Executed:**
  - `python3 -I -B .../fourth-difference-log-convexity/verify.py`: **`PASS` (`exit 0`)** — checked `516` exact fourth differences (`Fraction`), `514` adjacent determinants ($H_2 = -20, H_3 = 135, H_4 = 366$), and `5` independent Newton forward expansions (`deg <= 12`, strictly nonnegative from index `5`, failing at `4`).
  - Whole-repo `75`-solve static audit (`audit_repos.py`): `0` `sorry`/`admit`/`native_decide`/`unsafe`, `0` SHA-256 mismatches in `verification.txt`, `0` `Spec.lean` vs `Proof.lean` `Prop` drift.
  - `aletheia audit-check .../Proof.lean --lean-audit --json`: `0` safety/leak/sorry/custom-axiom findings (`7` `LEAN4_NON_INIT_IMPORT` flags only, expected for Mathlib proofs).

### 2.3 Adversarial Audit & `SOP-23` Upstream Catches (`3` Verified Findings)
1. **Factual Sequence Mislabeling (`A005773` != "meander numbers"):** `fourth-difference-log-convexity/{meta.json,README.md,paper.tex,paper.pdf}` (and root `README.md`) title and describe `A005773` as *"the meander numbers"*. Both live OEIS `A005773` (*"Number of directed animals of size n (or directed n-ominoes in standard position)"*) and primary paper `zhao_z100.pdf` (p.1: *"symmetric Dyck paths of semilength 2n-1 with no peaks at even level"*) never use "meander" (OEIS meander numbers are `A005315`/`A005316`).
2. **`scripts/build_repo.py` Crashes on `32/75` Solves:** `build_repo.py:35-47,225,268` unconditionally require `meta["arxiv_id"]` and `meta["arxiv_url"]`, raising `ValueError` on all `32` Zenodo/DOI/journal solves (including `fourth-difference-log-convexity`, which uses `source_id`/`source_url`).
3. **`scripts/verify_all.sh` Decoupled from `Spec.lean`:** `verify_all.sh` compiles only `Proof.lean` and never executes `Spec.lean` or enforces formal type equality between `Spec.lean`'s `#check` proposition and `Proof.lean`'s `result`. While all `75/75` current entries match textually, the CI runner itself does not enforce spec lock.

---

## 3. Portal 379 — `arXiv:2611.37942v1` (*PocketRL: Training a 7B Language Model with Reinforcement Learning on One RTX 5090*)

### 3.1 Provenance, Depth-1→2 Graph & Author Portfolio (`SOP-9`, `SOP-10`, `SOP-18`)
- **Paper Metadata:** Stephen Chung & Wenyu Du (`DualverseAI`), `2026-11-27`, `CC BY 4.0` (`326,537 B` HTML). Extends autonomous research paper [`rstation.ai/problems/math_rlvr/papers/40/v1`](https://rstation.ai/problems/math_rlvr/papers/40/v1) (`2026-11-26T18:52:15Z`).
- **Official Code & Model Releases:**
  - GitHub: [`dualverse-ai/pocketrl`](https://github.com/dualverse-ai/pocketrl) (`isPrivate: false`, **`Apache-2.0`**, `112★`, `1` branch `main @ 82ffdcc`, `0` PRs; includes `Dr-GRPO-LICENSE.txt` + `THIRD_PARTY.md`).
  - Hugging Face: [`stephenchungmh/pocketrl`](https://huggingface.co/stephenchungmh/pocketrl) (`apache-2.0`, hosts `PocketRL-1.5B`, `PocketRL-7B`, `PocketRL-27B`).
- **Author/Org Portfolios (`DualverseAI` `16` public GitHub repos; `stephenchungmh` `5` HF repos; Wenyu Du `17` arXiv hits):**
  - `dualverse-ai`: `station` (`223★`, Apache-2.0), `station_data_v2` (Apache-2.0), `chorus` (`arXiv:2611.23386`, Apache-2.0), `lowbit-ngram` (`arXiv:2610.31646`, Apache-2.0), `copyloop` (Apache-2.0), `rstation-agent`, `rstation-record`, `tenth_discriminant`, `strong_regular_graph`, `modded-nanogpt` (MIT).
  - HF `stephenchungmh`: `thinker_{r1_5b,q1_5b,r7b}` (`MIT`, `arXiv:2505.21097`), `chorus` (`apache-2.0`), `pocketrl` (`apache-2.0`).

### 3.2 Exact Operators, Benchmarks & Hidden `rStation` Discovery
1. **ActGRA (`pocketrl/actgra.py` L110–365, Prop. 1–3 & App. A.3):**
   - For linear layer $W \in \mathbb{R}^{d \times k}$ ($G = \sum_t g_t x_t^\top$), fits $Q \in \mathbb{R}^{k \times r}$ ($r=128$, refit every $T=8$ updates) via Halko randomized range finder on unpadded activation sketch $Z = \frac{1}{\sqrt{N}}\Omega X_{\mathrm{fit}} + 10^{-3}\bar{n}_{\mathrm{row}} \frac{\pm 1}{\sqrt{k}}$ followed by reduced QR $Z^\top = QR$ with positive diagonal sign fix (`actgra.py:121-125`).
   - Forward hook stores $x_{\mathrm{proj}} = X Q^\top$ (note row-oriented `basis`); backward hook accumulates $S = \nabla_Y^\top X_{\mathrm{proj}} \in \mathbb{R}^{d \times r}$ **without materializing dense $G$**.
   - Compressed `RowAdam` stores BF16 $M \in \mathbb{R}^{d \times r}$ and FP32 row-wise $v \in \mathbb{R}^d$; refit transports $M \leftarrow M Q_{\mathrm{old}}^\top Q_{\mathrm{new}}$ (`actgra.py:127-128`, Flora-style change-of-basis invariance proved in App. A.3).
   - **Gradient Retention:** Theory predicts $\mathbb{E}[\rho(Q)] = r/k$ for random (`7.35%`) vs concentration-bounded Prop. 2/3; empirically at $r=128$ (`1.5B`), ActGRA retains **`45.5%`** vs **`7.3%`** random (Pearson $r = 0.94$ between activation and gradient retention across `42` matrices).
2. **Packed 4-Bit Stochastic `RoundingRemainder` (`pocketrl/actgra.py` L18–87, Eq. 7):**
   - Keeps training & inference in shared BF16 (`2 B`) plus a nibble-packed signed 4-bit integer $n_t \in [-8, +7]$ in units of $\mathrm{half\_ulp}(w_t)/8 = h(w_t)/16$ (`0.5 B/weight`, `2.5 B` total).
   - Reconstructs chunkwise in FP32, adds lifted update $U Q^\top$, rounds to BF16, stochastically rounds residual `16(u_t - w_{t+1})/h(w_{t+1})`, and executes `+8` carry-propagation (`actgra.py:73-80`) to shift `rounded` by `2 * next_half_ulp` (`1 ULP`).
   - **Ablation (`1.5B` MATH-500 @ 500 steps):** Plain BF16 collapses (`60.9%`), whereas BF16 + 4-bit remainder (`69.05%`) matches 8-bit (`~69%`) and FP32 master weights.
3. **Zero-Copy Shared Weight Aliasing (`pocketrl/vllm_rollout.py` L58–120):**
   - Aliases trainer `nn.Parameter` views onto vLLM's fused `qkv_proj`/`gate_up_proj` storage (`torch.Tensor._make_subclass`) and frees vLLM KV cache via `release_rollout_memory()` before backward (`trainer.py:208`).
   - **Memory & Cost Results:** Cuts 7B persistent training memory by **`84%` (`113 GiB -> 18 GiB`)**; trains `Qwen2.5-Math-7B` (`500` Dr. GRPO updates) on **`1x RTX 5090` (`22.5 GiB` peak, `< 8h`, `$4.71`, `< 9%` of Oat/SimpleRL cost)** achieving **`79.9%` MATH-500 / `43.0%` 6-set avg@8** (vs `41.8%` LoGRA, `40.1%` Dense); scales `Qwen3.8-27B` onto `4x RTX 5090` (`27.6 GiB/GPU`, `94.3%` MATH-500, `$23.53` for 100 steps, `-77%` step cost).
4. **Origin `rStation` Finding & Code Catches:**
   - `rstation_p40.html` reveals an explicit **`+21.4 pp` (`95% CI [16.2, 26.8]`) prompt-elicitation dependence** on 7B (`253->395/500` Qwen math prompt vs `341->376/500` bare; `116/163` newly solved items were already solved by base bare).
   - **Code Scope / Bug Catches (`actgra.py`):** (i) `actgra.py:219,238` restricts projections strictly to `model.layers.*` `nn.Linear` + `.linear_attn.conv1d.weight`, raising `ValueError` on any non-1D parameter in custom architectures (e.g., `Inkling-2` `AttnRes`/`MsgGate` or MoE routers if not 1D); (ii) `actgra.py:52` assumes chunk start `1024 * width` is byte-aligned (safe when `1024` even, fragile if chunk stride changes).

### 3.3 Novelty (`N2`) & Direct Ties to `HALO`, `transverse-interp`, `SiliQuant`/`SiliTrain`, & `math0`
- **Novelty (`N2`):** Combining activation-QR range finder + gradient-free hook compression (`ActGRA`) + Flora momentum transport + nibble-packed stochastic carry remainder (`RoundingRemainder`) + single-copy vLLM weight aliasing for RLVR is genuinely `N2` over prior `LoGRA` (random sign sketch), `GaLore` (full-$G$ SVD), `Flora` (random projection), `FlashOptim` (nearest-rounded 8/16-bit error), and `QuZO` (zeroth-order 4-bit).
- **`wc-spec` (`ft-*` Lean 4.36.0 Prover):** **DIRECT UNLOCK (`Apache-2.0` compatible).** `wc-spec` `P4` (`gauge_whitened_lora.py`) projects LoRA updates into $\ker(Q_{\mathrm{keep}}^\top)$ via post-NS FP32 Double-GS; replacing LoRA's fixed rank-$r$ adapter with **Gauge-Whitened `ActGRA`** (QR over projected task activations $X_{\mathrm{task}}(I - Q_{\mathrm{keep}}Q_{\mathrm{keep}}^\top)$ + 4-bit remainder) unlocks full-rank cumulative RLVR updates inside `ker(Q_keep^T)` without memory blowup! **Obstruction (`NO_FORCED_BRIDGE`):** Unorthogonalized raw `ActGRA` aligns with the dominant anisotropic activation cone ($\kappa_{64} \sim 9.5\times 10^5$ measured in `transverse-interp`), risking general-capability drift unless projected orthogonal to $Q_{\mathrm{keep}}$!
- **`wc-opti` (`opt-*` Track):** **PARTIAL BRIDGE / WALL.** vLLM weight-sharing & KV release do not apply to SFT reference benchmarks, whereas `wc-opti` `P3` (`grpo_tree_plan.py`) **stacks orthogonally** with `PocketRL`'s `action_logprobs()` (`engine.py:269`) for `2.40x` GRPO scoring token reduction! **Hard Wall (`NO_FORCED_BRIDGE`):** `opt-*` `FrozenExpertBank` `NVFP4`/`MXFP8` forbids swapping BF16+4-bit remainders or skipping parameters under `judging.py`.
- **`transverse-interp`:** Validates why `ActGRA` achieves `45.5%` gradient retention (Pearson $r=0.94$ with top-128 activation energy): extreme LLM representation anisotropy (`PR = 3.02`, top-1 PC `92.02%` in `whitened-platos-key/`) concentrates gradients in a low-dimensional activation cone.
- **`SiliQuant` / `SiliTrain` (`Track S214`):** `RoundingRemainder` (`h(w)/16` stochastic carry) directly complements `Track S214` (`ZO-BOLT` + fixed independent-seed `QuZO` vs same-seed bug), suggesting a clean head-to-head test between `4-bit` BF16 carry vs `A_16` SECDED / `QuZO` (`EXP-P379-2`), while respecting the `NO_FORCED_BRIDGE` boundary between 0-backprop `ZO` (`0 B` autograd) and backprop-hooked `ActGRA`.
- **`math0`:** `PocketRL`'s `2.5 B/weight` carry remainder provides an exact-arithmetic BF16-rounding precision invariant (`|u_t - w_{t+1}| <= h(w_{t+1})/16`) suitable for Pure-`Init` Lean `4.36.0` verification alongside `wc-opti/lean/OptiEquiv.lean`.

---

## 4. Portal 380 — `kolinhuang0427/open-math-results/targets/oeis-A360949`

### 4.1 Branch, PR, License Wall & Portfolio Scan (`SOP-9`, `SOP-10`)
- **`kolinhuang0427/open-math-results`:** `isPrivate: false`, **`licenseInfo: null` (NO LICENSE FILE — STRICT QUARANTINE AGAINST CODE REUSE)**, `3` stars, `0` forks, `1` branch (`main @ 2060389`), `0` PRs, `0` issues.
- **Scale & Verification Structure:** **`385` targets** (`334` `PROOF.md`, `51` `COUNTEREXAMPLE.md`, `298` `AUDIT.md`, **`6` `CONTESTED.md`**) + **`63` Lean 4 files** (`Lean v4.36.0` + `Mathlib v4.36.0`).
- **Sibling Repo (`SOP-10`):** `kolinhuang0427/open-conjectures` (`isPrivate: false`, `licenseInfo: null`, `0★`, `1` branch `main`), curating P vs NP / GCT / KRW / matrix-rigidity stepping-stone conjectures with nearest true/false boundary calibrations (`CONJECTURES.md`). HF user `kolinhuang0427`: `0` artifacts (`HTTP 404`).

### 4.2 Exact Mathematical Structure & Proving Loop Audit (`oeis-A360949`)
- **Conjecture (Paul D. Hanna, OEIS `A360949` rev. 15, Mar 2023):** Let $A(x)=\sum_{n\ge 0} a(n)x^n$ satisfy $1 = \sum_{n\ge 0} (-x/2)^n (A(x)^n + (-1)^n)^n$. Then $a(0)=1$, $a(2\,\mathrm{A161674}(k)+1) \equiv 2 \pmod 4$ ($k\ge 1$), else $a(n) \equiv 0 \pmod 4$, where `A161674` $= \{m\ge 0 : t_m + t_{m+2}=1\}$ for Thue–Morse $t_m$ (`A010060`).
- **3-Stage Algebraic Reduction Operator (`PROOF.md`, `OeisA360949.lean` `1,257L`):**
  1. **Integrality Induction ($A(x) = 1 + 2 B(x)$):** Strong induction on $[x^{k+1}]$ isolates $-b_k$ against integer polynomials in $b_1,\dots,b_{k-1}$, proving $B(x) \in x\mathbb{Z}[[x]]$, $a(k) = 2b_k \in 2\mathbb{Z}$, and $a(k)\equiv 2\pmod 4 \iff b_k \equiv 1\pmod 2$.
  2. **$\mathbb{F}_2[[x]]$ Parity Split ($B = B_0(x^2) + x B_1(x^2)$):** Modulo $2$, $P_{2m}(B)\equiv 1$ and $Q_{2m+1}(B)\equiv B$, collapsing the functional equation to $(1+x^2)B = x + x^3 B^2$. Since $B^2$ has only even exponents in characteristic $2$, even parts force $B_0(x^2)=0$ ($a(2k)\equiv 0\pmod 4$) and odd parts ($y=x^2, C(y)=B_1(y)$) yield the uniquely determined quadratic $y^2 C(y)^2 + (1+y)C(y) + 1 = 0$ in $\mathbb{F}_2[[y]]$.
  3. **Frobenius Fixed-Point Match:** Using $T(y^2)=T(y)^2$ for Thue–Morse $T(y)=\sum t_m y^m$, $(1+y)^3 T^2 + (1+y)^2 T + y = 0$; substituting $\widetilde{C}(y) = T(y) + (T(y)+y)/y^2$ yields the identical unique quadratic in $\mathbb{F}_2[[y]]$, proving $C(y)=\widetilde{C}(y)$.
- **Multi-Gate Harness & Live Checks:**
  - `verify.py` (`exit 0`, up to $x^{60}$ and $y^{1994}$) and independent `notes/check-check-3.py` (`exit 0`, exact `Fraction` to $n=35$ and $\mathbb{F}_2[[y]]$ to deg $80$) both **PASS**.
  - `OeisA360949.lean` (`Lean 4.36.0`): `0` `sorry`/`admit`/`native_decide`/`unsafe`; `#print axioms` audited on all 4 main theorems (`existsUnique_a360949`, `coeff_ASeries`, `hanna_conjecture_A360949`, `hanna_conjecture_A360949_A161674`); `aletheia --lean-audit` flags only `5` `LEAN4_NON_INIT_IMPORT` (expected for Mathlib).
  - **Multi-Watcher Novelty & `CONTESTED.md` Architecture:** Isolates `audit-2` from author `verify.py` / scratch notes, runs 4 parallel novelty watchers across arXiv/Zenodo/OEIS/GitHub (`novelty-gate{2,3}-watch-{1,3,5,6}.md`), and records adversarial challenge rulings in `CONTESTED.md` (`6/385` targets, e.g., `oeis-A177259/CONTESTED.md` ruling an unverified claim page `false-alarm`).
- **`SOP-23` Catches:** (1) `licenseInfo: null` blocks all code reuse; (2) `oeis-A360949/verify.py` relies on bare `assert`s (skipped under `python3 -O`) and Unix-only `signal.alarm(30)`; (3) `AUDIT.md §4` notes open higher $2$-adic valuation ($v_2(a(n))$ / mod 8) and Formula (2) remain unproved.

---

## 5. Turn-0 Domain-Stripped (`SOP-19`) & Historical (`SOP-16`) Interposition

Executed `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title ... --text ... --json` plus `epistemic_rag_graph.py --interpose` across all 7 pillars (`Law 5`: every hit requires exact-operator bridge OR explicit `NO_FORCED_BRIDGE` obstruction):

| Pillar (`portal_ingest_interpose.py`) | P378 (`Fourth-Diff Cone`) | P379 (`ActGRA + 4-Bit Remainder`) | P380 (`Mod-2 FPS -> Thue-Morse`) | Exact Operator Bridge vs `NO_FORCED_BRIDGE` (`Law 5`) |
|---|---|---|---|---|
| **1. Opt/Quant (`SiliQuant` / `Weft`)** | Miss (`0`) | **HIT (`4`)** (`convex_covering_packing`, `zeroth_order_evolution_perturbation`, `asymptotic_crossover_finite_regime`) | Miss (`0`) | **BRIDGE:** `P379` `RoundingRemainder` ($h(w)/16$ + `+8` carry) transfers directly as a 4-bit BF16 update accumulator vs `Track S214` (`ZO-BOLT`/`QuZO`). **WALL:** `NO_FORCED_BRIDGE` into `wc-opti` `FrozenExpertBank` (`NVFP4`/`MXFP8` parity). |
| **2. Arch/Silicon (`HoloSphere` / `SiliKernels`)** | **HIT (`1`)** (`recurrent_loop_state_transport`) | **HIT (`2`)** (`inference_only_perturbation_parallelism`) | **HIT (`1`)** (`recurrent_loop_state_transport`) | **BRIDGE:** `P379` single-copy vLLM weight aliasing + `release_rollout_memory()` composes with `wc-opti` `P3` `grpo_tree_plan` & `wc-spec` `PrefixHoistCache`. **WALL:** `P378`/`P380` algebraic recurrences have `NO_FORCED_BRIDGE` to silicon tensor layouts (`sm_90` `wgmma`); `P379` `actgra.py` hooks reject non-`nn.Linear` 2D loop params without adapter extension. |
| **3. Pure Math (`math0` / `quotient-lp` / `S105` / `S161`)** | **HIT (`3`)** (`formal_lean_certificate`) + RAG `S191`, `S161` | Miss (`0`) *(manual `S213`/`S214` RAG hit)* | **HIT (`2`)** (`formal_lean_certificate`) + RAG **`S22c`** (`F2[x]`) | **BRIDGE:** `P378` 2-ray invariant cone + shifted-power polynomial positivity maps cleanly to `math0` / `wc-spec` Pure-`Init` Lean `4.36.0` witness synthesis (`S21h` compiler); `P380` `F_2[[x]]` even/odd Frobenius split directly echoes **`Track S22c`** bit-packed $\mathbb{F}_2[x]$ Frobenius squaring ($f(x^2)=f(x)^2$). |
| **4. Bio/Connectome (`MaleCNS` `S102`)** | Miss (`0`) | **HIT (`1`)** (`evolutionary_population_plasticity`) | Miss (`0`) | **`NO_FORCED_BRIDGE`:** Lexical match on RL/population plasticity only; zero signed connectome / Bethe cavity operator overlap. |
| **5. Physical (`OptiFab` / `point-charges`)** | Miss (`0`) | Miss (`0`) | Miss (`0`) | **`CONFIRM_NA`:** Zero physical-mechanics operator overlap. |
| **6. Verification/Swarm (`Aletheia` / `CS-01..28`)** | **HIT (`1`)** (`eval_governance_efficiency`) | **HIT (`1`)** (`reward_hacking_robustness_stability`) + RAG `S213` | **HIT (`2`)** (`eval_governance_efficiency`) | **BRIDGE:** `P378` `verify_all.sh` spec-binding gap reinforces `S191` `spec_proof_referee.py` & `wc-spec` R2 lock; `P379` `rstation_p40` `+21.4 pp` prompt-elicitation finding reinforces `Track S213` & `CS-08` eval sensitivity checks; `P380` `CONTESTED.md` + isolated 3-checker protocol enriches `Aletheia` / `formal-claims-audit`. |
| **7. Heritage (`SOP-16` / `Bayt al-Hikma`)** | **HIT (`1`)** (`classical_exact_operators`) | *(manual `Al-Kashi` check)* | *(manual `Al-Khwarizmi` check)* | **BRIDGE (`Track S89`/`S90`):** `P379` 4-bit fixed-step remainder carry ($h(w)/16$ + ULP carry) is an exact modern BF16 analogue of **Al-Kāshī's fixed-radix decimal/sexagesimal carry-remainder enclosure**; `P378` finite-difference cone induction echoes **Al-Karajī / Ibn al-Haytham** constructive difference tables. **WALL:** No `Al-Khwārizmī` quadratic-normal-form smuggling into `P380` $\mathbb{F}_2[[y]]$ Frobenius fixed points (`NO_FORCED_BRIDGE` across char `0` vs char `2`!). |

---

## 6. Direct `wc-spec` Unlocks, `SOP-22` (`U-1..U-5`), Falsifiable Experiments & `SOP-23` Drafts

Ran `forward_unlock_explorer.py --live-wave22 --json` (`623` paths: `126` depth-1, `497` depth-2, `476` verified bridges; top `EV/cost` = `5.9813` on `D2:S173->S178->S177` anchoring `SAFEHALT` + `CECH-INDEX`). Extending `U-1..U-5` onto Portals `378–380` yields four concrete `wc-spec` / `HALO` unlocks (`Apache-2.0`/`MIT`-clean only; zero `open-math-results` code copied):

| Rank & Class | `LOCK × KEY` Synthesis Unlock | Target Repo & License Safety | Stage-1 Falsifiable Gate (`EXP-P378..380`) |
|---|---|---|---|
| **1 (`U-1`)** | **`GaugeWhitenedActGRA`:** Compose `P379` `ActGRA` + `4-bit RoundingRemainder` (`Apache-2.0`) with `wc-spec` `P4` `Q_keep` orthogonal complement (`X_task (I - Q_keep Q_keep^T)`) + `Weft` radial clamp, replacing low-rank LoRA capacity cap in `ft-*` AWS retrains | `Foundation-0/wc-spec` (`Apache-2.0` OK) | **`EXP-P379-1`:** Compare `GaugeWhitenedLoRA (r=16)` vs `GaugeWhitenedActGRA (r=64, 4-bit carry)` vs raw `ActGRA` on Gemma-4 / Qwen2.5 Lean `4.36.0` `OfflineGRPO`: **`KILL` if** `Q_keep` drift `> 1e-6`, peak VRAM `> +10%`, or general-retention drop `>= 5.0%`. |
| **2 (`U-3`)** | **`SiliTrain` `4-bit` Carry vs `QuZO` (`Q-RGE2`):** Benchmark `P379` nibble-packed stochastic carry (`RoundingRemainder`) against `Track S214` fixed independent-seed `QuZO` / `ft_piwl_step` on BF16 readout-tail recovery | `Moissanite-Labs/silitrain` (`Apache-2.0` OK) | **`EXP-P379-2`:** Matched 28-step `SiliQwen 2.0` `cal` adaptation (`L16..L26`): **`KILL` if** `RoundingRemainder` parity fails 3-mode `-I` CPU test or fails to beat plain BF16 by `>= +2.0 pp` on held-out `eval`. |
| **3 (`U-2`)** | **2-Ray Cone & $\mathbb{F}_2[[x]]$ Formal Curriculum Synthesis:** Distill P378's `(u_n, v_n)` positive-cone linear-recurrence template & P380's $\mathbb{F}_2[x]$ Frobenius splitting pattern (written fresh in Pure-`Init` Lean `4.36.0` via `ground0`, zero `open-math-results` code!) into parametric `T3/T4` `fresh_lean_gen.py` tasks for `wc-spec` `R_lex` | `Foundation-0/wc-spec` (`clean-room fresh Lean 4.36.0`, `0` P380 code) | **`EXP-P378-1` & `EXP-P380-1`:** Generate `40` fresh parametric cone-positivity & bit-packed $\mathbb{F}_2[x]$ parity-split Pure-`Init` Lean `4.36.0` tasks; **`KILL` if** reference proofs exceed `[propext, Quot.sound]`, leak `>0` 13-grams vs `ground0`, or fail `14/14` R5 anti-cheat. |
| **4 (`U-4`)** | **Spec-Binding & `CONTESTED`-Style Multi-Audit Hardening:** Bind `Spec.lean` & `Proof.lean` via Lean definitional equality in `spec_proof_referee.py` (`S191`) + adopt `CONTESTED.md` challenge log & prompt-elicitation invariance (`+21.4 pp` guard) in `wc-spec` eval | `Foundation-0/aletheia` & `wc-spec` (`MIT`/`Apache-2.0`) | **`EXP-P378-2`:** Run `spec_proof_referee.py` across `LuminaBench/solved-conjectures` `Spec.lean`/`Proof.lean` pairs (`75/75`) + `5` synthetic `Spec != Proof` mutants: **`KILL` if** `< 5/5` mutants caught or `> 0` false rejects on verified solves. |

### `SOP-23` High-Value Upstream PR / Issue Drafts (Read-Only Staged; Ready for Maintainer-Safe Submission)
1. **`LuminaBench/solved-conjectures` Issue/PR Draft (`MIT`):** (a) Fix factual mislabeling in `solves/fourth-difference-log-convexity/` (`A005773` is **directed animals / symmetric Dyck paths**, not meander numbers `A005315`/`A005316`, matching `zhao_z100.pdf` and OEIS); (b) Patch `scripts/build_repo.py:35-47,225,268` to support `source_id`/`source_url` alongside `arxiv_id`/`arxiv_url` (`32/75` solves currently crash `build_repo.py`); (c) Add a Lean type-equality check in `scripts/verify_all.sh` binding `Spec.lean` to `Proof.lean:result`.
2. **`dualverse-ai/pocketrl` Issue/PR Draft (`Apache-2.0`):** Extend `ActGRA.__init__` (`actgra.py:219,238`) with an optional `ignore_modules` / projection filter so hybrid models with non-Linear 2D modules (e.g., custom residual/gate projections) don't crash with `ValueError("No ActGRA parameter rule for ...")`, and add an explicit even-stride check in `RoundingRemainder` (`actgra.py:52`).
3. **`kolinhuang0427/open-math-results` Constructive Issue Draft:** Suggest adding an explicit root `LICENSE` file (`MIT`/`Apache-2.0`) so downstream researchers can legally cite/reuse verification scripts, and flag `verify.py`'s bare `assert`s (skipped under `python3 -O`) and Unix-only `signal.alarm(30)`.

---

## 7. Ready-to-Append Shared Ledger Blocks (Not Applied Concurrently)

### 7.1 Block for `cartography/frontier_portals.md`
```markdown
### Portal 378 — `https://github.com/LuminaBench/solved-conjectures/tree/main/solves/fourth-difference-log-convexity` (`MIT`, `75` solves, `Law-4: N0` upstream + `N1` `SOP-23` catches)
- **Summary:** Proves Zhao (2025) Conjecture 1 ($\Delta^4 A_n > 0$ and strictly log-convex for $n \ge 3$, $A_n=$ `A005773`, sharp cutoff $H_2=-20$) in Lean `4.33.1` (`[propext, Classical.choice, Quot.sound]`, `0` sorry) via 2-ray invariant cone $(u_n, v_n)$ + deg-6/10 shifted-power polynomial certificates; `verify.py` passes exit `0`. **`SOP-23` catches:** (1) `meta.json`/`paper.tex` mislabel `A005773` (directed animals) as "meander numbers"; (2) `scripts/build_repo.py` crashes on `32/75` non-arXiv DOI entries; (3) `verify_all.sh` omits `Spec.lean` binding.
- **DAG & Report:** `scratch/PORTAL_378_380_DAG.json`, `scratch/PORTAL_378_380_REPORT.md` | **Queue:** `EXP-P378-1`, `EXP-P378-2`.

### Portal 379 — `https://arxiv.org/html/2611.37942v1` (*PocketRL*, `CC BY 4.0`) + `dualverse-ai/pocketrl` (`Apache-2.0`, `Law-4: N2`)
- **Summary:** Stephen Chung & Wenyu Du (`DualverseAI`, extending `rstation.ai/problems/math_rlvr/papers/40/v1`) introduce **ActGRA** (Halko QR activation-fitted gradient projection `45.5%` vs `7.3%` random retention + Flora momentum transport), **packed 4-bit stochastic `RoundingRemainder`** ($h(w)/16$ + `+8` carry, `2.5 B/w`), and **zero-copy vLLM weight aliasing** (`84%` 7B memory cut `113->18 GiB`, `$4.71` on `1x RTX 5090`, `79.9%` MATH-500). Origin `rStation` paper also reveals `+21.4 pp` prompt-elicitation dependence. Direct bridges to `wc-spec` `P4` (`GaugeWhitenedActGRA`), `SiliTrain` `S214` (`QuZO`), `transverse-interp`, and `wc-opti` `P3` (`NO_FORCED_BRIDGE` on `opt-*` frozen codecs).
- **DAG & Report:** `scratch/PORTAL_378_380_DAG.json`, `scratch/PORTAL_378_380_REPORT.md` | **Queue:** `EXP-P379-1`, `EXP-P379-2`.

### Portal 380 — `https://github.com/kolinhuang0427/open-math-results/tree/main/targets/oeis-A360949` (`licenseInfo: null`, `385` targets / `63` Lean 4, `Law-4: N0`)
- **Summary:** Proves Hanna's 2023 `A360949` mod-4 Thue–Morse (`A161674`) conjecture via $A=1+2B \to \mathbb{F}_2[[x]]$ even/odd split $\to y^2 C^2 + (1+y)C + 1 = 0$ Frobenius match (`OeisA360949.lean` `1,257L` Lean `4.36.0`, `0` sorry/custom axioms; `verify.py` + `check-check-3.py` pass exit `0`). **Legal quarantine:** `licenseInfo: null` forbids code/Lean reuse; `verify.py` uses bare `assert`s + `signal.alarm`.
- **DAG & Report:** `scratch/PORTAL_378_380_DAG.json`, `scratch/PORTAL_378_380_REPORT.md` | **Queue:** `EXP-P380-1`.
```

### 7.2 Block for `cartography/EXPERIMENTATION_QUEUE.md`
```markdown
| **EXP-P379-1** | `wc-spec` (`P4` + `P5`) | Test `GaugeWhitenedActGRA` (`Q_keep` complement + `ActGRA` + `4-bit` carry, `Apache-2.0`) vs `GaugeWhitenedLoRA (r=16)` & raw `ActGRA` on Lean `4.36.0` `OfflineGRPO` (`KILL` if `Q_keep` drift `>1e-6`, VRAM `>+10%`, or retention drop `>=5%`) | `READY` (P379) |
| **EXP-P379-2** | `SiliTrain` (`S214`) | Benchmark `P379` 4-bit stochastic carry `RoundingRemainder` vs fixed `QuZO` (`Q-RGE2`) & plain BF16 on `SiliQwen 2.0` `L16..26` `cal` adaptation (`KILL` if `< +2.0 pp` vs BF16 or 3-mode `-I` parity fail) | `READY` (P379) |
| **EXP-P378-1** | `wc-spec` (`fresh_lean_gen`) | Clean-room Pure-`Init` Lean `4.36.0` parametric `T3/T4` cone-positivity & $\mathbb{F}_2[x]$ Frobenius-split tasks (`40` tasks, `0` P380 code; `KILL` if non-allowlisted axioms, `>0` `ground0` 13-gram overlap, or `<14/14` R5) | `READY` (P378/P380) |
| **EXP-P378-2** | `Aletheia` (`S191`) | Run `spec_proof_referee.py` with formal `Spec=Proof` binding across `75/75` `solved-conjectures` + `5` synthetic `Spec!=Proof` mutants (`KILL` if `<5/5` mutant kill or `>0` false rejects) | `READY` (P378) |
```
