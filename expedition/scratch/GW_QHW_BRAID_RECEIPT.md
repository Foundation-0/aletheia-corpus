# Receipt: `gw-qhw-braid-exec` — `EXP-GW-PCWSC-JLENS-COCYCLE-V1` (`38/1`) & `EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1` (`35/1`)

- **Date / Board Seq / Guards:** `2026-12-06 UTC` | `#7217` | `$0.00` CPU spend | Strict `H4` (`0`-Claude) | Strict `P538` ZERO-COPY | Peak ablation RSS `16.65 MiB` | `WEIGHTS=0`, `PYCACHE=0`, `0 .lake/` committed, `0` bare `assert`s.
- **Lean `4.36.0` Guard:** All `lake build`, `VerifyAxioms.lean`, and `leanchecker --fresh` runs wrapped in `host_resource_guard.py --pool lean`.

---

## 1. Track 1 — `EXP-GW-PCWSC-JLENS-COCYCLE-V1` (`38/1`, `studies/gw-pcwsc-cocycle-v1/`)

- **PR (`apros`, stacked cleanly on `#5`):** `https://github.com/Moissanite-Labs/pc-wsc/pull/6` (`feat/wave6-gw-pcwsc-cocycle-v1 @ e71a4e7257b228bfcb962f0028b038fcd52a45a9`)
- **FINDINGS:** `$HOME/Projects/expedition/studies/gw-pcwsc-cocycle-v1/FINDINGS.md` (`12` lines, `sha256:f18e4244c51ec969fc1afb7334216e01411a7dfc7220c21366c6e3bda4f20895`)
- **Pure-`Init` Lean `4.36.0` (`GwPcwscCocycle.lean`):** **`198/198` literal `[]` axioms**, `0` Mathlib, `0` `sorry`, `0` warnings, `leanchecker --fresh GwPcwscCocycle RC=0`, `axioms_manifest.txt sha256:6d519f4dd522d86c6d653ff0175fd010382df2aa9a11191d120642ddaa687b03`.
- **Independent `0`-Shared-Code Exact-$\mathbb{Q}$ Oracle (`scripts/exact_q_oracle.py`):** `3x` hermetic (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical `payload_sha256:2071c2f5d5de968b970313c78e10fa1ba299c995a22a57baa78d0140145ba60f`; `5/5` unit tests PASS across all 3 isolated modes; `0` bare `assert`s.
- **Exact Operators & Key Numbers:**
  - `A1` Swap Gate: $\|S_{\mathrm{obl}}\|_F^2 = 2(ac)^2 + (b^2+c^2-a^2)^2$ (orthogonal iff $\|v_s\|=\|v_t\|$); Pythagorean witness `r=2, sin=100/2501` blows up `37.4883x` (`56215009/40000` squared; `66.6408x` at `r=3`), rescued to exact **`1.000000x`** $\mathbb{S}^{d-1}$ Householder isometry.
  - `A2` Cone vs Span: Arbitrary-`(d,k)` KKT global optimality + strict separation witnesses at $\cos\theta=3/5$ ($d_{\mathrm{span}}^2 = 0$ vs $d_{\mathrm{cone}}^2 \in \{1, 9/25\}$, 3D lift `4 < 109/25`).
  - `A3` Causal-Triangle Midpoint Quadrature: Eliminates `56x` `M=111` simultaneous-cotangent blow-up & `1.6032x` cross-length shift (`49/80` vs `0.981982`); geometric triangle weights ($w_{\mathrm{diag}}=1/M^2, w_{\mathrm{off}}=2/M^2$) integrate every affine $c_0+c_1 u+c_2 v$ on $\{0 \le u \le v \le 1\}$ (`<1>=1, <u>=1/3, <v>=2/3, <v-u>=1/3`) with zero discretization error for all $M \ge 1$.
  - **Expectation-vs-Reality Inversion (`5`-seed synthetic ablation, `d=16, V=24`, J-space `7.27%` variance, peak RSS `16.65 MiB`):** Naive **right-only** Dual-Gram (`G_benign + lam D_l^T D_l`) **fails** (`top1=0.1188`, `recall@3=0.2417` vs RTN `0.1156`/`0.2469`, benign-only `0.0969`/`0.2427`) due to cross-subspace nuisance row leakage governed by exact two-sided bilinear risk $\operatorname{tr}(L_{\mathrm{ws}}\Delta W G_{\mathrm{benign}}\Delta W^\top)$. Left-frame workspace decoupling + right $G_{\mathrm{benign}}$ Schur-EF (`two_sided_pcwsc_3bit`) lifts `top1` **`5.03x`** (`0.5813`), `recall@3` **`2.94x`** (`0.7250`), `jlens_cka` `0.9759`, `var_retained` `0.9740` (random-left null: `0.1406`/`0.2625`; shuffled-vocab null: `0.0344`/`0.0854`; cross-model cocycle $A\to B\to C$ CKA `1.0000`, err `2.78e-17`). *(Scope: synthetic CPU Stage-1; live open-weight `Qwen`/`Gemma` checks remain Stage-2.)*

---

## 2. Track 2 — `EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1` (`35/1`, `studies/qhw-optifab-cayley-schur-v1/`)

- **PR (`apros`, conflict-free off `main` vs `#30`):** `https://github.com/aska-physical/optifab/pull/31` (`feat/qhw-cayley-schur-0pi-v1 @ c54ce67007a5488c81d46c325ac29c6116485256`, **`14/14` CI GREEN**)
- **FINDINGS:** `$HOME/Projects/expedition/studies/qhw-optifab-cayley-schur-v1/FINDINGS.md` (`12` lines, `sha256:714364e42a7bd89e41c5b3b79fc2fac28ecdf32bd9d17973ba2b7c979cfd0db3`)
- **Pure-`Init` Lean `4.36.0` (`QhwCayleySchurZeroPi.lean`):** **`225/225` literal `[]` axioms**, `0` Mathlib, `0` `sorry`, `0` warnings, `leanchecker --fresh QhwCayleySchurZeroPi RC=0`, `axioms_manifest.txt sha256:8ce84d657bc77d9b21c2f218a3d2298f1a848eccd6c13abc87ceb06f75a6590f`.
- **Independent `0`-Shared-Code Exact-$\mathbb{Q}[i]$ Oracle (`scripts/exact_qi_oracle.py`):** `3x` hermetic (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical `payload_sha256:d4f968b04604dddfb701b31465b0a1fc6ed74128f34c8b8e0fabc0c143a5f05f`; `6/6` unit tests + certifier `--check` PASS across all 3 isolated modes; `0` bare `assert`s.
- **Exact Operators & Key Numbers (Strict `P538` ZERO-COPY Clean-Room):**
  - Complex $\mathbb{Q}[i]$ Schur elimination (`3->2` lossy RLC minors `[44587263574598040/20910308386518978901, 21311275608000/20910308386518978901]`), preserving reciprocity, lossless anti-Hermiticity, and passivity.
  - Matrix Cayley scattering $S=(Z-I)(Z+I)^{-1}=(I+Y)^{-1}(I-Y)$ (`Z0=diag(25,49)`): lossless unitary/reciprocal, exact passivity defect $I-S^\dagger S = 2 A_{\mathrm{inv}}^\dagger(Y+Y^\dagger)A_{\mathrm{inv}}$ (canonical 2-port lossy minors `[181626228720/38330711780569, 146059200/38330711780569]`).
  - Universal $2\times 2$ Foster adjugate residue sum rule $\sum(-2i)\operatorname{Res} Z = C^{-1} = [[5/16,3/16],[3/16,5/16]]$ (rank-1 poles $\omega_1=1,\omega_2=2$, positive Foster slope).
  - Exact `0-π` qubit decoupling ($\det M = 2$, singular $\theta$ row preserved under arbitrary inductor mismatch) + exact closed-form kinetic leakage $k_{\theta\zeta}^2 = \frac{C\varepsilon^2}{C + C_J(1-\varepsilon^2)}$ (`10/109999`, $k_{\theta\zeta}=0.00953467$, $C_{\theta\zeta}=1/5$, $L_{\varphi\zeta}=-40/9999$ at $1\%$, $C=10, C_J=1, L=5$) & tolerance inversion gate $\varepsilon^2 \le \frac{(C+C_J)k_{\max}^2}{C+C_J k_{\max}^2}$.
  - Caves quantum-limit noise ratio `595/199` ($G=100, n_b=2$), Friis first-stage dominance (`cold_HEMT` $A_{\mathrm{tot}}=81/10$), and SQL uniqueness $(k-1)^2/(2k)$.

---

## 3. Wave-7 `Foundation-0/ground0` Stack & Ledger Hygiene

- **PR (`apros`, stacked cleanly on `#25`):** `https://github.com/Foundation-0/ground0/pull/26` (`feat/wave7-pure-init-gw-qhw-braid @ 68fe2924772c7c8dccb254e387ace8bba6fbb0c7`)
- **Packages Added:** `packages/gw-pcwsc-cocycle-v1-lean/` (`198 []`) + `packages/qhw-cayley-schur-0pi-v1-lean/` (`225 []`) = **`+423/423 []`** -> `32` hosted packages / `39` modules / `7,312` hosted public theorems (`13,355` combined, `6,528 []`, `71/71` `leanchecker --fresh`).
- **Verifiers:** `scripts/verify_ground0.py`: **`9196/9196` checks, `0` findings, `VERDICT: PASS`**; `scripts/verify_lean_packages.py`: `32/32` `3x -I` static parity `PASS` + isolated `--build` & `leanchecker --fresh RC=0` `PASS` on both new Wave-7 packages.
- **Expedition Ledgers & Audits:**
  - `cartography/EXPERIMENTATION_QUEUE.md` updated (`16 -> 14 / 25` active WIP slots, both tracks moved to Completed & Shipped).
  - `verification/AUDIT_LOG.md` appended (`AUDIT-GW-QHW-BRAID-EXEC-DEC06`).
  - `aletheia audit-check --lean-audit` PASS on both `studies/gw-pcwsc-cocycle-v1/` (`0` findings/leaks/bare asserts/pycache) and `studies/qhw-optifab-cayley-schur-v1/` (`0` findings/leaks/bare asserts/pycache).
