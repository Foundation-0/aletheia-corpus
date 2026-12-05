# Wave-A Reality Operators (`RP-1..RP-7`) R1 Blinded Adversarial Audit Report

- **Audit ID:** `AUDIT-REALITY-WAVEA-R1`
- **Date (UTC):** `2026-12-05T15:49Z`
- **Auditor:** `council-reality-a-r1` (`#6723`, `SOP-11` / `SOP-17` / `H4` STRICT 0-Claude, Pareto Tier-P1, `$0.00` CPU-only, read-only)
- **Verdict:** **`REVISE`** (**`P0: 2 | P1: 9 | P2: 7`** — `5x -I` bit-exactness, AST `Q/Z` purity, and `audit-check` pass cleanly, **but** candidate cards inflate unexecuted Stage-1 toy probes as `PROVED_LEAN`/`BLIND_15_SEED`/`VERIFIED`, smuggle unrelated software/LLM locks across state spaces via keyword matching, and `verify_reality_patterns_dec05.py` contains live-reproduced mathematical/decoder/R5 defects)
- **Target Artifacts Under Audit (`$0`, Untouched Read-Only):**
  - `$HOME/Projects/expedition/scratch/REALITY_PATTERNS_FRONTIER_DEC05.md` (`138` lines, `sha256:cc2340991f25fbfcfe7d3ec8ca9733f760b8568ac73efe63eb17b7f51eb6dcd9`)
  - `$HOME/Projects/expedition/scratch/verify_reality_patterns_dec05.py` (`1,412` lines, `sha256:258d9e7c4796bdd6f07d8174286d980e9b7c539057bf802b8898204aa25e125b`)
  - `$HOME/Projects/expedition/scratch/CARDS_REALITY_FRONTIER_CANDIDATES.json` (`396` lines, `sha256:5e72e389cc7997fb776aba1d4895a4c16473a1b9572a2cc8afb0744463acafd`)
  - `$HOME/Projects/expedition/scratch/REALITY_PATTERNS_BRAID_PREVIEW.json` (`2,141` lines, `sha256:fec145fe399c6d9457bac1052ccb3301c84f3ab4f7880c63e7564516d83963f1`)
  - Companion receipts verified: `STAGE1_REALITY_PATTERNS_VERDICT.json` (`sha256:1892da1baaf79f6c67cb2acb51250b0b761bae0da7dba4944a0c5ba2ce175c3b`), `REALITY_PATTERNS_INTERPOSE.json` (`sha256:3281a4d2de7f90d237e7ec18c7462820538ad77e1a86e08e7b1413cea6c30573`)
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/reality_a_r1_audit/snap/` (`3` files `0444`, dir `0555`, zero model/vendor/tier/CLI/verdict strings in snapshot or prompts), deleted post-verdict (**`SNAP_GONE=1`**)

---

## 1. Host Independent Verification (`$0.00`, CPU-Only, `PYTHONDONTWRITEBYTECODE=1`)

- **`5x -I` Bit-Exact Execution (`verify_reality_patterns_dec05.py --json`):**
  - `3x python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` all exited `rc=0` with **identical SHA-256 `1892da1baaf79f6c67cb2acb51250b0b761bae0da7dba4944a0c5ba2ce175c3b`** (exact match to `STAGE1_REALITY_PATTERNS_VERDICT.json` and `REALITY_PATTERNS_FRONTIER_DEC05.md:127`), reporting `probe_count=7`, `r5_control_count=7`, `overall_pass=true`, inner canonical payload `sha256=57509b747e67a6d087038ad1a1fbf231c54a9c51c39ec308de313caa9b9373a4`.
  - `5x -I` default mode (`verify_reality_patterns_dec05.py` without `--json`) also returned identical stdout `STAGE1_REALITY_PATTERNS_PASS probes=7 r5=7 sha256=57509b747e67a6d087038ad1a1fbf231c54a9c51c39ec308de313caa9b9373a4` across all `5` runs (`sha256:7748b852f0315f10d3d282e7d31ff4124769f5499e85f292cf76d66e294a5cd4`).
- **AST Purity Scan (`verify_reality_patterns_dec05.py`):** `Assert=0`, `Div=0`, `FloatConst=0`, `FloatCall=0`, `MathCalls=[(1231, 'gcd'), (1262, 'gcd')]` (`int`-returning only).
- **`aletheia audit-check --safety-scan`:**
  - `verify_reality_patterns_dec05.py`: **`PASS`** (`py_files=1, bare_assert=0, safety_findings=0, pycache=0`)
  - `CARDS_REALITY_FRONTIER_CANDIDATES.json`: **`PASS`** (`json_files=1, json_error=0, safety_findings=0`)
  - `REALITY_PATTERNS_FRONTIER_DEC05.md --scripts verify_reality_patterns_dec05.py --safety-scan --strict-unseeded`: **`PASS`** (`r4_scripts_checked=1, r4_scripts_passed=1, unseeded_rng_warning=0, safety_findings=0`)
- **Live Host Reproducers & Exact-Math Cross-Checks (`python3 -I -B`):**
  1. **`RP-1` general-rate failure:** `tur_3state_ring_exact([Fraction(7), Fraction(11), Fraction(13)], [Fraction(2), Fraction(3), Fraction(5)])` fails with `ERR_KOZA_FLUX_MISMATCH` (`S_code=438` vs `S_true=444`), confirming the mis-indexed spanning-tree sum passed `tur_hetero` only by accidental cancellation (`33/4 - 33/4 = 0`, `S_code = S_true = 355/8`).
  2. **`RP-2` full monomial cubature & `D4` direction dependence:** Host verified all `1,364` monomials $x_0^a x_1^b x_2^c x_3^d$ ($1 \le a+b+c+d \le 11$) on `build_h4_600cell_unit_vertices()` match exact $S^3$ Haar moments with **`0` failures** (so the 600-cell itself IS an exact 11-design), while `D4` degree-6 defect is **`49/40000`** along `u=(1,2,2,4)/5` vs **`1/64`** along `(1,0,0,0)`.
  3. **`RP-3` grid & Euler ratio:** `(x - c*) . rhs_d0(x) < 0` holds at all `36/36` `1/10`-grid points (`neg=36, nonneg=0`), though omitted from `verify_reality_patterns_dec05.py:834-845`; 5-step Euler (`dt=1/6`) L2 ratio = `4345019878680939684665967055590462391452031814119566392322942161734803271838190130681 : 131805351826348970550727120720350690002945935188341132482480733068695180316161475608576` (`~1/30.33`).
  4. **`RP-4` unpruned self-stress check:** `r_unpruned` (`8 x 8`) has **`dim ker R = 0` and `dim ker R^T = 0`** (`0` states of self-stress).
  5. **`RP-5` code distance:** `happy_6leg` minimum non-identity Pauli weight = `4` (`[[6,0,4]]`, unitary across `20/20` 3-vs-3 cuts).
  6. **`RP-6` propagator split:** Discrete `40`-step Cayley (`dt=1/2`) peak = `54.314535` vs continuous $401 e^{-2} = 54.269449$.
  7. **`RP-7` live silent 2-module misdecode:** On `moduli=[11,13,17,19,23,29]` (`d_min=3`), corrupting 2 modules `(19,23)` of `x=0` to `(18,16)` yields `rrns_decode_single_error([0,0,0,18,16,0], mods, 4) == 2431` silently (`0` error raised!).
  8. **`BraidIndex` diff (`89 -> 96` via `tools/braid_matcher.py`):** `unresolved_locks` drops `49 -> 48` (`10` cancelled - `9` new). `REALITY_PATTERNS_FRONTIER_DEC05.md:113` mislists `3` already-keyed items (`P463`, `P464`, `kill:qsi_moe_zero_sum_simplex`) and omits `P454` & `P469`.

---

## 2. Blinded Multi-Arch External Panel Provenance (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --timeout 480`, `rc=0`, `278.7s`, `11,012 B` log -> **`REVISE`** (`P0: 1 | P1: 9 | P2: 8`).
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `60.7s`, `9` RO `read_file` tool calls (`0` shell/write), `161,490 B` JSON log -> **`REVISE`** (`P0: 0 | P1: 2 | P2: 6`).
- **Full Raw Transcripts:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_REALITY_A_R1_CRITIQUES.md` (`sha256:34f83347c40523ccc68beb9e1f7387d2b9821f0392b7dc3e9838fd3721ee96f4`).
- **Panel Adjudication Notes:**
  - Confirmed `hermes`'s flagship catches (`P1` spanning-tree mis-indexing in `RP-1`, `P0` `PROVED_LEAN` fabrication, `P1` `E8` tautology, `P1` `RP-4` `dim ker R^T == 0` / no `k`-space, `P1` `BLIND_15_SEED` & lock smuggling) and `vibe`'s `P1`/`P2` catches (`RP-2` 1-direction 11-design, `RP-5` tree majority count, `RP-6` Cayley vs continuous peak, `RP-7` 143-bit vs 144-bit, `Wait:` scratch comments, `R5-2`/`R5-7` self-throws).
  - **Rejected `hermes` `P1-9` sub-claim on *single*-module aliasing (`PY:1208-1210`):** With $N \ge K + 2$ sorted moduli and $1$ corrupted module, $N - 1 \ge K + 1$ moduli remain uncorrupted with product $> M_K$, so `full_val < M_K` cannot happen on a 1-module slip (`900:900` confirms). Replaced with the **live-reproduced 2-module silent misdecode** (`x=0 -> 2431` via `PY:1214-1222`) and unguarded `pow(..., -1, m)`.
  - **Rejected `hermes` `P2-1` (`CARDS:9-10` `47.0` vs `DOC:27` `43.2300`):** Verified `tools/braid_matcher.py:2629` (`compute_exact_smith_score`) computes pairwise braid EV/cost from key+target cards and `EVIDENCE_MULTIPLIER_Q` (though that multiplier itself is distorted by `P0-1`).

---

## 3. Per-Pattern Verdict Matrix (`RP-1..RP-7`)

| Pattern | Status | Verified Exact Results | Blocking / Non-Blocking Gaps | Novelty (`Law 4`) |
|---|---|---|---|---|
| **RP-1** | **REVISE** | Matrix-Tree `1:100` equilibrium null (`m=1,2`) & `8198.76x` driven ratio; TUR `2.1972 > 2` via positive odd `artanh` terms | **`P1-1`** `t0,t1,t2` spanning-tree sum mis-indexed (`q1*p2`, `q2*p0`, `q0*p1`); **`P1-9`** single param point `(f=100, m=1,2)`; **`P0-1/2`** `BLIND_15_SEED`, `CAUSAL_DAG`, `P469`/`P459` lock smuggling | `N0` Hopfield/Barato-Seifert + `N1` Lean `GAP.md` catch |
| **RP-2** | **REVISE** | `120` 600-cell `Q(sqrt(5))` vertices exact (host proved `0/1364` monomial fails deg `1..11`); `49:40000` along `u=(1,2,2,4)/5` | **`P0-1`** fabricated `PROVED_LEAN` tag (`CARDS:73`); **`P1-2`** unfalsifiable `E8` split; **`P1-3`** 1-direction check + direction-dependent `D4` defect; **`P1-8`** `R5-2` self-throw; **`P1-9`** missing *Girih* matrix | `N0` Elser-Sloane / Lu-Steinhardt |
| **RP-3** | **REVISE** | `analyze_crn_topology` `(n,l,s,delta)` & SCC WR exact; `c*=(4:9,4:9,1:9)` `f(c*)=0`; `delta=1` Schlogl & unilateral null valid | **`P1-4`** `dV/dt` & `(x-c*).f(x)` omitted despite comments; `c*` hardcoded; `30.33x` is 5-step Euler `dt=1/6`; **`P0-1/2`** `BLIND_15_SEED`, `P455`/`kill:qsi` overclaiming | `N0` Feinberg-Horn-Jackson |
| **RP-4** | **REVISE** | `dim ker R - dim ker R^T = 1`, `65536:1`/`1:65536`/`1:1`, and 2D truss `18:1` (`||u5||^2/||u2||^2`) zero-strain mode exact | **`P1-5`** no Bloch $R(\mathbf{k})$/winding; `dim ker R^T == 0` (no self-stress); `sym_null` is $8\times 9$ not $B^\top B$; **`P1-8`** 0 `R5` controls; **`P0-1/2`** `BLIND_15_SEED`, `P465`/`P456` nullspace smuggling; **`P2-2`** energy wording | `N0` Maxwell-Calladine / Kane-Lubensky / Rocks-Nagel |
| **RP-5** | **REVISE** | `[[5,1,3]]` `6x12` `F2` symplectic `20:20` unitary vs GHZ `0:20` exact (`d=4` on host) | **`P1-6`** `305:323` is a hardcoded tree majority count disconnected from `F2`; **`P0-1/2`** `BLIND_15_SEED`, `SYCOPHANTIC_COUNCIL`/`PDF_INJECTION`/`P454` smuggling | `N0` Laflamme / Pastawski-Yoshida-Harlow-Preskill |
| **RP-6** | **REVISE** | `1:1` reciprocal contraction & `54.31x` discrete Cayley peak exact (`401 e^-2 = 54.27x` continuous) | **`P1-8`** 0 `R5` controls; **`P1-9`** `K` plugged into `1/(1-alpha^2)` instead of eigenvectors; **`P0-1/2`** `BLIND_15_SEED`, `P463`/`kill:d3` overclaiming; **`P2-1`** Cayley vs continuous | `N0` Fruchart-Vitelli / Petermann |
| **RP-7** | **REVISE** | `(6,4)` `900:900` 1-slip & `139`-bit Byzantine recovery valid; `16,796` cliff exact | **`P1-7`** live-reproduced silent 2-module misdecode (`0 -> 2431`), 3-offset sample labeled exhaustive, unguarded `pow`; **`P0-1/2`** `BLIND_15_SEED`, `P458`/`P472` smuggling; **`P2-3`** 143-bit vs 144-bit | `N0` Burak-Fiete / RRNS |

---

## 4. Detailed Findings (`P0: 2 | P1: 9 | P2: 7`)

### `P0` — Blocking Defects

1. **`P0-1` — Fabricated Card Evidence Tiers & Premature `VERIFIED` Status (`CARDS_REALITY_FRONTIER_CANDIDATES.json:11,63,73,118,128,169,179,229,239,281,291,335,345,388` + `REALITY_PATTERNS_BRAID_PREVIEW.json`):**
   - `TMP_RP2` (`:73`) sets `"evidence_tag": "PROVED_LEAN"` (`6/5 = 1.2x` weight in `tools/braid_matcher.py:129`) with **zero** Lean proofs in the package (only `DOC:63` notes an upstream `RP-1` repo leaves `TURBound` unproved).
   - `TMP_RP1`, `TMP_RP3..TMP_RP7` (`:11,128,179,239,291,345`) set `"evidence_tag": "BLIND_15_SEED"` (`11/10 = 1.1x` weight) and all `7` cards set `"status": "VERIFIED"`, yet `verify_reality_patterns_dec05.py` runs **zero** 15-seed blind benchmarks (`tools/braid_matcher.py:3128`) and **zero** `sm_86` LUTs or LLM/MoE runs (`CARDS:102-106`).
   - **Impact:** `braid_matcher.resurrect_kills()` (`tools/braid_matcher.py:2944`) accepts `"PROVED_LEAN"`/`"BLIND_15_SEED"` directly, inflating Smith EV/cost and certifying `26` unverified resurrections (`REALITY_PATTERNS_BRAID_PREVIEW.json`).
   - **Fix:** Keep candidate cards isolated as `CONDITIONAL` (never ingest into `operator_cards.json` as `VERIFIED`/`PROVED_LEAN`/`BLIND_15_SEED`); either extend `tools/braid_matcher.py` with a non-resurrecting `STAGE1_EXACT_Q` tier (`<= 1/1` multiplier) or hold ingestion until genuine Lean / 15-seed / silicon gates execute.

2. **`P0-2` — `Law 5` Cross-Domain Vocabulary Smuggling in `cancels_locks` & Resurrection Claims (`CARDS_REALITY_FRONTIER_CANDIDATES.json:14-23,131-134,182-185,242-245,294-303,348-351` + `REALITY_PATTERNS_FRONTIER_DEC05.md:27-33,64,76,83,87,91,95,113`):**
   - While `DOC §3.1-3.7` writes `NO_FORCED_BRIDGE` walls, the card `cancels_locks` and `braid_matcher` resurrection claims bridge across incompatible mechanisms via shared keywords:
     - `RP-7` -> `P458` (`GALACTIC_BITWIDTH_EXCEEDS_127B`): `P458`'s lock (`cartography/operator_cards.json:1476-1532`) is `W0 = exp(40000) > 10^17371` (`> 57,700` bits) in Lean 4 ABC proofs; `143`-bit RRNS cannot represent `exp(40000)`.
     - `RP-7` -> `P472` (`TEST_TIME_THOUGHT_COMPUTE_AND_POSITION_ID_WALL`): `P472`'s lock is `200-750` test-time CoT tokens per `K=8` chunk (`25x-94x` latency), not modular integer arithmetic.
     - `RP-4` -> `P465` (`LOW_RANK_EDIT_NULLSPACE_BYPASS`, `SEQUENTIAL_UNWHITENED_EDIT_ILL_CONDITIONING`) & `P456` (`INDEPENDENT_ADDITIVE_STEERING_NULLSPACE_WALL`): 2D truss bar compatibility `ker R` shares only the word `"nullspace"` with LLM weight-edit GCG suffix routing and linear representation steering.
     - `RP-1` -> `P469` (`ADAPTIVE_POSTSELECTION_ERROR_BLOWUP`), `P459` (`STATIC_UNADAPTIVE_CURRICULUM_BOUND`), `thread:14_halo` (`PASS1_SAMPLE_POWER_AND_DYADIC_BIAS`): Hopfield CTMC proofreading does not resolve `BQP^{PostBQP}` complexity non-closure, DCLM web curricula, or 2-way pigeonhole CI distortion; `RP-1` also claims `CAUSAL_DAG` (`CARDS:21,58`) despite strictly requiring cycle affinity $A_C > 0$.
     - `RP-5` -> `thread:14_halo` (`SYCOPHANTIC_COUNCIL`), `thread:13` (`MULTI_CHANNEL_VISUAL_PDF_INJECTION`), `P454` (`CA_PARITY_CONVERGENCE_TIME_UNBOUNDED`): quantum stabilizer codes do not cure LLM council sycophancy or PDF injection.
     - `RP-3` -> `P455` (`RL_UNCLIPPED_IS_ESS_COLLAPSE`), `RANK_DEFICIENT_CHANNEL`, `kill:qsi_moe_zero_sum_simplex`; `RP-6` -> `P463`, `kill:d3`: asserted without any MoE/RL/sampler experiment.
   - **Fix:** Purge all keyword-matched software/LLM locks lacking an explicit mathematical/empirical reduction; keep `RP-1` out of `CAUSAL_DAG`; add explicit domain-scope tests before any card claims a stack-wall cancellation.

---

### `P1` — High-Severity Mathematical, Verification & Negative-Control Defects

1. **`P1-1` (`RP-1`) — Mis-indexed Ring Spanning-Tree Sum `s_trees` (`verify_reality_patterns_dec05.py:328-336,344`):**
   `t0, t1, t2` (`:328-330`) contain `q1*p2`, `q2*p0`, `q0*p1` (mixing two outgoing edges from the same vertex instead of true in-trees `q0*p2`, `p0*q1`, `q2*p1`). Cancelled by symmetry/coincidence on `tur_homog` & `tur_hetero` (`33/4 == 33/4`), but **live-reproduced** failing `ERR_KOZA_FLUX_MISMATCH` on `([7,11,13], [2,3,5])` (`S_code=438 != S_true=444`), which also corrupts `two_d` (`:344`) and `tur_product_lower_bound` (`:361`). **Fix:** Replace with exact in-trees (`t0 = p1*p2 + q0*p2 + q0*q1`, `t1 = p2*p0 + p0*q1 + q1*q2`, `t2 = p0*p1 + q2*p1 + q2*q0`) and sweep non-symmetric rate vectors.
2. **`P1-2` (`RP-2`) — Unfalsifiable `E8 -> H4` Shell Split (`verify_reality_patterns_dec05.py:576-590`):**
   `shell_1 = len(h4_120)` is already `120` by `:510` (never evaluates `Q_E8` or shell disjointness), and `shell_2` scales unit `v` by $\tau^{-1}$, forcing $N(\tau^{-1} v) = (3-\sqrt{5})/2$ and `q_e8_val == 2` identically so `ERR_E8_240_ICOSIAN_SHELL_SPLIT` cannot fire. No 8D $E_8$ roots or $4 \times 8$ Elser-Sloane matrix are built. **Fix:** Construct all `240` $E_8$ roots in $\mathbb{R}^8$, apply the explicit $4 \times 8$ folding projection, and verify `[120, 120]` distinct shells.
3. **`P1-3` (`RP-2`) — Single-Direction `11`-Design Check & Direction-Dependent `D4` Defect (`verify_reality_patterns_dec05.py:629-665`, `DOC:28,69,133`, `CARDS:85`):**
   Tests `shell_moment` along one vector `u=(1,2,2,4)/5` (`:629-656`) and slices `.a` silently dropping `.b` (`:663-664`). Host verified all `1,364` degree-`1..11` monomials pass (`0` fails), **and** verified `D4` degree-6 defect `49:40000` is specific to `u=(1,2,2,4)/5` (`(1,0,0,0)` yields `1:64`). **Fix:** Check all degree-`1..11` monomials directly (asserting `.b == 0`) and clarify `49:40000` is directional.
4. **`P1-4` (`RP-3`) — Omitted Lyapunov `dV/dt` Verification & Euler-Step vs Continuous-ODE Conflation (`verify_reality_patterns_dec05.py:810-865`, `DOC:29,75,134`):**
   Comments `:810,830-833` promise Horn-Jackson `dV/dt < 0` and `(x-c*).rhs_d0(x) < 0`, yet `:834-845` only checks `sum(vel)==0` and `vel!=0` (host confirmed `(x-c*).vel < 0` on all `36` grid points). `c*` is hardcoded (`:816`), $k > 0$ universality is untested beyond `(1,4,1)`, and `"30.33x contraction"` is `5` discrete Euler steps (`dt=1/6`) from one initial point (`KILL_RP3_CONVERGENCE_WEAK` also omitted from `DOC:134`). **Fix:** Evaluate `(x-c*).vel` and rational `dV/dt` bounds across multiple $k > 0$, and label the Euler map explicitly.
5. **`P1-5` (`RP-4`) — Missing $k$-Space Winding, `dim ker R^T == 0`, and Rectangular "Laplacian" Null (`verify_reality_patterns_dec05.py:873-897,905-907,961-1024`, `DOC:81-82`, `CARDS:192`):**
   No Bloch $R(\mathbf{k})$ or winding $R_{T,j}$ is computed (`:873-897`); `sym_null` (`:1013`) uses the $8\times 9$ chain instead of $9\times 9$ symmetric $L = B^\top B$ (`index = 0`); and `r_unpruned` (`:991`, `8x8` vs docstring's `9`-bar claim) was verified to have **`dim ker R^T == 0`** (`0` self-stresses to convert via Sherman-Morrison). **Fix:** Either add an overconstrained (`9`-bar) truss with `dim ker R^T >= 1` + $k$-space winding check, or align prose to finite open chain & kinematic lever.
6. **`P1-6` (`RP-5`) — `305:323` Wedge Recovery Disconnected from `F2` Stabilizers (`verify_reality_patterns_dec05.py:1090-1111`, `DOC:31,86,136`, `CARDS:251,260`):**
   `:1096-1109` evaluates only a 2-level majority count (`b_alive >= 3`, `surviving_internal >= 3`) on a 5-ary tree, completely disconnected from `happy_6leg` / `rank_f2` (`CARDS:260` writes self-contradictory `HYPERBOLIC_TREE`). **Fix:** Run `rank_f2` syndrome/erasure decoding on the composed 6-tensor check matrix or scope prose to a tree threshold count.
7. **`P1-7` (`RP-7`) — Silent 2-Module Misdecode in `(6,4)` RRNS (`d_min=3`) & 3-Offset "Exhaustive" Claim (`verify_reality_patterns_dec05.py:1199-1223,1241-1255,1341-1351`, `DOC:95`, `CARDS:358,372`):**
   **Live-reproduced:** Because $N - K = 2 \implies d_{\min} = 3$, `x=0` and `x'=2431` differ in 3 modules (`19,23,29`), so corrupting 2 modules `(19,23)` causes `rrns_decode_single_error` (`:1214-1222`) to **silently return `2431`** rather than failing closed (`ERR_RRNS_AMBIGUOUS`), refuting `DOC:95`, `CARDS:372`, and `R5-6` (`:1341-1351`). Also `rrns_decode_single_error` lacks internal coprimality/range guards (`pow` raises bare `ValueError`), and `:1248` tests only 3 offsets `(1, m//2, m-1)` across `50` positions (`900` trials), not `"all non-zero offsets"` (`:1241`). **Fix:** Add $N \ge K + 3$ ($d_{\min} \ge 4$) for simultaneous 1-error correction + 2-error detection, validate moduli/residues internally, and accurately scope the `900`-trial sweep.
8. **`P1-8` (`R5`) — Non-Domain-Valid Self-Throws (`R5-2`, `R5-7`) & Missing `RP-4`/`RP-6` Controls (`verify_reality_patterns_dec05.py:1289-1361`, `DOC:9,119`):**
   `R5-2` (`:1300-1307`) checks `QSqrt5(2,0) == QSqrt5(1,0)` without calling `build_h4_600cell_unit_vertices()`; `R5-7` (`:1353-1359`) only calls `q_ratio(1,0)`; `R5-3` tests self-loop input validation; `R5-6` passes on `0` candidates rather than guarding misdecode; and `RP-4`/`RP-6` have **zero** `R5` entries in `run_r5_negative_controls()`. **Fix:** Route `R5-2` through vertex validation, replace `R5-7` with a real domain failure, and add `R5` physical boundary controls for `RP-4` (locked/buckled) and `RP-6` (non-Hurwitz $\alpha > 1$ / unstable).
9. **`P1-9` (`RP-1, RP-2, RP-6`) — Closed-Form Shortcuts & Single-Point Parameterization (`verify_reality_patterns_dec05.py:374-401,667-676,1169-1172`):**
   `RP-2` *Girih* check (`:671-676`) never builds the substitution matrix or tiling (only verifies $\tau^2 \cdot \tau^{-2}=1$, $\tau^2+\tau^{-2}=3$, and $(3-223/100)/2 = 77/200 < 1/2$); `RP-6` Petermann (`:1170-1172`) plugs `99/100` into $1/(1-\alpha^2)$ instead of computing eigenvectors $L, R$ of $J(\alpha)$; `RP-1` states $\eta_m \to \eta_0^{m+1}$ from one fixed `(f=100, k_fwd=1/10, m in {1,2})` tuple. **Fix:** Compute the actual *Girih* matrix, Petermann eigenvector inner-product ratio, and a multi-parameter `RP-1` sweep.

---

### `P2` — Non-Blocking Hardening & Documentation Accuracy

1. **`P2-1` (`RP-6`, `PY:1132-1167`, `DOC:90,137`):** Docstring cites continuous `t=10` peak ($401 e^{-2} = 54.269$), while `54.31x` (`54.314535`) comes from `40` discrete Cayley steps (`dt=1/2, T=20`); clarify propagator distinction.
2. **`P2-2` (`RP-4`, `PY:997-1004,1014-1015`, `DOC:82,135`, `CARDS:192`):** `18:1` (`||u5||^2/||u2||^2`) is a displacement-squared lever ratio at `0` elastic strain, not `"energy gain"`; `DOC:135` shows inequality bounds while code asserts exact equalities `18`, `65536:1`, `1:65536`.
3. **`P2-3` (`RP-7`, `PY:1258-1280`, `DOC:33,95`, `CARDS:358`):** `m_143b.bit_length() == 144` covers full `143`-bit unsigned range `[0, 2^143)` (and `big_x` is `139`-bit), not full `144`-bit integers.
4. **`P2-4` (`PY:127-129,316-318,1396-1398`):** `--selftest` CLI flag is parsed and unused; `nullspace_q` indexes `mat[0]` without an empty-matrix guard; `tur_3state_ring_exact` asserts `j0 == j1` without checking `j1 == j2`.
5. **`P2-5` (`PY:324,339,521-585,603,799,906-954`):** Author scratch `"Wait:"` deliberation comments remain throughout; `RP-4` docstring says `9` bars vs `8` actual (`7` pruned + `1` extra).
6. **`P2-6` (`CARDS:9-10,100-107,118`):** `ev_num`/`cost_num` priors (`94/2=47.0`, `91/2=45.5`) are uncalibrated heuristics, and `TMP_RP2` claims `VERIFIED` while listing an `OPEN` `P2` lock for an unimplemented `sm_86` `Q(sqrt(5))` LUT.
7. **`P2-7` (`DOC:3,42,63,113` vs `BRAID_PREVIEW`):** `DOC:113` misidentifies the `10` newly unlocked zero-key walls (listing `P463`, `P464`, `kill:qsi_moe_zero_sum_simplex`, which already had keys, while omitting `P454` & `P469` from the true `unres89 - unres96` diff); external `33/33` HTTP `200`, `GAP.md`, and repo license tags were out-of-snapshot and not re-fetched under `$0` audit.
