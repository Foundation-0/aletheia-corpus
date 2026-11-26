# Track S154 Report (`EXP-Q25e` Part B / `PREREG-W11`) — Exact-$\mathbb{Q}$ Farkas & Delsarte Dual-Certificate Optimization Benchmark

- **Preregistration Anchor:** `notes/portals_wave11_2026_11_25/PREREG_WAVE11_FRONTIER_SYNTHESIS.md` §5 (`SHA-256 = 000ac0e33c9fcde5b64b09314b489bc774ac186964af26ba48c20ae57446b71a`)
- **Part B Preregistered Verdict (`PREREG-W11` §5.2):** **`CONFIRMED`** (`100%` `R5` kill of float-infeasible, sign-flipped, `1/10^9`-violating, rank-deficient, and AST-impure duals; `100%` exact gain retention under seeded row/column and vertex/edge permutation obfuscation vs. the `>= 50%` gate; `35.29×` sparse exact-$\mathbb{Q}$ verification speedup & `9.38×` fraction-free `fangcheng` speedup on `N = 48` structured Quotient-LP under `CS-08` `1.06 s <= 300 s` CPU parity; honest `23.56×` `W11-OBS-7` slowdown disclosure on the tractable `N = 6` small control).
- **Execution Regime:** Pure Python 3 stdlib (`int`, `fractions.Fraction`, `math.gcd`, `math.isqrt` ONLY), CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`), `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero laptop power or energy figures claimed anywhere).
- **Canonical Self-Bound Artifacts:**
  - Deterministic mathematical certificate: `s154_exact_farkas_delsarte_certificate.json` (`payload_sha256 = 5c84338b0c65ccafb55541a4d77ff3be4eeeb00de5c9f6557d54ad754f6fe0cd`, `certificate_sha256 = 227f4189a84191dd181c5b434fb43058d25cc8196c5227613a2186d2c637c138`).
  - Live `CS-08` integer-nanosecond timing receipt: `s154_cs08_timing_benchmark.json` (`payload_sha256 = a99d0be6deb1bb5be6eb120db959cb0e5ae64404b080cf0bd958b2caafc9648d`, `benchmark_sha256 = 12c434522819869212400a81b5bdffc93fb5c0181071449c70cd3ca39d27b0fb`).

---

## 1. Epistemic Grounding (`SOP-16` RAG Interposition & Cross-Repository Synthesis)

Prior to implementation, `tools/epistemic_rag_graph.py --interpose` and `--query` linked `PREREG-W11` §5 against existing expedition formalizations and public repositories:
- **`Foundation-0/quotient-lp-bounds` (`isPrivate == false`):** `main @ 0262658` (exact 1-Lipschitz Quotient LP + constructive Farkas shortest-path arborescence dual flow in `verify.py`) and open PR `#5` (`expedition/farkas-peeling-and-doob-homotopy @ 5abedac9f1933aed98c9866efb135ea0b5093906`).
- **`Track S144` (`track-s144-eastasia-egypt-maya-operators/`):** Fraction-free integer `fangcheng` Gaussian elimination (*Jiǔzhāng Suànshù* Ch. 8) eliminating intermediate rational `gcd` blowup (`cert_sha = e5c3d119...`).
- **`Track S149` (`track-s149-cave-expedition-historical-theorems/`):** `AUDIT-010` zero-log Farkas obstructions anchored to Zu Chongzhi's `355/113` and Al-Fārābī's `53-TET` Holder comma (`cert_sha = 68bf857e...`).
- **RAG Graph Anchors:** `portal:P010`, `math0#49` (Sokoban Farkas lower bounds), `gfq-codes#19` (Delsarte Krawtchouk scan), `point-charges#23` (Bareiss/`fangcheng` exact rank), and `formal-claims-audit#16` (pure-$\mathbb{Q}$ AST linting).

**Law-4 Honest Novelty Classification:**
- **`N0` (Classical Foundations):** LP strong duality, Farkas's Lemma, binary Krawtchouk–Delsarte Plotkin/Hadamard dual polynomials ($y_1 = 1, y_2 = 1/m$), shortest-path arborescence dual routing, and Bareiss/`fangcheng` fraction-free integer elimination.
- **`N1` (Verified Engineering & Empirical Synthesis):** Unified zero-float, zero-`ast.Div` exact-$\mathbb{Q}$ primal/dual + active-support rank verifier (`verify_s154_exact_farkas_delsarte.py`), seeded permutation-obfuscation certification across Delsarte and Quotient-LP families, and live `CS-08` timing separation showing both where sparse exact-$\mathbb{Q}$ checking (`35.29×`) and `fangcheng` (`5.03×–9.38×`) beat naive dense `Fraction` pivoting and where full certification incurs a `23.56×` slowdown on trivial small controls (`W11-OBS-7`).

---

## 2. Hardened Pure-$\mathbb{Z}/\mathbb{Q}$ AST Purity Gate

`verify_s154_exact_farkas_delsarte.py` enforces self-auditing AST purity (`verify_ast_purity`, `9,931` AST nodes checked):
- **`ast_div = 0`:** Zero Python `/` division operators anywhere (including `Path / ...`); rational division uses integer cross-multiplication `q_div(a, b)` and paths use `Path.joinpath(...)`.
- **`float_literals = 0`, `float_calls = 0`:** Zero floating-point literals, zero `float(...)` calls, and zero `numpy`/`scipy`/`decimal`/`cmath`/`statistics` imports.
- **`forbidden_math = 0`:** Only `math.gcd` and `math.isqrt` are permitted; binomial coefficients use pure-integer `exact_binom`.
- **`fraction_str_calls = 0`:** Zero `Fraction(str)` or `Fraction(f"...")` calls; rational strings parse strictly via `int` splitting into `Fraction(num, den)`.
- **`bare_asserts = 0`:** Every guard routes through `require_ok(...) -> S154Error` so `-O` optimization cannot disable checks.

---

## 3. Certified Mathematical Families & Obfuscation Retention (`s154_exact_farkas_delsarte_certificate.json`)

### Family 1 — Exact-$\mathbb{Q}$ Delsarte Krawtchouk Coding LP (`(n, d) = (2m, m)`)

For binary codes with $n = 2m$ and $d = m$, the exact dual polynomial $F(i) = 1 + K_1(i) + \frac{1}{m} K_2(i) = \frac{2}{m}(m - i)(2m - i)$ gives exact dual weights $y_1 = 1, y_2 = 1/m, y_{k \ge 3} = 0$, matching the Plotkin/Hadamard/Reed–Muller primal distance distribution $A_m^* = 4m - 2, A_{2m}^* = 1$ with **exact zero duality gap (`0/1`)** and **full-rank `2/2` active support** certified by `fangcheng_rank_z`:

| Instance `(n, d)` | Singleton | Hamming | Exact Delsarte Bound | Tightening vs. Hamming | Dual Nonzeros `(y_1, y_2)` | Active Rank | Obfuscated Perm Retention |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `(8, 4)` ($H_8$) | `32` | `28` | **`16/1`** | `12/1` | `(1/1, 1/4)` | `2/2` | — |
| `(12, 6)` ($H_{12}$) | `128` | `51` | **`24/1`** | `27/1` | `(1/1, 1/6)` | `2/2` | — |
| `(16, 8)` (`RM(1,4)`) | `512` | `94` | **`32/1`** | `62/1` | `(1/1, 1/8)` | `2/2` | **`1/1` (`100%`)** (`seeds 154016/154116`) |
| `(20, 10)` ($H_{20}$) | `2,048` | `169` | **`40/1`** | `129/1` | `(1/1, 1/10)` | `2/2` | **`1/1` (`100%`)** (`seeds 154020/154120`) |

### Family 2 — Exact-$\mathbb{Q}$ 1-Lipschitz Quotient LP + Farkas Flow (`Foundation-0/quotient-lp-bounds`)

On the structured $6 \times 4 \times 2$ cyclic mode-switch quotient graph (`N = 48` vertices, `240` directed edges, `288` LP rows, rational weights in $\{3/4, 1, 5/4, 3/2, 7/4\}$ and rational demands $\mu_u \in \{1/2, 1, 3/2\}$):
- **Original instance:** `primal_obj = dual_obj = 535/4`, `duality_gap = 0/1`, verified identically by both dense `verify_lp_primal_dual_q` (`active_support_rank = 48/48` via `fangcheng_rank_z`) and sparse `O(|E| + N)` `verify_quotient_lp_sparse_q`.
- **Seeded vertex/edge permutation obfuscation (`seeds 154048/154049`, re-synthesized from scratch on permuted IDs & edge order):** `primal_obj = dual_obj = 535/4`, `active_support_rank = 48/48`, **exact bound retention `1/1` (`100%`)**.

### Family 3 — `Track S149` `AUDIT-010` Zero-Log Farkas Infeasibility Certificate

- On the 4-node Zu Chongzhi `355/113` interval cone ($[355/113, 4], [2, 3], [2, 3], [355/113, 4]$), exact integer Farkas ray $y = (0, 1, 1, 0, 1, 0, 0, 1) \in \mathbb{Z}_{\ge 0}^8$ satisfies $A^\top y = 0$ and $b^\top y = \mathbf{-32/113 < 0}$, certifying global infeasibility with zero logarithms and zero floats.
- Both 3-node local sub-cones are certified explicitly feasible: `{0, 1, 2}` via $(\alpha_0, \alpha_1) = (355/113, -16/113)$ and `{1, 2, 3}` via $(307/113, 16/113)$.
- Cross-checked pure-BigInt `53-TET` Holder comma: $3^{53} - 2^{84} = 40{,}432{,}553{,}845{,}953{,}101{,}497{,}907 > 0$.

---

## 4. Live `CS-08` Wall-Clock Benchmark & Honest `W11-OBS-7` Slowdown Control

All timings were collected via `time.perf_counter_ns()` exact integer nanoseconds (`0` floats, single-threaded CPU, `total_benchmark_ns = 1,058,822,640 ns = 1.059 s << 300 s`):

### 4.1 Dense Structured Integer Linear Basis Scaling (`5` Repeats Each)

| Dimension | `fangcheng_solve_z` (`ms`) | Naive Dense `Fraction` (`ms`) | `O(n^2)` Exact Verify (`ms`) | `fangcheng` vs. Naive (`Q` / approx) | Verify vs. Naive (`Q` / approx) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `12 × 12` | `2.33` | `11.71` | `2.59` | `11709261/2326718` (**`5.03×`**) | `1301029/287950` (**`4.52×`**) |
| `16 × 16` | `5.97` | `30.73` | `3.99` | `10243623/1991588` (**`5.14×`**) | `30730869/3994760` (**`7.69×`**) |
| `20 × 20` | `9.71` | `63.89` | `6.63` | `63887743/9713343` (**`6.58×`**) | `63887743/6633610` (**`9.63×`**) |

### 4.2 Structured `N = 48` Quotient-LP (`240` Edges, `288` Rows, `5` Repeats)

| Routine | Total Wall-Clock (`ms`) | Exact Rational Ratio vs. Naive Solve |
| :--- | :---: | :---: |
| `active_basis_naive_fraction` (`48×48` dense `Fraction` Gauss) | `420.12` | `1/1` (`1.00×`, baseline) |
| `dense_lp_verify` (`O(M N)` dense matrix product) | `317.53` | `420123024/317534988` (`1.32×` — dense zero-padding bottleneck) |
| `active_basis_fangcheng` (`48×48` fraction-free `Track S144`) | `44.78` | `46680336/4975583` (**`9.38×`** speedup) |
| **`sparse_farkas_verify` (`O(|E| + N)` exact-$\mathbb{Q}$ flow check)** | **`11.90`** | **`420123024/11903567` (`35.29×` vs. naive; `26.68×` vs. dense verify; `3.76×` vs. `fangcheng`)** |

### 4.3 Honest `W11-OBS-7` Tractable Small-Instance Control (`N = 6`, `30` Edges, `50` Repeats)

- **Direct uncertified SPFA distance evaluation:** `3.62 ms` (`3,616,449 ns`).
- **Full certified dense LP + Farkas dual + `fangcheng_rank_z` pipeline:** `85.22 ms` (`85,220,938 ns`).
- **Measured Overhead / Slowdown:** **`85220938/3616449` (`≈ 23.56×` slower, `slowdown_observed = true`)**.
- **Takeaway (`W11-OBS-7` Confirmed):** On trivial tractable graphs, building dense LP matrices and full-rank proofs adds real overhead (`23.56×`), AND even on `N = 48` sparse graphs, naive dense matrix checking (`317.53 ms`) wastes `26.68×` over sparse `O(|E| + N)` Farkas certificate checking (`11.90 ms`). Exact-$\mathbb{Q}$ dual certificates win decisively once structure and sparsity are exploited (`35.29×` vs. naive exact solving) while guaranteeing zero floating-point tolerance escapes.

---

## 5. `R5` Refusal Suite, Mutation Coverage & Artifact SHA-256 Manifest

- **Explicit `R5` Refusal Fixtures (`test_s154_r5.py`, `9/9` test classes/methods OK ×3 `-I`):**
  - Sign-flipped dual (`y_i = -1/10^9`), negative primal (`x_j = -1/10^9`), `1/10^9` primal infeasibility, `1/10^9` dual infeasibility, `1/10^9` duality gap (both `"max_le"` and `"min_ge"` LP senses + sparse Quotient-LP + Farkas infeasibility), rank-deficient active support (duplicate tight rows rank `1 != 2`), inactive row in support, float injection (`-2.0`, `-1.0`, `0.0`), all hardened AST purity rejections (`ast.Div`, `Path / str`, `assert`, `1.5`, `float(1)`, `numpy`/`scipy`, `math.log`, `math.comb`, `Fraction("1/2")`, `Fraction(f"...")`), JSON float/`NaN`/leak rejection, and re-signed SHA tamper rejection (CLI exit `2`).
- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `--check s154_exact_farkas_delsarte_certificate.json`: bit-identical `certificate_sha256 = 227f4189a84191dd181c5b434fb43058d25cc8196c5227613a2186d2c637c138` ×3.
  - `--check-bench s154_cs08_timing_benchmark.json`: `PASS_BENCH` (`12c43452...`) ×3.
  - `test_s154_r5.py -v`: `9/9 OK` ×3.
- **Exhaustive Mutation & AST `BoolOp` Kill Rates (`verify_s154_exact_farkas_delsarte.py`):**
  - `aletheia mutate --work-root . --add-cwd --max-mutants 0 --timeout 25 --workers 4` (default): **`134 / 134 = 100.0%`** (`survived = 0`, `truncated = False`).
  - `aletheia mutate --guards require_ok --work-root . --add-cwd --max-mutants 0 --timeout 25 --workers 4`: **`134 / 134 = 100.0%`** (`survived = 0`, `truncated = False`).
  - Whole-file AST `BoolOp` mutation: **`24 / 24 = 100.0%`** (`survived = 0`).
- **Verified Artifact SHA-256 Manifest (excluding this report and `README.md`, hashed post-write):**
  - `verify_s154_exact_farkas_delsarte.py`: `5c583509e65fae2c833c569c5f656c151df24951f0775aaa84d7ad3c27201f0e`
  - `test_s154_r5.py`: `9b02cbb9c0dc65046f52fbcb44536d8ca8b3e0dc740fda311f8997e81b091c55`
  - `s154_exact_farkas_delsarte_certificate.json`: `4b8cb12a3006463e18c8c82a25fa11955010a794bc7f905063503adae4166ffc`
  - `s154_cs08_timing_benchmark.json`: `573aab4c4cb0ea736e243ffa11a53497fb0431cf9e2c968004a521d970952a59`
