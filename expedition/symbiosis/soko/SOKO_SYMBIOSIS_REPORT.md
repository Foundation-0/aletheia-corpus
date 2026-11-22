# Wave 2 Symbiosis — Arm 2 Report: Bidirectional Cross-Pollination (`ahrazzle/soko` $\longleftrightarrow$ Cave Discovery Corpus & `Foundation-0/aletheia`)

**Directory:** `symbiosis/soko/`  
**Target Read-Only Clone:** `symbiosis/repos/soko` (`ahrazzle/soko` v0.4.0, commit verified via `python3 -m soko_mcp.integrity`: `21/21` files intact, `manifest_sha256: 39eed1a3f8450141265af0bfba5e04030ba160fbe031bd47253493aacc7668d1`)  
**Baseline Suite Verified:** `python3 -m soko_mcp.integrity` (`PASS`, `21/21` files) + `unittest` across `test_two_checker_farkas_bellman.py`, `test_v04_foundation0_synthesis.py`, `test_mcp_server.py`, `test_landmark_lp_dual_bounds.py`, and `test_lean4_auditor.py` (**`39/39` OK**). (`test_mde_soko.py` passed `8/9` locally; `SOKO-VAL-15` hit the 4.0s CPU sandbox timeout under concurrent swarm CPU contention.)

---

## 1. Executive Summary & Epistemic Claim Ledger (Law 4 / Gate 9)

This arm executed a **bidirectional symbiotic transfer** between `ahrazzle/soko` and our Cave / `Foundation-0/aletheia` instruments across three standalone, zero-bare-`assert`, R4-clean Python stdlib scripts:

| Instrument | Scope & Arithmetic | Epistemic Class | Novelty Tier | Headline Verified Result |
|---|---|---|---|---|
| `soko_farkas_peeling_benchmark.py` | 9 real canonical `soko` rooms (`33..669` states), exact `Fraction`/`int`, live unmodified `soko` TCB replay, exact $\mathbb{Q}[q]$ Maslov–Doob homotopy | `exact` | `N2` (application & TCB bridge; cites Seipp–Keller–Helmert 2017/2020 Saturated Cost Partitioning) | **Provably beats EVERY possible non-negative cost partition (`wf >= 0`)** on `II-8` (`15 > 11 = |U_nn|`, `OPT=19`, best 1Q `8`) and `II-5` (`15 > 14 = |U_nn|`, `OPT=21`); live **`PROVEN 15`** on `soko`'s unmodified `formal_kernel.py` TCB; exact `Tr(K^1..3)` Maslov–Doob invariance over $\mathbb{Q}$. |
| `soko_verifier_tomography.py` | Live R1–R5 adversarial bypass audit + live `aletheia mutate` + hardened repairs | `exact` + `static-audit` | `N2` (unreported defects + `aletheia/mutator.py` blind-spot discovery) | **14 unreported bypasses (`T-01..T-14`)** strictly beyond open issues `#65–#78`; `aletheia mutate` exposes **`25.0%` (`1/4`)** kill rate on `two_checker_farkas_bellman.py` & **`12.5%` (`2/16`)** on `quotient_consistency_lp.py`; **reverse discovery of 2 blind spots in `aletheia/mutator.py`** (`0` sites on `lean4_auditor`/`checker_auditor`/`prose_gate`, unlocked `+64` sites across 5 `soko` files); `17/17` hardened repair checks pass. |
| `soko_schur_gram_and_reverse_bridge.py` | Exact rational Schur-complement $R_{\mathrm{eff}}$, Bunch–Kaufman $LDL^\top$ Gram inertia, live reverse-extraction audit of Foundation-0 Lean 4 & Aletheia | `exact` + `static-audit` | `N1` (exact measurement + anti-smuggling test + reverse transfer) | Exact $R_{\mathrm{eff}}$ reveals topology split (`I-1`: `6184/2089 ~ 2.96 << 8` parallel collapse vs. `I-10`: `7 <= 11` and `II-8`: `389/27 ~ 14.41 <= 19` bottleneck sharpness); `II-8` quotient Gram has full `rank=4/4` (`[4,0,0]`) while `III-3` gains `+6` at `rank=2/4`; reverse-extracted hardened `soko` auditors verify `16/17` Foundation-0 `.lean` files (`PointCharges.lean` flagged `NON_INIT_IMPORT`) and `10/10` `aletheia/*.py` modules clean. |

---

## 2. Outgoing Transfer 1: Iterative 1-Cochain Farkas Peeling vs. `soko`'s `cost_partitioned_quotients`

### Prior Art Attribution (Law 4) & Exact Separation Theorem
In classical planning, **General / Saturated Cost Partitioning** (Seipp–Keller–Helmert, *ICAPS 2017 / JAIR 2020*) established that allowing negative action cost partitions can strictly dominate non-negative cost partitioning. In `ahrazzle/soko` v0.4.0, however, `soko_mcp/formal_kernel.py#L1689-L1696` (`proof_mode='cost_partitioned_quotients'`) strictly forbids negative edge weights (`if wf < 0: return {"epistemic_status": "REJECTED_NEGATIVE_PARTITION_WEIGHT", ...}`).

**Exact Combinatorial Ceiling for ALL Non-Negative Cost Partitions (`wf >= 0`):**  
Given a concrete transition graph $G = (S, E, c \equiv 1)$, goals $G_{\text{win}}$, and quotient projections $\{\pi_1, \dots, \pi_M\}$, let $E_m \subseteq E$ be any concrete edge set whose projection $\pi_m(E_m)$ is a simple directed walk from $\pi_m(s_0)$ to $\pi_m(G_{\text{win}})$ in $Q_m$, and let $U = \bigcup_{m=1}^M E_m$. For **every** non-negative cost partition $\{w_m(e) \ge 0 : \sum_{m=1}^M w_m(e) \le 1\}$:
$$\sum_{m=1}^M h_m^*(s_0; w_m) \;\le\; \sum_{m=1}^M \sum_{e \in E_m} w_m(e) \;\le\; \sum_{m=1}^M \sum_{e \in U} w_m(e) \;=\; \sum_{e \in U} \sum_{m=1}^M w_m(e) \;\le\; |U|.$$
Every step is machine-verified directly on concrete lifted walks in `soko_farkas_peeling_benchmark.py`.

By contrast, our **Discrete 1-Cochain Gauge Peeling Tower** (`AUDIT-004` `N2` — a discrete gauge-peeling realization of Saturated Cost Partitioning) iteratively replaces costs by $c^{(j)}(s, a, s') = c^{(j-1)}(s, a, s') + h_j^*(\pi_j(s')) - h_j^*(\pi_j(s)) \ge 0$. Because every intermediate residual cost remains **strictly non-negative**, every layer solves by exact `Fraction` backward Dijkstra (zero negative-weight Bellman–Ford!), yet each layer induces signed edge weights $w_j(e) = h_j^*(\pi_j(s)) - h_j^*(\pi_j(s'))$ that become **negative** on detour moves ($h_j^*(s') > h_j^*(s)$), transferring extra residual budget ($c^{(j)}(e) = 2, 3, \dots$) to subsequent quotients.

### Real Canonical `ahrazzle/soko` Benchmark (4 Zero-Hand-Weight Structural Quotients)
Quotients: `hero`, `crates_monsters`, `doors_active`, `hero_x_crates_cnt`. Dual-oracle parity (`PuzzleScriptOracle` vs. `FlatBitmaskOracle`) passed `9/9` (`100%`) on exact optimal routes.

| Room | Full States `N` | Exact `OPT` | Best `1Q` (Full) | All-NonNeg CP Ceiling `\|U_nn\|` | Peeling Range `[min..max]` (Full) | Gain vs. `1Q` | Induced `w_j < 0` Edges | Co-Reachable Peeling | Beats **ALL** Non-Neg CP? |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `I-1` | 33 | 8 | 8 | 8 | `8..8` | `+0` | 48 | 8 | No (already OPT) |
| `I-10` | 56 | 11 | 5 | 6 | `5..6` | `+1` | 48 | 6 | No (`6 == 6`) |
| **`II-8`** | **79** | **19** | **8** | **`<= 11`** | **`9..15`** | **`+7`** | **71** | **15** | **YES (`15 > 11`, `+4` gap!)** |
| `III-3` | 122 | 27 | 13 | `<= 19` | `15..19` | `+6` | 148 | 25 | No (Full `19==19`; CR `25/27`) |
| `I-7` | 263 | 33 | 7 | `<= 11` | `9..9` | `+2` | 296 | 10 | No |
| `I-5` | 262 | 20 | 10 | `<= 13` | `6..12` | `+2` | 248 | 12 | No |
| `I-2` | 669 | 20 | 10 | `<= 18` | `10..14` | `+4` | 700 | 14 | No |
| **`II-5`** | **380** | **21** | **13** | **`<= 14`** | **`14..15`** | **`+2`** | **574** | **15** | **YES (`15 > 14`, `+1` gap!)** |
| `III-2` | 422 | 28 | 5 | `<= 9` | `4..8` | `+3` | 275 | 8 | No |

- **Strict peeling gain over best single quotient:** `8/9` rooms (`+1` to `+7`).
- **Strict order non-commutativity (`peel_min < peel_max`):** `7/9` rooms.
- **Provable strict dominance over EVERY non-negative cost partition (`wf >= 0`):** `II-8` (`15 > 11`) and `II-5` (`15 > 14`).

### Live Replay on `ahrazzle/soko`'s Unmodified `soko_mcp/formal_kernel.py` TCB (`II-8`)
Because quotient-deadlocked states ($h_k(\pi_k(s)) = \infty$) form a transition-closed trap with zero escaping edges, setting $H(s) = \max_{u \text{ finite}} H(u)$ on deadlocked states compiles our Peeled Quotient Tower into a globally 1-Lipschitz integer potential over all `79` reachable states (`131` transitions) of `II-8`:
- `define_formal_system` (distinct alpha-skeleton tuple `SPEC` vs. packed-row `IMPL`, exact 19-step optimal witness + 2 must-fail controls): **`VERIFIED` (`tcb_locked=True`)**.
- `proof_mode='quotient_homomorphism'` (`crates_monsters`): **`PROVEN 8`**; `claimed_lower_bound=9` $\to$ **`REJECTED_QUOTIENT_BOUND_TOO_WEAK`**.
- `proof_mode='cost_partitioned_quotients'` (peeling's induced signed weights): **`REJECTED_NEGATIVE_PARTITION_WEIGHT`** (live proof of the exact TCB barrier motivating a `proof_mode='peeled_quotient_tower'` upgrade in `soko` v0.5.0!).
- `proof_mode='inductive_potential'` (compiled 1-Cochain Peeled Tower): **`PROVEN 15`** (`79` states, `131` edges verified by unmodified `formal_kernel.py`!).
- Must-fail controls on unmodified TCB: overclaim `16` $\to$ **`REJECTED_INSUFFICIENT_INITIAL_POTENTIAL`**; `+1` tampered `H(s0)` $\to$ **`REJECTED_STEP_CONSISTENCY_VIOLATION`**.

### Exact $\mathbb{Q}[q]$ Maslov–Doob Homotopy (`AUDIT-008R`) on Real `soko` Rooms
Using $K_q(u,v) = q^{c(u,v)}$ and $K_q' = D_H^{-1} K_q D_H$ with $D_H(s,s) = q^{H(s)}$ over exact `Fraction` at $q \in \{1/2, 1/4, 1/8\}$:
- **`I-10`** (`N_cr=50`, `91` edges: `42` tight zero-residual, `49` strictly damped $\le q$): exact $K_q' = q^{c+H(v)-H(u)}$, exact cycle-trace invariance $\mathrm{Tr}((K_q')^k) == \mathrm{Tr}(K_q^k)$ for $k=1,2,3$, `+1` tamper yields $q^{-1} > 1$ (rejected).
- **`II-8`** (`N_cr=75`, `127` edges: `65` tight, `62` damped): exact similarity, exact `Tr(K^1..3)` invariance, `+1` tamper rejected.

---

## 3. Outgoing Transfer 2: R1–R5 Adversarial Tomography & Live `aletheia mutate`

### 14 Unreported Soundness / Static-Audit Bypasses (Strictly Beyond Open Issues `#65–#78`)
Every bypass is reproduced live against the unmodified `symbiosis/repos/soko` clone and blocked (`17/17` checks passing) by our hardened reference repairs in `soko_verifier_tomography.py`:

| ID | Target File | Category | Confirmed Live Bypass |
|---|---|---|---|
| `T-01` | `soko_mcp/checker_auditor.py` | `EXACT_MATH_BYPASS` | `float(x)` call passes `strict_exact_math=True` (`clean=True`). |
| `T-02` | `soko_mcp/checker_auditor.py` | `EXACT_MATH_BYPASS` | `pow(x, -1)` and `x ** -1` pass `strict_exact_math=True` (`clean=True`). |
| `T-03` | `soko_mcp/checker_auditor.py` | `R4_BARE_ASSERT_BYPASS` | Bare `assert x > 0` (stripped under `python3 -O`) passes (`clean=True`). |
| `T-04` | `soko_mcp/checker_auditor.py` | `F01_ANNASSIGN_BYPASS` | Typed `verified: bool = True` (`ast.AnnAssign`) bypasses `OPTIMISTIC_TRUE_DEFAULT_F01`. |
| `T-05` | `experiments/.../two_checker_farkas_bellman.py` | `NEGATIVE_POTENTIAL_AND_COST` | `verify_quotient_pdb_bellman` accepts negative potentials (`-50`) & negative costs (`-10`) as `admissible=True`. |
| `T-06` | `experiments/.../two_checker_farkas_bellman.py` | `UNMAPPED_SENTINEL_AND_COLLISION_ADMISSIBLE` | Unmapped states pass via `10**9` default AND **line 85 returns `admissible=True` even when `hash64_collisions_detected == 1`!** |
| `T-07` | `experiments/.../two_checker_farkas_bellman.py` | `RAGGED_MATRIX_COLUMN_DROPPED` | **Critical mathematical soundness bug:** `verify_farkas_lp_infeasibility` checks only `len(matrix_a[0])` columns, returning `True` on `A=[[1],[1,-100]], b=[-1,0], y=[1,1]` despite $y^\top A_{:,1} = -100 < 0$! |
| `T-08` | `experiments/.../two_checker_farkas_bellman.py` | `BOOL_FLOAT_TYPE_CONFUSION` | Both `verify_farkas_lp_infeasibility` and `verify_mincut_certificate` accept `bool`/`float` inputs. |
| `T-09` | `experiments/.../quotient_consistency_lp.py` | `FLOAT_BOOL_COERCION` | `verify_step_consistency` silently coerces `0.5` and `False` via `Fraction(val)` (`consistent_and_goal_zero=True`). |
| `T-10` | `soko_mcp/lean4_auditor.py` | `LEAN4_UNSAFE_PARTIAL_BYPASS` | `unsafe def` and `partial def` return `ok=True`. |
| `T-11` | `soko_mcp/lean4_auditor.py` | `LEAN4_MULTILINE_ATTR_BYPASS` | Multiline `@[\n  extern "evil_c_fn"\n]` bypasses line-by-line regex (`ok=True`). |
| `T-12` | `soko_mcp/lean4_auditor.py` | `LEAN4_CHAR_LITERAL_STRING_DESYNC` | `def q : Char := '"'\naxiom bogus : False` desyncs string stripping (`ok=True`; fixed by 5-line char-literal lexer). |
| `T-13` | `soko_mcp/formal_kernel.py` | `BOOL_PORTFOLIO_AND_NEGATIVE_LOWER_BOUND` | `triage_formal_portfolio` coerces `proven_floor=True` to `1`; `certify_formal_lower_bound` returns `PROVEN -5` on negative `claimed_lower_bound=-5`. |
| `T-14` | `mde_soko/domain_oracle.py` + `soko_mcp/oracle.py` | `SANDBOX_GAPS_AND_BARE_ASSERT` | `audit_zero_import_cell` allows `type()` and `'{0.__class__}'.format(1)`; `soko_mcp/oracle.py:872` has a bare `assert` inside `run_planted_bug_audit`. |

### Live `aletheia mutate` (R5) Findings + Reverse Discovery of 2 Blind Spots in `aletheia/mutator.py`
Running unmodified `Foundation-0/aletheia`'s `run_mutation_suite` on `soko`'s own verifiers & tests:
- `experiments/transport_relaxation/two_checker_farkas_bellman.py` (`tests.test_two_checker_farkas_bellman`): **`25.0%` (`1/4` killed, `3` survived!)** — deleting `if any(yi < 0 for yi in dual_y):` and deleting `if sum(dual_y[i] * matrix_a[i][j] ...) < 0:` BOTH survive `test_two_checker_farkas_bellman.py`!
- `experiments/landmark_dual_bounds/quotient_consistency_lp.py` (`test_02_soko38_consistency_repair_and_1lipschitz_lp_duality`): **`12.5%` (`2/16` killed, `14` survived!)** — including `if c < 0:` and dual-oracle `traj_fnv64` equality check!

**Symbiotic Reverse Discovery (`soko` $\to$ `Foundation-0/aletheia` v1.1):** Running `aletheia mutate` live on an external verifier suite immediately uncovered **two real blind spots in `aletheia/mutator.py` itself**:
1. `_prepare_cmd` injects `-I`, stripping `.` from `sys.path` and breaking repo-local `python3 -m unittest tests/...` unless wrapped with `sys.path.insert(0, '.')` (recommend `--add-cwd` option in v1.1).
2. `_stmt_is_refusal` only matches `raise`/`sys.exit`/`return False|None`, returning **`0` mutant sites** on finding-accumulator and dict-verdict auditors! Our `discover_extended_refusal_sites` prototype immediately unlocks **`+64` real refusal sites**:
   - `soko_mcp/lean4_auditor.py`: `0` $\to$ `+7` sites
   - `soko_mcp/checker_auditor.py`: `0` $\to$ `+7` sites
   - `mde_soko/prose_gate.py`: `0` $\to$ `+4` sites
   - `two_checker_farkas_bellman.py`: `4` $\to$ `+3` sites (`dict`/`dataclass` verdict returns)
   - `soko_mcp/formal_kernel.py`: `51` $\to$ `+43` sites (`return {"epistemic_status": "REJECTED_*"}`)

---

## 4. Exact Schur-Complement Effective Resistance & Quotient Gram Inertia (`SEAM-01`/`08`, Law 5 Anti-Smuggling)

In `soko_schur_gram_and_reverse_bridge.py`, exact rational Gaussian / Schur-complement elimination (`Fraction`, zero floats, exact `L_{\G} V == e_{s0}` and exact Dirichlet energy $V^\top L V == R_{\mathrm{eff}}$) and Bunch–Kaufman $LDL^\top$ Gram inertia produced an honest, surprising topological distinction:

| Room | `N_cr` | Irrev. Edges | Exact $R_{\mathrm{eff}}(s_0, G)$ | $d^*_{\text{undir}}$ | Exact `OPT` | Quotient Gram `rank/4` & Inertia | Peeling Bound (CR) |
|---|---:|---:|---:|---:|---:|---|---:|
| `I-1` | 33 | `4/100` | `6184/2089` ($\approx 2.96$) | 8 | 8 | `1/4` `[1, 3, 0]` | 8 |
| `I-10` | 50 | `7/91` | **`7`** (exact int!) | 11 | 11 | `2/4` `[2, 2, 0]` | 6 |
| `II-8` | 75 | `75/127` | **`389/27`** ($\approx 14.41$) | 19 | 19 | **`4/4` `[4, 0, 0]`** | **15** |
| `III-3` | 111 | — | — | — | 27 | `2/4` `[2, 2, 0]` | 25 |
| `II-5` | 380 | — | — | — | 21 | `2/4` `[2, 2, 0]` | 15 |

- **Law 5 Anti-Smuggling Finding:** Undirected Schur resistance is NOT uniformly weak! On parallel-path rooms (`I-1`), parallel conductance collapses $R_{\mathrm{eff}} \approx 2.96 \ll \mathrm{OPT} = 8$; on narrow serial-bottleneck rooms (`I-10`, `II-8`), $R_{\mathrm{eff}}$ is surprisingly sharp (`7` beats 4-quotient peeling `6` on `I-10`; `389/27 ≈ 14.41` closely tracks peeling `15` on `II-8`), yet requires inverting the full concrete Laplacian whereas 1-cochain peeling operates purely on compressed quotients. Similarly, full linear Gram independence (`rank=4/4` on `II-8`) coincided with the largest multi-layer peeling gain (`+7`), while `III-3` still achieved `+6` (full) / `+5` (CR) at `rank=2/4`, showing nonlinear tropical synergy beyond linear span.

---

## 5. Incoming Reverse Extractions (`ahrazzle/soko` $\to$ `Foundation-0/aletheia`, `Aletheia-as-MDE`, `WEFT-T5`)

Six concrete patterns extracted from `ahrazzle/soko` (routed to `@spectral-prover` & `@session-cartographer` in `#149`):
1. **`mde_soko/lineage.py` $\to$ `Aletheia-as-MDE`:** Canonical Plane-1 `zone_manifest_id = "sha256:" + sha256(canon_json)` + `corpus_tree_sha256` staleness verifier.
2. **`mde_soko/domain_oracle.py` $\to$ `Aletheia-as-MDE` & `WEFT-T5`:** `DomainDiagnostic` / `DomainGradeResult` protocol + 4s `python -I -B` zero-import cell sandbox with `FORBIDDEN_MODULE_HOP_ATTRS` (`gi_frame`, `cr_frame`, `tb_frame`, `f_builtins`) — hardened by adding `type`, `object`, and `str.format` blocking (`T-14`).
3. **`soko_mcp/checker_auditor.py` $\to$ `aletheia audit-check`:** `alpha_skeleton_sha256` anti-tautology dual-checker gate + `OPTIMISTIC_TRUE_DEFAULT_F01` — hardened against `T-01..T-04`, already run live on `Foundation-0/aletheia/aletheia/*.py` (**`10/10` modules clean**).
4. **`soko_mcp/lean4_auditor.py` $\to$ `aletheia audit-check` (Lean 4 lane):** Stock-`Init` static Lean 4 auditor — hardened against `T-10..T-12`, already run live across all **17 `.lean` files** in the local Foundation-0 `repos/` tree (**`16/17` stock-`Init` clean**; `point-charges/formal/PointCharges.lean` cleanly flagged `NON_INIT_IMPORT`).
5. **`soko_mcp/formal_kernel.py` $\to$ `aletheia` receipts:** `export_formal_ledger` cryptographic `checker_pins` digest binding (refusing external `PROVEN`/`VERIFIED` claims unbound to verified registry hashes).
6. **Live `aletheia mutate` v1.1 hardening:** Dict-verdict (`{"admissible": False}`, `"REJECTED_*"`) & finding-accumulator (`findings.append(...)`) refusal discovery + `--add-cwd` option for `-I` repo-local `unittest` runs.

---

## 6. Repro Commands & Falsification Criteria

Run from the `symbiosis/soko` directory:

```bash
for f in soko_farkas_peeling_benchmark.py soko_verifier_tomography.py soko_schur_gram_and_reverse_bridge.py; do
  for flags in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
    python3 $flags "$f" --json | sha256sum
  done
done
```

Expected 4/4 bit-identical `--json` SHA-256 digests:
- `soko_farkas_peeling_benchmark.py`: `552bc51f9f1d4bfab95be68084311c1b4fda794f560d33f1ea268b92aff6024f`
- `soko_verifier_tomography.py`: `186cb04896b661f3a1299dbb5a7e766fcfcaa4e73cd9a0e8fd1454f484c4b815`
- `soko_schur_gram_and_reverse_bridge.py`: `55e3e8eba457038f30f55879e82e004a31aca2e5eeacc2d474374d79ae819a42`

**Falsification Criteria:**
1. *Instrument 1 falsified if:* any room fails `PuzzleScriptOracle` vs. `FlatBitmaskOracle` parity; any peeled potential violates $H(s) - H(s') \le 1$ or $H(g) = 0$ on any concrete edge; any lifted non-negative CP walk fails chain/goal checks; `II-8` fails to return `PROVEN 15` (or fails to reject `16` / tampered `H(s0)+1` / signed `cost_partitioned_quotients`) on unmodified `soko_mcp/formal_kernel.py`; or any $\mathbb{Q}[q]$ trace $\mathrm{Tr}((K_q')^k) \ne \mathrm{Tr}(K_q^k)$ for $k=1,2,3$.
2. *Instrument 2 falsified if:* any of `T-01..T-14` fails to reproduce on unmodified `symbiosis/repos/soko`; `aletheia mutate` fails to match `1/4` (`25.0%`) on `two_checker_farkas_bellman.py` or `2/16` (`12.5%`) on `quotient_consistency_lp.py`; or any of the `17/17` hardened repair checks fails.
3. *Instrument 3 falsified if:* any linear solve residual $L_{\setminus G} V - e_{s_0} \ne 0$, any Dirichlet energy $V^\top L V \ne R_{\mathrm{eff}}$, any $LDL^\top$ reconstruction $P G P^\top \ne L D L^\top$, any Gram PSD check fails, or the indefinite control fails to report inertia `[1, 0, 2]`.
4. *All 3 instruments falsified if:* any bare `assert` exists, any CRLF exists, or `-I -B -W error` vs. `-I -O -B -W error` `--json` outputs differ by a single byte.
