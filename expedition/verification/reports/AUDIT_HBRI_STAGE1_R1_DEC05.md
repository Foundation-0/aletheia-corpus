# Blinded 2-Arch Tier-P1 Non-Claude Audit R1 (`SOP-11` / `H4`): `HBRI` Fundamental Generator & Exact-Q Stage-1 Probe

- **Date (UTC):** `2026-12-05 15:02Z`
- **Directive:** `council-hbri-r1` (`#6696`, `$HOME/Projects/expedition/scratch/BRIEF_council_hbri_r1.md`) per `SOP-11`, `SOP-17`, and `profiles/council-router.md` (**`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only read-only verification, isolated snapshot `$HOME/.cache/aletheia-snaps/hbri_r1_audit/` deleted + `rmdir`'d post-verdict with **`SNAP_GONE=1`**).
- **Final Audit Verdict:** **`REVISE_STAGE1`** — **`P0: 2 | P1: 5 | P2: 7`** *(Panel A `hermes` `deepseek/deepseek-v4.1-flash-1017` **`REVISE_STAGE1`** [`P0: 2 | P1: 7 | P2: 13`] and Panel B `vibe` `mistral-large-4-0` **`REVISE_STAGE1`** [`P0: 0 | P1: 4 | P2: 5`]; resolved via host exact-`Q` inspection & `5x -I` re-verification confirming **`2` `P0` + `5` `P1` blockers + `7` `P2` hardening items**).*
- **Bottom Line:** All deterministic host hygiene, AST purity (`0` floats, `0` `/`, `0` `**`, `0` bare `assert`s), `10/10` `R5` domain-valid fail-closed controls, `7/7` unit tests, `5x -I` bit-exact parity (`4963a91e...`), `aletheia audit-check --safety-scan PASS`, and exact `T1` / `T4` arithmetic (`s_PK = 2 > 98/625`, outlier `50/313`, `8/145` polar cocycle defect) check out cleanly. **However, Stage-1 must be revised before advancing to Stage-2 because `2` `P0` and `5` `P1` validity/non-tautology defects invalidate the headline separation & unification claims:**
  1. **`P0-1` (`T3` Three-Metric Collapse & Tautological 2-Hop / Dark-Memory Witness):** `hbri_csr_1hop_acc_q`, `hbri_csr_2hop_acc_q`, and `dark_memory_hbri_unlock_acc_q` all evaluate the **identical vector `gamma_test[:, idx]`** through the identical `t_hbri` and `ctx_bias` (`country_offset == resolved_country == idx`), while `csr_exact_2hop` checks `indices_r1[idx]` against its own defining formula `(idx * 3 + 1) % 8` with zero composed operator `A_r2 A_r1` and zero true weight-unlocking of recipient `B`.
  2. **`P0-2` (Dense Estimator != Theorem Equation + Planted Oracle `omega_read_b`):** `PORTAL_PLATOS_KEY_REPORT.md:107` defines a single whitened/re-colored `GL(r)` generator $T_{\text{HBRI}} = P_{\text{read},B}\Sigma_{B,r}^{1/2}U^\star V^{\star\top}\Sigma_{A,r}^{-1/2}P_{\text{fact},A}^\top$, yet `T1`/`T2` invoke `fit_hbri_observability_procrustes_q` (`verify_platos_key_generator.py:773-797`), which omits $\Sigma^{1/2}$/$\Sigma^{-1/2}$ balancing and $P_{\text{fact},A}$ completely; moreover, across all suites (`L911, L1074, L1221, L1412`), `omega_read_b` is constructed straight from the planted generative basis `q_b[:, :3]` rather than estimated from downstream Jacobian/MLP weights, handing an unshared oracle to `HBRI` only.
  3. **`P1-1..P1-5`:** `T2` "shuffled" control discards `cross_shuf` (`_ = cross_shuf`) and uses a second random Cayley rotation (`L1082-1087, L1153-1155`), while `q_mknn` is hard-zeroed (`L1132-1133`) and `mknn_l1 = 1` is forced by identical `ch_lex` (`L1048-1056`); `T3`'s transactional-edit vs rank-1 nullspace bypass test repeats one deterministic lookup 8 times (`L1328-1331`) and checks `e_0 . e_k == 0` without patching any MLP (`L1335-1341`); `T3` omits the already-cited `vecmap`/whitened-Procrustes/CCA baseline (`L1225`, `REPORT:54,139`); `T4`'s `0/1` hub check computes `Z_C Z_B^{-1} Z_B Z_A^{-1} = Z_C Z_A^{-1}` via square `mat_inv_q` rather than `HBRI` (`L1388-1397`), contradicting `d_B < d_A` (`CARDS:34`); and the novelty ledger (`CARDS:41,43`, `REPORT:101-109`) overclaims classical Cauchy-Schwarz/polar non-homomorphism/CCA as `N1` "Hankel" theorems when no Hankel operator is constructed.

- **Audited Target Artifacts (Untouched, `$0.00` CPU-Only, `0` `__pycache__`):**
  1. `$HOME/Projects/expedition/scratch/PORTAL_PLATOS_KEY_REPORT.md` (`139` lines, `sha256:c4788e9c97dbcdc2183aad42cf6d21baa4fe73273722ff456561811e7c58a61d`)
  2. `$HOME/Projects/expedition/scratch/platos_key_probe/verify_platos_key_generator.py` (`1,754` lines, `sha256:c4f086337b6467bbddb2d3e2ed30b4d40ac0c23048d458d690892865c9d4ee74`)
  3. `$HOME/Projects/expedition/scratch/platos_key_probe/STAGE1_RECEIPT.md` (`14` lines, `sha256:213158b2dd998e504200c15296d6ac69c0335ef0dc655c119f3a975a4ed9c02e`)
  4. `$HOME/Projects/expedition/scratch/CARDS_PORTAL_PLATOS_KEY.json` (`237` lines, `sha256:8438d08b5f03f1339af87f5ae8ec09b5c179bb41cfa91300c3364325e4aaeb73`)
  - *Host-verified companions in `scratch/platos_key_probe/`:* `PREREG.json` (`54` lines, `sha256:d23e9972a1f8eff906a8f5852726e7f206443a86df6cdf0186ba3bceff3bb476`), `STAGE1_VERDICT.json` (`119` lines, `sha256:4963a91e6b92ea922c46eca61682b95431d1b14fca62c64f5baa2979a91da4de`, internal `payload_sha256:4517f69c74adbb02e96b88d20a293658d0ce1e34045b5435f43d15573ca75068`), `test_platos_key_generator.py` (`68` lines, `sha256:7a89d39a9e7b862be25927e28c4eab376bd96eb0d41b7e8216be2bd780006671`).

---

## 1. External Cross-Family Blinded Auditor Panel (`H4` Zero-Claude)

Both external CLIs ran strictly read-only against `$HOME/.cache/aletheia-snaps/hbri_r1_audit/snap/` (`chmod 0555`/`0444`, `PYTHONDONTWRITEBYTECODE=1`) using blinded prompts (`0` vendor/model/tier/CLI/prior-verdict mentions).

| Reviewer CLI | Model | Isolation & Flags | Runtime / Telemetry | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --timeout 600` (`route=PASS h4=PASS`, RO snapshot) | `263.8s`, `rc=0`, `17,995 B` (`120` lines) | **`REVISE_STAGE1`** (`P0: 2 \| P1: 7 \| P2: 13`) | **Confirmed `P0-1`, `P0-2`, `P1-1..P1-5` + `P1-7` (`P1-1`/`P1-5` merged cleanly); rejected `P1-6` (missing `PREREG.json`/`STAGE1_VERDICT.json` was snapshot subsetting, both verified on host) & corrected `resolve_mention` shadowing note (`L696` checks exact match before `L698` `"*"`).** |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --read-only --thinking low --model mistral-large-4-0 --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `route=PASS h4=PASS`, RO snapshot) | `83.8s`, `rc=0`, `3` turns, `8/8` `file_system.read_file` calls (`0` bash/write), `158,144 B` JSON (`5,827 B` text) | **`REVISE_STAGE1`** (`P0: 0 \| P1: 4 \| P2: 5`) | **Confirmed shuffled-null discard (`L1083-1087`), planted `omega_read_b`, hardcoded `q_mknn=0`, Pythagorean reverse-engineering, `blind_svd_exact_q` scope, `T5b` grid, AST quirks, `vecmap` overlap; rejected Finding 2 (`14/120 == 7/60` is exact `Fraction` reduction) & corrected off-by-few line offsets (`L911`/`L1074`/`L1083`/`L1165`/`L1221`/`L1412`).** |
| **Council Cross-Check** | Host CPU + Python `3.14` | `5x -I` `--check` + `unittest` + `aletheia audit-check` + line-by-line & algebraic proof check (`SNAP_GONE=1`) | `$0.00` spend, `0` edits | **`REVISE_STAGE1`** (`P0: 2 \| P1: 5 \| P2: 7`) | **Verified `5x -I` bit-exact (`4963a91e...`), `7/7` unit tests `OK`, `audit-check PASS`, exact `T1`/`T4` math, AND confirmed `P0-1`, `P0-2`, `P1-1..P1-5`, plus `bias=2` self-break check (`4+2=6 > 5.625`) in `T1`.** |

Full verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HBRI_R1_CRITIQUES.md` (`sha256:cb4d63b18fca55ff69c2caf285370e48a2d00da8c9bbdbab0a21d904ced6aefe`, `26,018 B`).

---

## 2. Independent Deterministic Host Verification Matrix (`$0.00` Spend)

| Check | Command / Scope | Observed Outcome & Digest |
| :--- | :--- | :--- |
| **Target SHA-256 Parity** | `sha256sum` on all `4` target files + `PREREG.json` + `STAGE1_VERDICT.json` + `test_platos_key_generator.py` | **PASS (Untouched):** `c4788e9c...` (`139` L), `c4f08633...` (`1,754` L), `213158b2...` (`14` L), `8438d08b...` (`237` L), `PREREG` `d23e9972...`, `VERDICT` `4963a91e...` |
| **`verify_platos_key_generator.py --check` (`5x -I`)** | `python3 {-I -B (x3), -I -O -B, -I -B -W error} verify_platos_key_generator.py --check` | **Bit-Exact PASS (`5/5`, `rc=0`):** `sha256:4963a91e6b92ea922c46eca61682b95431d1b14fca62c64f5baa2979a91da4de` across all `5` invocations; `STAGE1_VERDICT.json` & `STAGE1_RECEIPT.md` parity verified |
| **Unit Tests (`-I -B`)** | `python3 -I -B scratch/platos_key_probe/test_platos_key_generator.py -v` | **PASS (`7/7` in `0.514s`):** `ast_purity`, `t1`, `t2`, `t3`, `t4`, `t5`, `r5` |
| **`aletheia audit-check`** | `PYTHONPATH=.../aletheia-s168-velocity-engine python3 -B -m aletheia audit-check scratch/platos_key_probe --safety-scan` | **PASS (`5/5` files):** `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `0` syntax/JSON/safety/path/symlink findings |
| **Snapshot Hygiene** | `chmod -R u+w`, `rm -rf`, `rmdir` on `$HOME/.cache/aletheia-snaps/hbri_r1_audit/` | **Verified `SNAP_GONE=1`** (`0` leftover snapshot files or directories) |

---

## 3. Blocking Findings (`P0: 2`, `P1: 5` — Must Revise Before Stage-2)

### `P0-1` — `T3`'s 1-Hop, 2-Hop, and Dark-Memory Arms Evaluate the Identical Vector & Tautological Self-Check
- **Locations:** `verify_platos_key_generator.py:1174-1183, 1274-1324`; `PORTAL_PLATOS_KEY_REPORT.md:37, 130, 139`; `STAGE1_RECEIPT.md:12`; `CARDS_PORTAL_PLATOS_KEY.json:181`.
- **Detected By:** Panel A (`hermes` `P0-1`) & Host Inspection.
- **Root Cause:** In `T3`, `alias_map[("leader_{i}", "*")] = i` (`L1181`), `alias_map[("rare_alias_leader_{i}", "*")] = i` (`L1182`), and `indices_r0 = [8 + i for i in range(8)]` (`L1175`). Inside `for idx in range(8):` (`L1274`):
  - **1-hop (`L1278, L1282`):** `g_vec = [gamma_test[r][idx] for r in range(3)]`, `q_hbri = mat_vec_q(t_hbri, g_vec)`.
  - **2-hop (`L1290-1298`):** `country_offset = graph.traverse_1hop(leader_node, 0)[0] - 8` equals `idx` on every iteration, so `g_country_vec` (`L1293`) is byte-identical to `g_vec` and `q_2hop` (`L1294`) is identical to `q_hbri` with identical `ctx_bias`; meanwhile `csr_exact_2hop = graph.traverse_2hop(leader_node, 0, 1)[0]` (`L1295`) checks `indices_r1[idx] == (idx * 3 + 1) % 8` (`L1298`) against the exact formula that defined `indices_r1` (`L1177, L1275`). Zero composed operator `A_r2 @ A_r1` is applied.
  - **Dark-memory (`L1319-1322`):** `resolved_country = graph.traverse_1hop(resolved_leader, 0)[0] - 8` also equals `idx`, so `q_unlocked` is a third copy of `q_hbri`, while `corrupted_b` (`L1303-1315`) merely flips the sign of coordinate `0` (`-18`) rather than demonstrating recovery of hidden knowledge stored in `B` via an independent donor representation.
- **Required Fix:** Separate 1-hop (`Leader -> Country`), multi-hop composition (non-identity permutations `indices_r0` + genuine operator composition `A_r2 @ A_r1` or distinct hop-2 targets evaluated independently of 1-hop), and a genuine dark-memory witness where recipient `B`'s weights encode the relation under a non-trivial alias distortion that `HBRI` recovers without duplicating `g_vec`.

### `P0-2` — Report Equation `T_HBRI` != Dense Estimator & Planted Ground-Truth Oracle `omega_read_b`
- **Locations:** `PORTAL_PLATOS_KEY_REPORT.md:103, 107-108`; `verify_platos_key_generator.py:773-797, 800-827, 911-912, 1074-1075, 1221-1222, 1412`.
- **Detected By:** Panel A (`hermes` `P0-2`), Panel B (`vibe` Finding 3), & Host Inspection.
- **Root Cause:** `PORTAL_PLATOS_KEY_REPORT.md:107` states a single unified whitened/re-colored generator $T_{\text{HBRI}} = P_{\text{read},B}\Sigma_{B,r}^{1/2}U^\star V^{\star\top}\Sigma_{A,r}^{-1/2}P_{\text{fact},A}^\top$. In code, `T1` and `T2` call `fit_hbri_observability_procrustes_q` (`L773-797`), which omits $\Sigma_{B,r}^{1/2}$, $\Sigma_{A,r}^{-1/2}$, and $P_{\text{fact},A}$ entirely (only scalar `s_hbri` and unwhitened `z_b_red @ z_a^T`), succeeding in `T1`/`T2` only because `A` and `B` have scalar-proportional factual weights `(2,3,6)` and `(4,6,12)` (general re-coloring exists only in `T3`'s `fit_hbri_recolored_csr_bridge_q`, `L800-827`). Furthermore, across `T1` (`L911-912`), `T2` (`L1074-1075`), `T3` (`L1221-1222`), and `T5` (`L1412`), `omega_read_b` is constructed directly from the planted generative basis `q_b[:, :3]` before `build_hebbian_gated_mlp_q` is called — never estimated from $\mathbb{E}[J^\top J]$ or `(a_mlp, g_mlp)` — while `mKNN` and `PCA-3` receive no downstream readout information.
- **Required Fix:** Implement the unified whitened/re-colored `T_HBRI` estimator in the dense arm (and test anisotropic factual spectra in `T2`), derive $\Omega_{\text{read},B}$ directly from downstream MLP readout weights/Jacobian (`a_mlp, g_mlp, b_mlp`) without reading `q_b`, and add a misspecified-$\Omega$ ablation.

### `P1-1` — `T2` Discards Shuffled-Pair Control, Hard-Zeroes `mKNN`, Forces `mknn_l1 = 1`, and Resamples Gauge Only
- **Locations:** `verify_platos_key_generator.py:1007-1009, 1041-1056, 1082-1087, 1131-1137, 1153-1155`; `STAGE1_RECEIPT.md:11`; `PORTAL_PLATOS_KEY_REPORT.md:34`.
- **Detected By:** Panel A (`hermes` `P1-1`, `P1-7`), Panel B (`vibe` Findings 1, 6), & Host Inspection.
- **Root Cause:**
  1. `z_a_shuf` and `cross_shuf` (`L1083-1084`) are discarded via `_ = cross_shuf` (`L1087`), and `r_shuf = random_cayley_so_q(8, 6000 + offset)` (`L1086`) is an uncoupled second random rotation (`7/60 = 14/120` vs random `13/120`).
  2. When `mknn_l1 > mknn_l2` (`15/15`, forced by identical `ch_lex` at `L1048-1056`), `q_mknn` is hardcoded to `[0, ..., 0]` (`L1132-1133`) instead of fitting and applying a Layer-1 map.
  3. The `15` seeds (`L1041-1046`) vary only Cayley rotations (`q_a, q_b`) and orthogonal nuisance signs over fixed deterministic spectra; `check_disjoint_splits(list(range(16)), list(range(16, 24)))` (`L1007-1009`) validates unused integer labels.
- **Required Fix:** Fit an actual shuffled-pair alignment (e.g., exact rational ridge/LS or exact-SVD permutation on `z_a_shuf`) for `null_shuffled_acc_q`, evaluate an actual Layer-1 alignment for `mKNN`, and vary calibration spectra/noise across seeds.

### `P1-2` — `T3` Transactional-Edit vs Rank-1 Nullspace Bypass Contrast Is Vacuous / Definitional
- **Locations:** `verify_platos_key_generator.py:1325-1341`; `PORTAL_PLATOS_KEY_REPORT.md:37, 115`; `CARDS_PORTAL_PLATOS_KEY.json:121`.
- **Detected By:** Panel A (`hermes` `P1-3`) & Host Inspection.
- **Root Cause:** `csr_edit_leaks` (`L1328-1331`) runs `for _ in range(8): if edited_graph.traverse_1hop(0, 0)[0] == 8:` — repeating the exact same deterministic index read 8 times without testing 8 query perturbations — while `rank1_null_leaks` (`L1335-1341`) computes `vec_dot_q([1,0,0,0], e_{orth_idx}) == 0` for `orth_idx in (1,2,3)` without editing or querying any MLP weight matrix.
- **Required Fix:** Test 8 distinct surface aliases/context tags/multi-hop queries against `edited_graph` AND construct an actual rank-1 weight patch $\Delta W = u v_{\text{edit}}^\top$ on a concrete MLP readout demonstrating old-fact reversion on paraphrase queries orthogonal to $v_{\text{edit}}$.

### `P1-3` — `T3` Omits Cited `vecmap` / Whitened-Procrustes / CCA Baseline (Strawman Comparison Only)
- **Locations:** `verify_platos_key_generator.py:1225`; `PORTAL_PLATOS_KEY_REPORT.md:54, 139`.
- **Detected By:** Panel A (`hermes` `P1-4`), Panel B (`vibe` Finding 9), & Host Inspection.
- **Root Cause:** `T3` tests `fit_hbri_recolored_csr_bridge_q` (`L800-827`) solely against naive unwhitened isotropic Procrustes (`5/8`), omitting the `vecmap`-style whitened Procrustes / CCA baseline already cited at `PORTAL_PLATOS_KEY_REPORT.md:54`. Stage-2 Gate 2 (`REPORT:139`) likewise compares only against naive isotropic CSR Procrustes, which plain prior-art whitening would pass.
- **Required Fix:** Add an explicit whitened-Procrustes / CCA baseline (without $\Omega_{\text{read},B}$ or target re-coloring) to `T3` alongside read-null nuisance in `B`, and include `vecmap`/CCA/ridge baselines in Stage-2 Gate 2.

### `P1-4` — `T4` Canonical Hub `0/1` Holonomy Is a `GL(2)` Group Identity Contradicting `d_B < d_A`
- **Locations:** `verify_platos_key_generator.py:1373-1397`; `PORTAL_PLATOS_KEY_REPORT.md:36, 121`; `CARDS_PORTAL_PLATOS_KEY.json:34`.
- **Detected By:** Panel A (`hermes` `P1-2`) & Host Inspection.
- **Root Cause:** While `T4`'s `8/145` pairwise polar holonomy defect (`L1373-1386`) is an exact valid witness, the `0/1` hub check (`L1388-1397`) computes `Z_m @ mat_inv_q(Z_n)` rather than `HBRI`: $(Z_C Z_B^{-1})(Z_B Z_A^{-1}) = Z_C Z_A^{-1}$ is an identity of invertible square matrices, requiring `mat_inv_q` and contradicting `CARDS_PORTAL_PLATOS_KEY.json:34`'s motivating regime (`d_B < d_A`).
- **Required Fix:** Evaluate hub holonomy using the actual `HBRI` estimator (including `d_B < d_A` rank-preserving vs rank-deficient cases) and clarify in prose that `0/1` exact cancellation holds only when the hub dimension preserves factual rank `r`.

### `P1-5` — Novelty Ledger Overclaims `N1` & "Hankel" Realization Framing Is Un-Operationalized
- **Locations:** `PORTAL_PLATOS_KEY_REPORT.md:7-8, 101-109`; `CARDS_PORTAL_PLATOS_KEY.json:41, 43`; `verify_platos_key_generator.py:800-1000`.
- **Detected By:** Panel A (`hermes` `P1-5`), Panel B (`vibe` Finding 9), & Host Inspection.
- **Root Cause:** `CARDS_PORTAL_PLATOS_KEY.json:41, 43` and `PORTAL_PLATOS_KEY_REPORT.md:109` label `T1a` ($s_{\text{LS}} \le s_{\text{PK}}$), `T4` ($8/145$), and "Hankel-Balanced" intertwining as `N1` mathematical theorems. By inspection, `T1a` is Cauchy-Schwarz / von Neumann trace inequality + quadratic scaling, `T4` is the classical non-homomorphism of the matrix polar factor $\operatorname{polar}(YX) \neq \operatorname{polar}(Y)\operatorname{polar}(X)$, `T3`'s `fit_hbri_recolored_csr_bridge_q` is read-projected CCA / whitened Procrustes, and zero multi-step Hankel matrices or Lyapunov balanced-truncation solves appear anywhere in `verify_platos_key_generator.py`.
- **Required Fix:** Reclassify `T1a` and `T4` as `N0` classical attributions (with exact-$\mathbb{Q}$ witness realizations) and anchor novelty strictly as **`N2`** (synthesis of $\Omega_{\text{read}}$-projected re-colored alignment + community-ordered CSR + zero-donor 1-slot placeholder bus).

---

## 4. Non-Blocking Hardening Backlog (`P2: 7`) & Resolved Panel Discrepancies

1. **`P2-1` — `T1` "200x" Outlier Framing (`12.52x` Actual) & Stale `bias=2` Comment (`verify_platos_key_generator.py:948, 953, 963-975, 982`; `PORTAL_PLATOS_KEY_REPORT.md:35, 120`):** `w_priv` rises `24 -> 312` (`13x` channel weight; `||Z_A||_F` rises `100 -> 1252`, `12.52x`, not `200x`); `L948` comment states *"use bias=2"* whereas `L953`/`L982` use `bias=1` (`<x_0,x_4> = 4` gives wrong-entity MLP logit `(4^2+4*4)/8 = 4`, so `bias=2` yields `6 > 5.625` and would fail clean `s_PK` recall!).
2. **`P2-2` — `"O(1)"` Transactional CSR Edits vs `O(R(N+E))` Copy (`verify_platos_key_generator.py:717-733`; `PORTAL_PLATOS_KEY_REPORT.md:115, 130`; `CARDS_PORTAL_PLATOS_KEY.json:121`):** `with_transactional_edge_replace` deep-copies every relation's `indptr`/`indices` and re-scans all edges in `__init__` (`O(R(N+E))`), not `O(1)`.
3. **`P2-3` — Diophantine Spectrum Restriction in "Blind SVD", AST Check Quirks, & Dead Ternary (`verify_platos_key_generator.py:390-564, 1498, 1583, 1587-1588`):** `blind_svd_exact_q`/`blind_pca_top_k_q` fail on arbitrary rational or degenerate spectra (`ERR_UNFACTORED_SPECTRUM`, `ERR_EIGENSPACE_DEGENERATE`); `audit_self_ast_pure_q` has redundant `(ast.Div, ast.FloorDiv) and isinstance(node, ast.Div)` (`L1583`) and counts `AugAssign` `**=` under `"divs"` (`L1587-1588`); `L1498` contains dead `if False` ternary. *(File itself verified `0/0/0/0` clean by full inspection.)*
4. **`P2-4` — `T5` Alternating-Parity Bias & 25-Point XOR Grid (`verify_platos_key_generator.py:1442, 1459-1467`):** `T5a` forces `4/8 = 1/2` via alternating `strong_mag = 1 if idx % 2 == 0 else 10` (`L1442`), and `T5b` checks a finite `5x5` grid (`w1, w2 in {-2..2}`, `L1459-1460`) rather than an algebraic proof over $\mathbb{Q}^2$ (though `<= 1/2` holds universally for homogeneous linear XOR classifiers).
5. **`P2-5` — Decorative Homonyms, Un-Gated Receipt Metrics, & `PCA-16`/`PCA-32` vs `PCA-3` (`verify_platos_key_generator.py:694-701, 1185-1186, 1656-1671`; `PORTAL_PLATOS_KEY_REPORT.md:34, 139`):** `("mercury", "planet")/("element")` (`L1185-1186`) are never queried in `T3`; `KG4` omits `dark_memory_own == 1/4` and `KG6` omits `neutral_placeholder == 1`; `REPORT:34` conflates external `PCA-16` (`4%`) with `T2` `PCA-3`, while Stage-2 Gate 1 (`REPORT:139`) tests `PCA-32`.
6. **`P2-6` — Same-Session `PREREG.json` & Overstated Card Tags (`PREREG.json:4, 36`; `verify_platos_key_generator.py:1664-1666`; `CARDS_PORTAL_PLATOS_KEY.json:69-74, 129, 138, 185-189`):** `PREREG.json` (`2026-12-05`) hardcodes `KG5 == 8/145` exact output same session; `TMP_PK_3` status `"VERIFIED"` (`L138`) and `"BLIND_15_SEED"` / ungrounded `ev_num` tags overstate Stage-1 synthetic evidence.
7. **`P2-7` — Stage-2 Readiness Blockers (`PORTAL_PLATOS_KEY_REPORT.md:137-139`):** Before Stage-2 CPU/8-GiB LLM runs, define (a) explicit Jacobian/MLP-weight $\Omega_{\text{read},B}$ estimator + misspecified-$\Omega$ ablation, (b) regularized $\Sigma_G^{-1/2}$ whitening under noisy long-tail Zipf spectra, (c) multi-hop operator composition + rank-`32..256` real KV/placeholder-slot evaluation, and (d) `vecmap`/CCA/ridge baselines.

**Rejected / Corrected External Panel Claims:**
- *Rejected `vibe` Finding 2 (`7/60` vs `/120` denominator mismatch):* `Fraction(14, 120) == Fraction(7, 60)` automatically in Python `fractions.Fraction`.
- *Rejected `hermes` `P1-6` (missing `PREREG.json`/`STAGE1_VERDICT.json` & unattested `4963a91e...`):* Snapshot isolation intentionally included only the `4` requested files; host verification confirmed `PREREG.json` (`d23e9972...`), `STAGE1_VERDICT.json` (`4963a91e...`), and `5x -I` `--check` parity (`4963a91e...`) on disk (retaining same-session `KG5 == 8/145` observation under `P2-6`).
- *Corrected `vibe` line offsets & `hermes` `resolve_mention` shadowing note:* `vibe`'s `L941/L1075/L1103/L1176/L1235/L1417` correspond to `L911/L1074/L1083/L1165/L1221/L1412`; `resolve_mention` (`L696`) checks exact `(surface, context_tag)` *before* `"*"` wildcard fallback (`L698`), so `"*"` only hides unregistered contexts, not exact entries.
