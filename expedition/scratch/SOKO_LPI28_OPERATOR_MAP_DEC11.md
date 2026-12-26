# `ahrazzle/soko` Full-Branch & Open-PR Operator Map for `LPI-28` (`2026-12-11`)

> **Scope & Privacy Invariant (`SOP-9`, `KG-LPI28-4`, `H4`):** Public repo `https://github.com/ahrazzle/soko` (`isPrivate: false`, Apache-2.0, `main @ 3cecb8373a8d06486b034bd1ba052d3db8cb75b1`, pushed `2026-12-08T00:29:32Z`). Zero private client/builder/subdivision data or pricing touched; zero host paths leaked.

## 1. Complete Repository, Branch & Open-PR Enumeration (`SOP-9`)

- **Branches:** **`62` total** (`main` + `61` non-main). `52` non-main branches are strict ancestors of `main` (`0` ahead); **`9` branches have commits ahead of `main`**:
  - **3 OPEN PRs (Active Unmerged Work — ALL inspected in full + live-tested):**
    1. **PR `#83`** (`fix/mcp-stdio-framing-and-strict-json`, `3a298cf`, `+136/-7`, `3` files, updated `2026-12-08`, `+1/-14`): Hardens `soko_mcp/server.py:1091–1217` with `_MAX_JSON_BYTES = 2 MiB`, `_MAX_JSON_DEPTH = 32`, `_loads_strict_json` (rejects duplicate JSON keys, `NaN`/`Infinity`, nesting > 32, truncated/out-of-bounds `Content-Length`), `allow_nan=False`, fail-closed JSON-RPC `-32700`/`-32600`. **Live test:** `tests/test_mcp_transport_hardening.py` **`6/6 OK`** (`0.001s`) + `soko_mcp.integrity` **`21/21` verified**.
    2. **PR `#79`** (`feat/gameplay-evidence-export`, `e21823a`, `+990/-0`, `5` files, updated `2026-12-08`, `+1/-27`): Adds `soko_mcp/gameplay_evidence.py` (`544` LOC) exporting `gameplay-evidence/v0.1` canonical envelopes with strict UTF-8/no-dup/no-NaN parsing, explicit evidence boundaries (`model_replay != model_proof`, `OBSERVED != REPLAYED`), `must_fail_controls`, `limitations[]`, and `validate --reverify`. **Live test + Law-2 catch:** Structural `validate` **`PASS`** (`artifact_sha256: 0a310102c655...`), **HOWEVER** `reverify_source(cert)` (`gameplay_evidence.py:184`) fails closed across hosts because `fresh != cert` compares `checker_pins["cpp_soko_engine_bin_sha256"]` (host-compiler-dependent ELF hash) despite 100% agreement on every semantic/source field!
    3. **PR `#64`** (`feat/iii20-c8-guides`, `1b3f221c`, `+564/-0`, `4` files, updated `2026-12-08`, `+3/-27`): Draft/BLOCKED negative experimental record (`evidence/2026-11-20-iii20-c8-guides/`), triple-oracle replay (`spec+flat+cpp20`, `traj_fnv64`) and Dec-8 redaction of absolute host path from `LEDGER.md`.
  - **6 Superseded/Rescued Historical Branches (`ahead > 0`, audited via `comm -23` against `main`):**
    - `dvn/confident-euler-k73fiz` (`+8/-27`): `0` unrescued files (`100%` rescued onto `main` by merged PR `#82`).
    - `feat/soko-verified-mcp-v0.4.0` (`+22/-197`) & `feat/formal-systems-mcp-v0.2.0` (`+14/-211`): `0` unique files missing from `main`.
    - `feat/soko-verified-mcp-v0.3.0` (`+11/-211`): `cpp/soko_pair_pdb.hpp` (`263` LOC) already folded into `cpp/soko_engine.cpp:954,1306`.
    - `feat/iii14-15x7-verified-floor-38` (`+7/-117`): only a stale compiled binary `cpp/build/soko_engine` missing; all C++ sources are on `main`.
    - `smith/soko-52-parity-fixes` (`+2/-90`, closed PR `#56`): `tests/test_fresh_clone_prove_floor.py` & `tools/check_readme_floors.py` absorbed into `tests/test_fresh_clone.py` & `tests/test_readme_floors.py`.
- **Major Dec-8 Merged PRs (Delta since Portal 474 on `2026-12-05`):**
  - **PR `#81`** (`pr/formal-lean4-packed24-flowcut`, merged `2026-12-08`, `+7,493`, `11` files): Landed **in-repo Pure-`Init` Lean `4.36.0` proofs (`200/200` literal `[]` axioms)** + exact-`Q` Python verifier + C11 scalar/AVX2 parity harness (`formal/`).
  - **PR `#82`** (`pr/rescue-confident-euler`, merged `2026-12-08`, `+18,967`, `67` files): Rescued `mcproof` holdout-cap forensics, `route_lineage`, and `cold_start_macro`.
  - **PR `#80`** (`pr/hygiene-guards-license`, merged `2026-12-08`, `+482/-38`): Added Apache-2.0 `LICENSE`, removed bare `assert` in `oracle.py`, guarded optional `numpy`.
- **Open Issues (`9`):** `#78`, `#77`, `#76`, `#75`, `#74` (certificate auditor red-flag tightening — note `#74`/`#75` identify weak spots to avoid when porting!), `#53`, `#46`, `#44`, `#22`.

## 2. Live Formal-Verification & Test Audit (`Laws 3 & 5`)

All checks executed live on `main @ 3cecb837` (`$0.00` CPU, zero network during checks):
- **Pure-`Init` Lean `4.36.0` Zero-Axiom Gate (`formal/verify_lean_axioms.py --r5-controls`):** **`PASS` (`48s`)** — **`200/200` declared theorems** (`104` in `FlowCutConservation.lean`, `96` in `Packed24Ternary.lean`) verified literally **`[]` axioms** (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`/`omega`/`simp`/`decide`); **`leanchecker --fresh` `PASS`** on `Packed24Ternary`, `FlowCutConservation`, `VerifyAxioms`; **`2/2` R5 negative controls caught** (`R5_AX_01_PROPEXT_INJECTION`, `R5_AX_02_OMITTED_THEOREM`); `lean_sources_sha256: dd61db769295...`.
- **Static Lean Source Lint (`python3 -B -m soko_mcp.lean4_auditor formal/lean4/*.lean`):** **`0` findings (`ok: true` 3/3 files)**.
- **Exact-`Q` Python + C11 ASan/UBSan Golden Parity (`tests/test_formal_packed24_flowcut.py`):** **`5/5 OK` (`67.7s`)** — `0` float literals, `0` `/` div ops, `0` bare `assert`s, `9/9` R5 negative controls caught, `15` graphs / `20` min-cuts / `5` strict Picard–Queyranne separations, `48`-state concrete 2D conservation BFS, 3-way C11 == Python golden parity (`golden_parity_sha256: c0afe5277ce2...`).
- **TCB Integrity & Verifier Suites:** `soko_mcp.integrity` **`PASS` (`21/21` files, `c862be8b87b7...`)**; `79/79 OK` (`1.08s`) across `test_two_checker_farkas_bellman`, `test_phase_window_witness`, `test_lean4_auditor`, `test_audit_status_fail_closed`, `test_anchored_fullmatch`, `test_precision_must_fail_controls`, `test_hygiene_guards_license`.

## 3. 3-Way Pure-`Init` Lean `4.36.0` Compatibility (`soko` × `CoreInit` × `BraidCore`)

| Repo | Toolchain | Public/User Thms | Axiom Footprint | Unique Verified Geometric / Formal Pillar |
| :--- | :---: | :---: | :---: | :--- |
| **`Foundation-0/core-init`** | `leanprover/lean4:v4.36.0` | `234` pub (`253` user) | `[]` (`100%`) | `NatArith`, `IntDiffRing`, unquotiented `RatQ`, `LinAlg` (`Vec2.cross`, `Mat2.det`, Lagrange, Cauchy–Schwarz, planar Cayley–Menger), `Farkas`, `Quant` (`pack5Trits`) |
| **`Foundation-0/braid`** | `leanprover/lean4:v4.36.0` | `75` pub | `[]` (`100%`) | `HodgeSimplicial` ($\partial_1\circ\partial_2=0$, $L_1=B_1^\top B_1+B_2 B_2^\top \succeq 0$, harmonic cycles $\ker L_1=\ker B_1\cap\ker B_2^\top$, $\beta_1:1\to 0$), `DagBlindness`, `BorromeanHypergraph`, `LockKeyExact` |
| **`ahrazzle/soko` (`formal/lean4/`)** | `leanprover/lean4:v4.36.0` | `200` (`104+96`) | `[]` (`100%`) | `FlowCutConservation` ($s$-$t$ flow-cut weak/strong duality, submodular min-cut lattice, unique Picard–Queyranne `sink_minimal` cut, Lawler hyperedge obstruction, 2D zone conservation) + `Packed24Ternary` (`3^5=243` bijection, `13` fail-closed out-of-band sentinels `243..255`, LUT GEMV + overflow + reciprocal mulhi16) |

**Compatibility Verdict:** **100% drop-in compatible (`528` total literal-`[]`-axiom theorems on identical `leanprover/lean4:v4.36.0`, zero Mathlib).** `soko`'s Section-0 constructive `Nat` bootstrap (`nat_add_right_cancel`, `leBool`, `ltBool`, `eqBool`) is verbatim deduplicable onto `CoreInit.NatArith`, and `soko` supplies the **exact two missing formal layers** (`FlowCutConservation` + `Packed24Ternary`) that `CoreInit` (`Vec2`/`RatQ`/`Farkas`) and `BraidCore` (`HodgeSimplicial` $\ker\partial_1$) do not yet carry!

## 4. Exact-Operator Braid onto `LPI-28`'s 4 Technical Bottlenecks (`Stage A -> Stage B`)

### Bottleneck 1 — Planar Geometry & Pathway Extraction from PDF Vectors
| Source (`branch/PR#`, `file:line`) | Exact Bare Operator (`Stage B`) | Direct `LPI-28` Application |
| :--- | :--- | :--- |
| `main` (PR `#81`), `formal/lean4/FlowCutConservation.lean:633–1140` | `AdjPath`, `reachFrom`, `reachFrom_iff_adjPath`, `T_B1`/`T_B2` max-flow = min-cut (`[]` axioms) | Certifies connected linear pathways (exterior railing runs, stairs, deck perimeters) and minimum topological cut-sets exposing broken paths/gaps after vector planarization. |
| `main` (PR `#81`), `FlowCutConservation.lean:1917–2093` & `experiments/transport_relaxation/universal_flow.py:156–190` | `T_B5` submodular min-cut lattice, `T_B6` unique Picard–Queyranne `sink_minimal` cut, `residual_source_partition` | Canonical, order-independent extremal separation of adjacent zones/assemblies; eliminates tie-break ambiguity when cutting multi-room incidence graphs. |
| `main` (PR `#81`), `FlowCutConservation.lean:2098–2140` | `T_B7_lawler_shared_predicate_gadget_obstruction` (`sharedPredTrueCost=0` vs gadget `>= w`) | **Anti-bug invariant:** forbids collapsing disjoint blueprint edges sharing one layer/callout tag through a shared proxy node (prevents spurious cross-path bridging!). |
| `main` (PR `#47`), `experiments/transport_relaxation/phase_window_witness.py:129–353` | `_clip_and_knots` + `certify_phase_window_transport` + clean-room `verify_phase_window_certificate` (`Fraction`) | Exact-`Q` 1-D collinear interval knot sweep: deduplicates double-drawn CAD segments along any wall/railing axis without epsilon drift AND catches false union-continuity gaps! |
| `main` (PR `#24`), `experiments/transport_relaxation/dinic_kernel.py:19–125` | `CertifiedDinic` + independent `verify_9flow_min_cut` (does not trust solver residuals) | Zero-dep integer max-flow / min-cut checker for pathway/zone separation witnesses. |
| `main` (PR `#61`), `experiments/landmark_dual_bounds/hero_assignment_bounds.py:111–223` | `solve_exact_bipartite_assignment` + `verify_bipartite_assignment_dual` (`Fraction` Hungarian `(u,v)`) | Exact-`Q` optimal bipartite binding of dimension/callout text anchors to vector edges (and plan↔elevation cross-view matching), with zero-slack tie detection for abstention. |

### Bottleneck 2 — Exact Metric / Rational Verification (`KG-LPI28-2`)
| Source (`branch/PR#`, `file:line`) | Exact Bare Operator (`Stage B`) | Direct `LPI-28` Application |
| :--- | :--- | :--- |
| `main` (PR `#61/#68`), `experiments/landmark_dual_bounds/hero_assignment_bounds.py:38–108` | `parse_strict_fraction` (fullmatch regex, rejects `bool`/`float`, `<=10^60`), `ceil_fraction`, `load_strict_rational_json` | Exact rational ingestion of CAD coordinates, architectural fractions (`1/16"`), scales, slopes/rakes ($\Delta y/\Delta x$), and exact post counts (`ceil(run_len / max_spacing)`). |
| `main` (PR `#1/#25/#58`), `soko_mcp/formal_kernel.py:121–281` & `soko_mcp/checker_auditor.py:34–222` | `validate_pure_ast(exact_arithmetic_only=True)`, `alpha_skeleton_sha256`, `audit_dual_checkers` | CI gate enforcing zero IEEE-754 floats/true-div `/` in takeoff calculators AND proving independent `SPEC` vs `IMPL` takeoff checkers are algorithmically distinct (zero F-01 optimistic-`True`). |
| `main` (PR `#48/#61/#58`), `two_checker_farkas_bellman.py:89`, `quotient_consistency_lp.py:215–420`, `formal_kernel.py:1807` | `verify_farkas_lp_infeasibility`, `verify_step_consistency`, `project_quotient_1lipschitz_lp`, `rational_lp_dual` | Certifies overdetermined affine scale calibration $T: \mathbb{R}^2_{\mathrm{pdf}}\to\mathbb{R}^2_{\mathrm{real}}$ across $\ge 2$ dimension strings & sub-dimension chain sums; emits exact Farkas contradiction witness $y\ge 0$ on scale/dimension conflict! |
| `main` (PR `#62`), `mde_soko/compiler.py:51–168` | `FixedRadixCertificate.verify_division_free` (`x_scaled * den <= num * 2^r`), `load_strict_certificate_json` | Exact division-free tolerance & integer-cents quote-total verification without ever dividing into floats. |

### Bottleneck 3 — Zero-Error / Fail-Closed Verification Certificate (`KG-LPI28-1`)
| Source (`branch/PR#`, `file:line`) | Exact Bare Operator (`Stage B`) | Direct `LPI-28` Application |
| :--- | :--- | :--- |
| `main` (PR `#60/#69`), `soko_mcp/evidence.py:56–157` & `mde_soko/domain_oracle.py:703–837` | `must_fail`, `verify_certificate_gate`, `audit_soko_certificate` (`F00`–`F08` fail-closed rules) | Complete quote-certificate gate: `F00` status whitelist, `F01` dual-oracle agreement, `F02` full-VCSG digest (never rendered-only), `F03` TCB `SHA256SUMS` lock, `F05` sheet-hash binding (no cross-sheet bleed), `F08` banning unverified LLM-supplied integer totals, anti-tier-swap (`CONJECTURE`/`OBSERVED` never promoted to `VERIFIED`). |
| **OPEN PR `#79`**, `soko_mcp/gameplay_evidence.py:1–544` | Canonical JSON evidence envelope + `validate --reverify` reconstructing source projection (anti-resigning) | Auditable takeoff-quote receipt envelope (`model_replay` vs `model_proof`, explicit `limitations[]`, `must_fail_controls[]`). **Apply our live catch:** isolate native binary ELF hashes from semantic `reverify` equality! |
| **OPEN PR `#83`**, `soko_mcp/server.py:1091–1217` | `_loads_strict_json` (`<=2 MiB`, depth `<=32`, no dup keys, no `NaN`/`Inf`, fail-closed JSON-RPC) | Drop-in transport & schema hardening for an LPI-28 MCP / JSON-RPC blueprint verification server. |
| `main` (PR `#81`), `FlowCutConservation.lean:1167–1864` | `T_B3` conservation unreachability + `bedrock_collar_partition_exact` (`T_B4b`) | Pure-`Init` Lean template proving **disjoint assembly-zone conservation** ($\sum_k L_{\mathrm{zone}_k} = L_{\mathrm{total}}$) — formally impossible to double-count or drop a classified segment. |
| `main` (PR `#55/#70`), `soko_mcp/lean4_auditor.py:99` & `tests/test_precision_must_fail_controls.py` | `audit_lean4_source` (bans `: Float`, `sorry`, `axiom`, `native_decide`) + `10^-6` perturbation must-fail tests | CI lint for LPI-28 Lean proofs + adversarial `1/64"` loop-gap, `10^-6` scale-drift, and `1`-cent quote-mutation must-fail gates. |

### Bottleneck 4 — Compact Model Input Tokenization (`KG-LPI28-3`)
| Source (`branch/PR#`, `file:line`) | Exact Bare Operator (`Stage B`) | Direct `LPI-28` Application |
| :--- | :--- | :--- |
| `main` (PR `#40/#63`), `experiments/iii14_15x7_verified_floor/iii14_15x7_core.hpp:82` & `soko_mcp/analyzer.py:19–138` | `pack_canon` (`min(raw, mirror_y)`) & `inspect_room` exact symmetry/deficit pre-extraction | Canonical order- and reflection-invariant serialization of planar cycles/pathways (lex-min cycle rotation + canonical edge sort) before tokenization for tiny `0.1B–3B` models. |
| `main` (PR `#81`), `formal/lean4/Packed24Ternary.lean:355–1437` & `formal/packed24_lut.c` | `pack5`/`unpack5` (`3^5=243` bijection), `T_A5`–`T_A7` `13` disjoint fail-closed sentinels (`243..255`), `T_A8`–`T_A12` `-20%` footprint + C11 AVX2 LUT GEMV | (a) Certified C11 AVX2 ternary inference for compact `<10M–3B` specialist models (`Hone`/BitNet); (b) ultra-compact base-3 turn/cell streams (`{L,S,R}` 5/byte) with `13` formally collision-free structural control tags (`ROOM`, `RAILING`, `STAIR`, `ABSTAIN`). |
| `main` (PR `#62`), `mde_soko/README.md:48–57` & `mde_soko/spec/plane1_soko_spec.md:66–70` | Bare-JSON schema output (`parse_bare_or_embedded_json`) + **honest `0/18` `Qwen3.5-4B` open-loop spatial result** | Empirically validates LPI-28's core architecture: restrict the compact model strictly to bare-JSON local symbol/assembly labeling, NEVER freehand geometry or arithmetic! |

## 5. Honest Law-4 Obstructions & Non-Bridges (`LAW5_NO_FORCED_BRIDGE`)

1. **No continuous 2D CAD planarization in `soko`:** `soko` has zero floating-segment snapping, arbitrary-angle line-segment intersection, half-edge/DCEL face extraction, signed shoelace area, or winding-number proofs. Those MUST be supplied by `pdf_to_vcsg.py` + `CoreInit.LinAlg` (`Vec2.cross`, `Mat2.det`) + `BraidCore.HodgeSimplicial` ($\ker\partial_1$).
2. **Irrational diagonal lengths ($\sqrt{\Delta x^2+\Delta y^2}$):** `soko`'s exact-`Q` arithmetic handles squared lengths, Manhattan runs, slopes/rakes, and polygon areas directly; diagonal Euclidean lengths require exact rational interval brackets $[\underline{L}, \overline{L}]\subset\mathbb{Q}$ (`p^2 <= d^2 q^2 < (p+1)^2`) rather than floats.
3. **Open issues `#74`–`#75` & PR `#79` binary-pin defect:** Before porting `audit_soko_certificate` or `gameplay_evidence.py` into LPI-28, enforce strict `type(x) is bool` checks (`#74`), mutation-tested audit coverage (`#75`), and decouple host ELF binary hashes from semantic `--reverify` (`PR #79` live catch).
4. **Domain-specific Sokoban code (`LAW5_NO_FORCED_BRIDGE`):** PuzzleScript hero/monster/Bard/Druid rules (`oracle.py`, `flat_oracle.py`, `soko_engine.cpp` game mechanics) and `III-14`/`III-20`/`III-21` PDB search heuristics do NOT transfer to CAD blueprints — strip strictly to the bare graph/flow/rational/certificate operators above.
