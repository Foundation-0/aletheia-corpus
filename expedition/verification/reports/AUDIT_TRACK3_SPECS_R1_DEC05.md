# R1 Blinded 2-Architecture Non-Claude Audit (`SOP-11` / `SOP-11b`): `Foundation-0/aletheia-frontier-specs`

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-track3-specs-r1` (`#6497`) per `SOP-11` / `SOP-11b` / `SOP-14` / `SOP-20` (**`H4` STRICT ZERO CLAUDE**, `0` Gemini external auditors, `$0.00` CPU-only local verification, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/track3_specs_r1_audit/` deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Audited Target:**
  - Private remote repo **`Foundation-0/aletheia-frontier-specs`** (`isPrivate: true`, `main @ 812ab85c3b11517555225f6391f697217a2f4493`, Issue `#1` `[PRE-AUDIT / TEAM-OPEN]`, local checkout `$HOME/Projects/expedition/repos/aletheia-frontier-specs/`).
  - Packaging receipt: `$HOME/Projects/expedition/scratch/TRACK3_FRONTIER_SPECS_RECEIPT.md` (`sha256:033256e1a9c5844659325b35a0acd99845d7b1c0270407acfd61b201e10a70fd`).
- **Final R1 Consolidated Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 2 | P2: 12` — **`[BLINDED PASS]` NOT POSTED on Issue `#1`; repo remains PRIVATE `[PRE-AUDIT / TEAM-OPEN]` pending R2 hotfix & delta verification**).
  - **Core Math, Lean Formal Kernel, Verifier Purity, & Receipt Parity (`0 P0`):** Completely sound and verified. All `38/38` Pure-`Init` Lean `4.36.0` theorems compile with `0` warnings, print literal `[]` axioms, and pass `leanchecker --fresh RC=0`; `scripts/verify_specs_exact_q.py` passes `3x -I` bit-exact parity (`d372a83051d6c97b...`, `13/13` `R5` negative controls, `0` floats/`ast.Div`/bare asserts); `aletheia audit-check --lean-audit` passes (`15/15` files, `0` findings); `24/24` Markdown relative links resolve; `0` secrets, `0` host paths, `0` internal expedition tracking IDs, `0` `Bend2` code, `0` Claude references; and every empirical/analytical figure reconciles against primary expedition receipts (including all 5 uncalled `specs/03` sweep rows verified live via `simulate_optifab_ring_exact_q`).
  - **2 Blocking `P1` Defects Requiring R2 Hotfix:**
    1. **`P1-1` (`LICENSE:1-17` -> live GitHub `spdx_id: "NOASSERTION"`):** `LICENSE` contains only the 17-line Apache-2.0 appendix copyright boilerplate, omitting the actual Apache License 2.0 terms (Sections 1–9). Live GitHub API detects `license.spdx_id = "NOASSERTION"` (`key: "other"`), violating Apache-2.0 §4(a) and contradicting `README.md:5,26` and `specs/01..04:3`.
    2. **`P1-2` (`README.md:16`, `specs/03:46,69,76-90`, `scripts/verify_specs_exact_q.py:288-290,368-420`):** Spec-vs-verifier execution coverage mismatch independently flagged by BOTH blinded reviewers (`qwen4-max P1-3`, `vibe P2-2`). `specs/03:69` claims both tables are verified in `scripts/verify_specs_exact_q.py`, yet `check_kerr_h2_vs_h4()` never executes or asserts `h=3` (`99.0351%`), `h=6` (`99.9998%`), `h_ctrl=2` (`88.0173%`), `h_ctrl=6` (`99.9043%`), or the sink-only ablation (`72.4801%`), asserts only `av_mean < 4/10` rather than `== 0` for the `"0.00000000"` controlled arms, and floors `raw_avalanche_mean_q` (`4.2761/4.3605/4.3728/4.3749`) versus half-up rounded spec values (`4.2762/4.3606/4.3729/4.3750`) without asserting them.

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`) | `775.7s`, `rc=0`, `14` turns, `38` `read_file` calls (`0` shell/write) | **`NEEDS-FIX`** (`0\|3\|12`) | Verified all `38/38` Lean theorems sound/non-vacuous via static proof-term review, all `13/13` `R5` controls fail-closed, and all core rational identities. Surfaced genuine `P1-1` (`LICENSE` boilerplate-only -> confirmed live `spdx_id: "NOASSERTION"`) and `P1-3` (`specs/03` verifier coverage gap -> upheld as `P1-2`); `P1-2` (`[PRE-AUDIT / TEAM-OPEN]` tag) dismissed as intentional `SOP-11b` private pre-audit marker; `P2-8` offline MIT suspicion refuted via live `gh api` (all 3 upstream repos confirmed `Apache-2.0`; minor `bend2/` path-prefix polish retained); remaining `11` `P2`s confirmed legitimate. |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`) | `83.4s`, `rc=0`, `6` assistant turns, `20` `file_system.read_file` calls (`0` shell/write) | **`NEEDS-FIX`** (`0\|1\|4`) | Independently verified all `38/38` Lean theorems non-vacuous/sound, zero-float purity, all `13/13` `R5` controls, and core rational arithmetic. Surfaced `[PRE-AUDIT / TEAM-OPEN]` (`P1-1`, dismissed as intentional `SOP-11b` pre-audit badge) plus `4` genuine findings: dead `gershgorin_row_geom` `(hD : D ≤ D)` (`P2-1`), `specs/03` verifier coverage gap (`P2-2` -> consolidated into `P1-2`), `+65.67 pp` display rounding (`P2-3`), and `audit_self_ast()` negative-`Pow` blind spot (`P2-4`). |
| Council Cross-Check | Host deterministic, live API, & receipt parity | Clean `git archive` RO snapshot (`chmod -R a-w`), `lake build`, `VerifyAxioms.lean`, `4/4` `leanchecker --fresh`, `3x -I` exact-`Q`, direct `simulate_optifab_ring_exact_q` replay across all 8 `specs/03` rows, `aletheia audit-check --lean-audit`, AST/hygiene/link scans, live `gh api` license checks, primary receipt cross-check | Local CPU `$0.00` | **`NEEDS-FIX`** (`0\|2\|12`) | Confirmed `100%` of Lean, `3x -I`, `aletheia audit-check`, and primary receipt numbers (`0` `P0`). Confirmed `P1-1` (`spdx_id: "NOASSERTION"` live on GitHub) and `P1-2` (`specs/03` coverage gap, while proving all 5 missing rows ARE mathematically exact via `simulate_optifab_ring_exact_q`). Held Issue `#1` `[PRE-AUDIT / TEAM-OPEN]` and kept repo private. |

Full verbatim external reviewer critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_TRACK3_SPECS_R1_CRITIQUES.md` (`aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Offline)

| Target | Check | Result / Digest |
| :--- | :--- | :--- |
| **Remote & Local Pin** | `Foundation-0/aletheia-frontier-specs` `main` HEAD & `isPrivate` | `812ab85c3b11517555225f6391f697217a2f4493`, `isPrivate: true`, Issue `#1` `OPEN`, `15/15` archive files match receipt SHA-256 bit-for-bit |
| **GitHub License API** | `gh api repos/Foundation-0/aletheia-frontier-specs --jq '.license'` | **`spdx_id: "NOASSERTION"`, `key: "other"`** -> **CONFIRMS `P1-1`** (`LICENSE` is 17-line boilerplate only) |
| **Lean `4.36.0` Build** | `lake build` on clean snapshot copy (`leanprover/lean4:v4.36.0`, `0` external packages) | **`Build completed successfully (13 jobs)`**, `0` warnings, `RC=0` |
| **Lean Axiom Audit** | `lake env lean VerifyAxioms.lean` (`17 + 8 + 13 = 38` theorems) | **`38/38` literal `does not depend on any axioms`** (`0` `Classical.choice`/`propext`/`Quot.sound`/`sorryAx`) |
| **Lean Kernel Replay** | `lake env leanchecker --fresh` (`CausalEndocrineGate`, `QuorumQuenchingSafety`, `MultiChannelQSIContraction`, `VerifyAxioms`) | **`4/4` `RC=0`** |
| **Lean Diff vs Studies** | `diff -u` of all 3 `.lean` modules against verified `studies/{causal_endocrine_fv,qsi_halo_safety,emergent_braids}/` | **Proof terms 100% identical**; only internal `EXP-*`/`Law-5` prose comment labels stripped |
| **Exact-`Q` `3x -I` Parity** | `scripts/verify_specs_exact_q.py` under `-I -B`, `-I -O -B`, `-I -B -W error` | **Bit-exact `3/3`:** stdout `sha256:d372a83051d6c97b96561c5161a6c30c6e82fc8af48d393803f81ababdc154b7`, `0` stderr bytes, `payload_sha256:e621ddbfb6ead9a8820cb99d2572748bc4c5591ff4c103007dd5d4881bd66774`, **`13/13` `R5` controls PASS** |
| **Independent AST Purity** | Host AST walk of `scripts/verify_specs_exact_q.py` | `floats=[]`, `ast.Div=[]`, `aug_divs=[]`, `asserts=[]`, `float()=[]`, stdlib-only imports, `0` negative exponents |
| **Live `specs/03` Full Sweep** | Direct host replay of `simulate_optifab_ring_exact_q` across ALL 8 rows in `specs/03` | **`8/8` gain percentages exact:** `h=2` `71.7856%`, `h=3` `99.0351%`, `h=4` `99.9528%`, `h=6` `99.9998%`; sink-only (`h_gain=2,h_ctrl=4`) `72.4801%`; dynamic `h_ctrl=2` `88.0173%`, `h_ctrl=4` `98.8700%`, `h_ctrl=6` `99.9043%`; all `8/8` controlled avalanche means exact `0.00000000` (proves math is 100% exact while confirming `P1-2` script omission) |
| **Full Repo `aletheia audit-check`** | `--lean-audit --allow-project-import ... --scripts ... --safety-scan --include-host-hygiene --strict-ancestors` | **`PASS`** (`files_scanned: 15`, `lean_files_checked: 4`, `lean_findings_count: 0`, `r4_scripts_passed: 1/1`, `safety_findings_count: 0`, `leak_count: 0`, `path_findings_count: 0`, `bare_assert_count: 0`, `crlf_count: 0`, `pycache_count: 0`) |
| **Hygiene & Links Scan** | Regex scan (`Track S*`/`KG-*`/`SOP-*`/`AUDIT-*`/`EXP-*`/`#64xx`/`Law-*`/`CS-*`/`P43x..P44x`/host paths/`Bend2`/Claude/secrets/ELF/CRLF) + Markdown link resolver | **`0` hits** across all 15 files; **`24/24` relative Markdown links resolve**; `ELF=0`, `WEIGHTS=0`, `CRLF=0`, `PYCACHE=0` |
| **Upstream License Live Check** | `gh api` on `HigherOrderCO/{HVM2,Bend1,HVM3,Bend2}` & `bendlang/bend` | `HVM2`, `Bend1`, `bendlang/bend` = **`Apache-2.0`**; `HVM3` = **`MIT`**; `HigherOrderCO/Bend2` = **`NONE`** (quarantined, `0` copy) |

---

## 3. Expedition Primary Receipt Numerical Parity Audit

All quantitative claims across `README.md` and `specs/01..04.md` were cross-checked against verified primary expedition receipts (`0` fabricated or inflated figures):

| Monograph / Metric | Claimed Value in Repo | Verified Primary Source Receipt | Parity |
| :--- | :--- | :--- | :---: |
| **`specs/01` WSC Poisoning & Forgetting** | `W3` `0.0%` poison vs `W1` `72.5%–74.4%`, `W2` `70.6%–71.9%`; forgetting `+0.0321/+0.0479` vs `+0.1390/+0.1583`; `53.1%` stealth boundary; `5.5 MiB` `0.4816 ms` (`99.391%` hidden) vs `11 MiB` `0.9612 ms` | `scratch/CAUSAL_ENDOCRINE_FV_WSC_EXPEDITION.md:24-26,68-71,85-89,98-115` | **EXACT** |
| **`specs/01` `Bend-CE` Kills & TCB Ratio** | Vanilla IC killed `50–350×` (Center-2) / `100–1,000×` (GEMM); `13,395/3,861 = 3.4693×` TS/Lean ratio; `128×128×32 = 1,048,576` FLOPs (`<= 0.5%` overhead) | `scratch/BEND_CAUSAL_ENDOCRINE_THEORY_SPEC.md:25-68` | **EXACT** *(see `P2-8` for `bend2/` subdir path)* |
| **`specs/02` Anti-Selection, `OrthTriad`, Council, MoE Kill** | `0%` stealth vs `100%` antibiotic (`359/200`, `-3/20`, `0.4319` `c_s=0` drift); `OrthTriad` `0.9204` (`15/15`, `DI-1` `-11.46%`, `DI-2` `-81.4%`, `ker(Δ³)` `55.0%`); Council `+65.67 pp` (`68.58%` vs `2.92%` = `(823-35)/1200`, `100%` clean); MoE Zipf kill `0/15` (`0.6856 / 6.05%`) | `cartography/EMERGENT_BRAID_ATLAS_DEC04.md:15-82` & `scratch/QSI_HALO_CONVERGENCE_EXPEDITION.md:81-118` | **EXACT** *(see `P2-1`, `P2-2`, `P2-3` wording polish)* |
| **`specs/03` Photonic `h=2` Kill -> `h>=4` Law** | `h=2` `71.79%` (`71.7856%`, `9,087×` vs `0.0079%` static, `0%` avalanche, KILLED `< 90%`); `h=4` `99.9528%`; `h_gain=2 + h_ctrl=4` `98.8700%` vs `h_ctrl=2` `88.0173%`; `OptiFab G³` `-6.25%` $\kappa_{\max}$, `+9.33/+10.77 dB` | `scratch/QSI_HALO_CONVERGENCE_EXPEDITION.md:88-91,118`, `cartography/EMERGENT_BRAID_ATLAS_DEC04.md:100`, & live `simulate_optifab_ring_exact_q` replay | **EXACT** *(see `P1-2` script coverage)* |
| **`specs/04` `127-bit DetReduce` & `LOCK × KEY` Graph** | `14.60 -> 1.00` (MaleCNS `W8_s` `48-bit`), `13.73 -> 1.00` (`<2^126`), `14.73 -> 1.00` (safety bus), `skild-ai/steel` `96,968×` (`20/20 -> 1/20`), Gate-0 `4/4` `2.09e9` / `184,228` ULP / `max ΔNLL 7.48e-5`; `58 -> 59` cards, `2/4 = 50%` tournament precision, `7` physical firewall walls | `scratch/BRAID_TOURNAMENT_W1_REPORT.md:13-70`, `scratch/BRAID_MATCHER_V1_RECEIPT.md:15-69`, `scratch/PORTAL_SKILD_STEEL_EXCAVATION.md:20,114,124`, `scratch/GRAND_CONVERGENCE_FUSION.md:25,156-197`, `scratch/detreduce_gate0_results.json:31,112` | **EXACT** *(see `P2-12` split row 4)* |

---

## 4. Consolidated Findings (`P0 = 0 | P1 = 2 | P2 = 12`)

### `P0` (Critical / Blocking): None (`0`)

### `P1` (Major / Blocking): `2` Items

1. **`P1-1` — Incomplete Apache-2.0 `LICENSE` File Causing Live GitHub `spdx_id: "NOASSERTION"` (`LICENSE:1-17`, `README.md:5,26`, `specs/01..04:3`)**
   - **Source:** `qwen4-max` (`P1-1`), independently confirmed via live `gh api repos/Foundation-0/aletheia-frontier-specs --jq '.license'`.
   - **Evidence:** `LICENSE` (`640 B`, 17 lines) contains only the Apache-2.0 appendix copyright boilerplate ("Licensed under the Apache License... You may obtain a copy at..."), omitting the full Apache License 2.0 terms (Definitions and Sections 1–9, ~201 lines). GitHub Licensee consequently reports `{"key": "other", "name": "Other", "spdx_id": "NOASSERTION"}`, contradicting the `Apache-2.0` badge/headers and violating Apache-2.0 §4(a).
   - **Minimal R2 Fix:** Replace `LICENSE` with the full canonical Apache License 2.0 text (201 lines) retaining `Copyright 2026 Foundation-0 Contributors` in the appendix notice, and confirm live `gh api` detects `spdx_id: "Apache-2.0"`.

2. **`P1-2` — `specs/03` Exact-`Q` Verifier Execution Coverage & `ctrl_av == 0` Assertion Gap (`README.md:16`, `specs/03:46,69,76-90`, `scripts/verify_specs_exact_q.py:288-290,368-420`)**
   - **Source:** Independently flagged by BOTH blinded reviewers (`qwen4-max P1-3`, `vibe P2-2`) and cross-checked live on host.
   - **Evidence:** `README.md:16` states the script "independently certifies every rational threshold" and `specs/03:69` states "Both architectures below are verified with zero floating-point arithmetic in `scripts/verify_specs_exact_q.py`". However, `check_kerr_h2_vs_h4()` only runs and asserts `h=2` (`71.7856%`), `h=4` (`99.9528%`), and `h_ctrl=4` (`98.8700%`), omitting:
     - `h=3` (`99.0351%`), `h=6` (`99.9998%`), `h_ctrl=6` (`99.9043%`), the exact `h_ctrl=2` percentage (`88.0173%`, whose failure alone is tested in `R5_06`), and the sink-only ablation (`72.4801%` at `specs/03:46`).
     - Exact `ctrl_av == 0` assertion (`verify_specs_exact_q.py:289,368-371` only checks `av_mean < Fraction(4, 10)`, whereas `specs/03:76-90` reports `0.00000000`).
     - Consistent rounding/assertion on `raw_avalanche_mean_q` (`verify_specs_exact_q.py:383` uses integer floor -> `4.2761/4.3605/4.3728/4.3749` vs half-up rounded `4.2762/4.3606/4.3729/4.3750` in `specs/03:76-79`).
   - **Host Cross-Check Note:** Direct host invocation of `simulate_optifab_ring_exact_q` confirmed ALL 5 omitted percentages (`99.0351%`, `99.9998%`, `88.0173%`, `99.9043%`, `72.4801%`) and `ctrl_av == 0` (`0.00000000`) ARE mathematically 100% exact.
   - **Minimal R2 Fix:** Call and exact-assert `h=3`, `h=6`, `h_ctrl=2` (`88.0173%`), `h_ctrl=6`, and the sink-only ablation (`72.4801%`) inside `check_kerr_h2_vs_h4()`, assert `ctrl_av == 0` on controlled non-avalanche arms, and align `raw_avalanche_mean_q` half-up formatting (`fmt_q` / `fmt_dec_exact`) with `specs/03:76-79`.

---

### `P2` (Minor / Non-Blocking): `12` Items (Recommended for R2 Batch Cleanup)

1. **`P2-1` — `DI-2` step-transient wording (`specs/02:102`, `qwen4-max P2-1`):** `1.00 × 1/5 = 0.20`, not `0.40`. Cross-check of `scratch/probe_emergent_braids.py:935-949` confirms token-1 `|Δ³|` drops `1.00 -> 0.20` while peak step-transient `|Δ³|` (`|-2| = 2.00`) drops `2.00 -> 0.40 < 0.45`. Clarify wording to state both token-1 (`1.00 -> 0.20`) and peak transient (`2.00 -> 0.40 < 0.45`).
2. **`P2-2` — `+65.67 pp` display rounding (`specs/02:109,119`, `README.md:63`, `qwen4-max P2-2` + `vibe P2-3`):** Displayed rounded cells give `68.58% - 2.92% = 65.66 pp`, while exact unrounded counts give `(823 - 35)/1200 = 65.6667% = +65.67 pp`. Add a 1-line footnote noting unrounded trial-count subtraction.
3. **`P2-3` — `"all 12 single/pairwise subsets"` count wording (`specs/02:91`, `README.md:63`, `qwen4-max P2-3`):** Four components yield `C(4,1)+C(4,2) = 10` single/pairwise subsets; the 12 comparators in `probe_emergent_braids.py:844-858` are `1` unprotected + `4` singletons + `6` pairs + `1` naive-wired full arm. Update wording to `"all 12 comparator arms (unprotected, 4 singletons, 6 pairs, and naive-wired full)"`.
4. **`P2-4` — Omitted preconditions in Lean summary table (`specs/01:50,56`, `qwen4-max P2-4`):** Row #8 (`somatic_closure_cost_bound`) omits `cBase <= cSafe` (`CausalEndocrineGate.lean:657`) and Row #14 (`lora_cumulative_norm_bound`) omits `w0 <= rhoMax` (`:748`). Add both preconditions to the table summaries.
5. **`P2-5` — `T1` vs `T1b` prose conflation (`specs/02:35`, `qwen4-max P2-5`):** `T1_rank_deficient_channel_evasion` proves an exact fixed point `basis4(j, K_j)` under `W_jj = delta_j` and `OrthoColumn W j` (`MultiChannelQSIContraction.lean:658-659`), while `T1b_rank_deficient_general_persistence` relaxes to `delta_j <= W_jj` (without `OrthoColumn`) and proves persistent lower bound `K_j <= (iterHill t x)_j` (`:807-815`). Separate the two statements in the table row.
6. **`P2-6` — Hardware SKU precision (`specs/01:117`, `qwen4-max P2-6`):** `"1× 8 GiB RTX 3080"` omits `"Laptop"` (desktop RTX 3080 shipped in 10/12 GiB; 8 GiB is the RTX 3080 Laptop GPU). Update to `"1× RTX 3080 Laptop (8 GiB)"`.
7. **`P2-7` — Unexplained external model name in Lean docstring (`lean/CausalEndocrineGate.lean:920,929`, `qwen4-max P2-7`):** Theorem 17 cites `"SiliQwen-4 B2 Pro"` / `"128K B2 Pro"` (a public HF model, not an internal secret, but undefined inside this standalone repo). Clarify as `"reference 8 GiB 35B-A3B 128K budget"` or add a 1-line pointer.
8. **`P2-8` — Upstream `bendlang/bend` path-prefix & license prose alignment (`specs/01:84,90,98,108`, council cross-check of `qwen4-max P2-8`):** Live `gh api` confirms `HVM2`, `Bend1`, and `bendlang/bend` are all `Apache-2.0` (refuting `qwen4-max`'s offline MIT suspicion), while `HVM1`/`HVM3` are `MIT`. Inside Apache-2.0 `bendlang/bend@7ac3ae51`, the files `comp.ts`, `safe.ts`, `bendtt.lean`, `effs/*.c` reside under the repo's `bend2/` subdirectory; note that exact path in `specs/01` (distinct from the quarantined `license:null` redirect stub repo) and clarify `specs/01:84` (`Apache-2.0` for all 3 fork targets in the table).
9. **`P2-9` — NCCL API citation (`specs/04:37`, `qwen4-max P2-9`):** `ncclRedOpCreatePreMulSum` only scales built-in NCCL dtypes and cannot implement a custom 128-bit 2-limb carry-propagating reduction with sticky overflow. Replace with `"custom CUDA/NVLink allreduce kernel"` (or NCCL user-defined/plugin collective).
10. **`P2-10` — Dead unused Lean helper with trivial hypothesis (`lean/MultiChannelQSIContraction.lean:988-995`, `vibe P2-1` + `qwen4-max P2-12`):** `gershgorin_row_geom` is unused and carries `(hD : D ≤ D)` discarded via `have _ := hD`. Delete the unused helper (and re-run `lake build` + `leanchecker --fresh`).
11. **`P2-11` — `audit_self_ast()` & `DetReduce` boundary-control hardening (`scripts/verify_specs_exact_q.py:749-773`, `vibe P2-4` + `qwen4-max P2-10,P2-11`):** Extend `audit_self_ast()` to reject negative-exponent `ast.Pow`, `ast.Attribute` float calls (`builtins.float`, `__truediv__`), `pow(..., -k)`, and float format specs, and add direct `detreduce_127b_pack_limbs(1 << 126)` and `detreduce_127b_pack_limbs(-(1 << 126) - 1)` boundary negative controls.
12. **`P2-12` — `specs/04:34` merged workload row & empirical/truncation scope clarity (`specs/04:34`, `specs/03:29,69`, `qwen4-max P2-12` + council cross-check):** Split `specs/04:34` row 4 into separate `skild-ai/steel` robotics (`20/20 -> 1/20`, `96,968×` vs FP64) and batched NVFP4 / Split-KV attention (`4/4` `2.09e9` ULP, `20/20` `184,228` ULP -> `0` ULP, `max ΔNLL = 7.48e-5`) rows; document the `Q = 10^12` per-term floor truncation and `0.01` avalanche background in `specs/03`; and explicitly note in `specs/01,02,04` that 15-seed empirical summary tables report external controlled benchmark results while `scripts/verify_specs_exact_q.py` certifies the exact rational/fixed-point anchors locally.

---

### Dismissed External Findings (`0` Defects)

- **`[PRE-AUDIT / TEAM-OPEN]` in `README.md:1,27` (`vibe P1-1`, `qwen4-max P1-2`):** **Dismissed (intentional `SOP-11b` pre-audit status badge).** Because `Foundation-0/aletheia-frontier-specs` is currently private (`isPrivate: true`) and undergoing pre-audit review, carrying `[PRE-AUDIT / TEAM-OPEN]` is required until R2 achieves `0 P0 | 0 P1` (when it is upgraded to `[BLINDED PASS]` or removed before any PI-approved public release). Both blinded reviewers flagging it confirms strict prompt blindness worked.
- **Offline MIT/repo-existence suspicion (`qwen4-max P2-8`):** **Refuted via live `gh api`.** `HigherOrderCO/HVM2`, `HigherOrderCO/Bend1`, and `bendlang/bend` are all verified `Apache-2.0` repositories (`HigherOrderCO/HVM3` is `MIT`; `HigherOrderCO/Bend2` is `NONE` and strictly quarantined).

---

## 5. Next Action (R2 Hotfix -> Fast Delta Audit -> `[BLINDED PASS]`)

1. Apply minimal R2 hotfix to `Foundation-0/aletheia-frontier-specs` closing **`P1-1`** (full 201-line Apache-2.0 `LICENSE` -> verify live GitHub `spdx_id: "Apache-2.0"`), **`P1-2`** (full `specs/03` sweep assertions + `ctrl_av == 0` + aligned `raw_avalanche_mean_q` rounding in `verify_specs_exact_q.py`), and all **`12` `P2`s** (`P2-1..P2-12`).
2. Re-run `lake build`, `VerifyAxioms.lean` (`38/38 []`), `4/4` `leanchecker --fresh`, `3x -I` bit-exact parity, and `aletheia audit-check --lean-audit`.
3. Run fast blinded R2 delta audit (`qwen4-max` + `vibe/mistral-large-4-0`); upon `0 P0 | 0 P1`, post `[BLINDED PASS]` on `Foundation-0/aletheia-frontier-specs#1` (keeping repo **private** until PI approves opening public).
