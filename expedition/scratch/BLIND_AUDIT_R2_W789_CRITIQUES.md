# Blinded External Panel Verbatim Critiques — R2 Sign-Off (`W7` P1-1, `W8` P1-2, `W9` P1-1)

- **Audit Round:** `AUDIT-R2-W789-DEC05` (`2026-12-06T05:48Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `PROMPT_R2_W789.md` (`63` lines, `7,931 B`, `sha256:079723c12f6aa583fe40ac2db30aa529250312600f05cee3516844c132889e83`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/r2_w789_audit/snap/` (`36` read-only `a-w` files across `astra-ws-wave4/` [`W7`, `W8`, `ASTRA_WS_WAVE4_RECEIPT.md`] and `astra-dag-aion/` [`W9`, `ASTRA_DAG_AION_RECEIPT.md`]; `WRITABLE_IN_SNAP=0`; `aletheia audit-check PASS`; deleted post-verdict -> `SNAP_GONE=1`, `PYCACHE=0`, `0 .lake/`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `route=PASS`, `h4=PASS`, `rc=0`, `82.3s`, `7` assistant text turns, `51/51` completed `file_system.read_file` calls / `0` denied across `36/36` snapshot files, `489,675 B` JSON log `sha256:5b91f4cc938517b7008d9669e19995f94eba01927aac34794b13f764a2b6ad9e`, extracted critique `7,217 B` / `62` lines `sha256:7ce96b95f5392a464944008a602a9d14577a21426fddba81c897ff4a72e56818`, `homing=ORBITING p_fail=0.20 score=+0.60` -> `W7`: **`PASS`** `0|0|0`, `W8`: **`PASS`** `0|0|1`, `W9`: **`PASS`** `0|0|0`, `OVERALL`: **`PASS`** `0|0|1`).
  2. **Panel B (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `route=PASS`, `h4=PASS`, `rc=0`, `153.1s`, all `36/36` snapshot files read per manifest, `12,586 B` / `114` lines log `sha256:e20ee88e531c23febc217846164ef83219361684455a4aec7ab8dacaf61b689d`, `homing=ORBITING p_fail=0.20 score=+0.59` -> `W7`: **`PASS`** `0|0|2`, `W8`: **`PASS`** `0|0|2`, `W9`: **`PASS`** `0|0|0`, `OVERALL`: **`PASS`** `0|0|4`).

---

## Panel A — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All files read and cross-checked. Here is the Round-2 sign-off report.

# Round-2 Independent Sign-Off Audit — W7 / W8 / W9

## 1. Coverage Table (files and 1-indexed line ranges actually read)

| File | Ranges read |
|---|---|
| `astra-ws-wave4/STAGE1_REPORT.md` | 1-68 (full) |
| `astra-ws-wave4/STAGE1_VERDICT.json` | 1-161 (full) |
| `astra-ws-wave4/ASTRA_WS_WAVE4_RECEIPT.md` | 1-80 (full) |
| `astra-ws-wave4/w7_mla_spec_obstruction/verify_w7_mla_spec.py` | 1-420, 421-840, 841-1260, 1261-1644 (full, 4 slices) |
| `astra-ws-wave4/w7_mla_spec_obstruction/test_w7_mla_spec.py` | 1-301 (full) |
| `astra-ws-wave4/w7_mla_spec_obstruction/W7_PY_RECEIPT.md` / `W7_LEAN_RECEIPT.md` | 1-15 / 1-14 (full) |
| `astra-ws-wave4/w7_mla_spec_obstruction/MLASpecObstructionCert.lean` | 1-80, 1550-1750, 1800-1950 (spot-check slices of 2,246) |
| `astra-ws-wave4/w7_mla_spec_obstruction/VerifyAxioms.lean` | 1-192 (full) |
| `astra-ws-wave4/w7_mla_spec_obstruction/w7_results.json` | 1-200, 2080-2360, 2360-2620 (3 slices) |
| `astra-ws-wave4/w7_mla_spec_obstruction/lakefile.toml` / `lake-manifest.json` / `lean-toolchain` | 1-6 / 1-6 / 1 (full) |
| `astra-ws-wave4/w8_pr_collapse_wwhite/verify_w8_pr_wwhite.py` | 1-436 (full) |
| `astra-ws-wave4/w8_pr_collapse_wwhite/test_w8_pr_wwhite.py` | 1-113 (full) |
| `astra-ws-wave4/w8_pr_collapse_wwhite/W8_PY_RECEIPT.md` / `W8_LEAN_RECEIPT.md` | 1-33 / 1-14 (full) |
| `astra-ws-wave4/w8_pr_collapse_wwhite/PRCollapseWhiteningCert.lean` | 1-60, 690-775, 1060-1080, 1990-2219 (4 slices of 2,219) |
| `astra-ws-wave4/w8_pr_collapse_wwhite/VerifyAxioms.lean` | 1-266 (full) |
| `astra-ws-wave4/w8_pr_collapse_wwhite/w8_results.json` | 1-60, 430-560, 2040-2069 (3 slices) |
| `astra-ws-wave4/w8_pr_collapse_wwhite/lakefile.toml` / `lake-manifest.json` / `lean-toolchain` | 1-6 / 1-6 / 1 (full) |
| `astra-dag-aion/STAGE1_REPORT.md` / `STAGE1_VERDICT.json` / `ASTRA_DAG_AION_RECEIPT.md` | 1-99 / 1-207 / 1-82 (full) |
| `astra-dag-aion/w9_dag_ownership_guard/DAGGuardCert.lean` | 1-60, 760-870, 1005-1270 (3 slices of 1,270) |
| `astra-dag-aion/w9_dag_ownership_guard/VerifyAxioms.lean` / `axioms.log` | 1-119 / 1-118 (full) |
| `astra-dag-aion/w9_dag_ownership_guard/verify_w9_dag_guard.py` | 1-330, 331-643 (full, 2 slices) |
| `astra-dag-aion/w9_dag_ownership_guard/test_w9_dag_guard.py` / `w9_results.json` / `W9_DEVIN_RECEIPT.md` | 1-141 / 1-97 / 1-60 (full) |
| `astra-dag-aion/w9_dag_ownership_guard/lakefile.toml` / `lake-manifest.json` / `lean-toolchain` | 1-9 / 1-5 / 1 (full) |

## 2. Round-1 P1 Closure Checks

**W7 P1-1: CLOSED.**
- `CircularCheckpointRing` is a genuine finite ring: capacity `gamma + 1` (`verify_w7_mla_spec.py:940-942`, `evaluate_circular_ring_recovery` sets `capacity = gamma + 1` at line 948), `slot = step % capacity` (lines 956, 967, 972), prefix wrap-around overwrite counting (lines 957-958), eviction via `KeyError` in `restore` (lines 976-981), resumed forward replay (lines 994-997), prev-slot replay (lines 999-1003).
- All four witnesses route through `evaluate_circular_ring_recovery` with independent non-iterative closed-form references: `singular_gdn_closed_form` (line 1017), `forget_reset_closed_form` (line 1072), `decay_closed_form` (line 1124), called as `independent_ref_fn` at lines 1051, 1089, 1194. Comparisons are `restored` vs `independent_ref_fn(target_step)` — no `f(x)==f(x)` tautology anywhere in the file.
- Both negative legs verified in code and results: evicted prefix step 0 rejected with positive raw drift (`168/125` GDN dim2, `825878111096992287/819200000000000000` decay — `w7_results.json` R5_CTRL_4/5 metrics), undersized `gamma`-slot ring rejected (`128/125`, `225886776593751323639/204800000000000000000`). `R5_CTRL_4_SINGULAR_GDN_ZERO_CACHE_COLLISION` and `R5_CTRL_5_FP64_DECAY_INVERSION_BLOWUP` defined at `verify_w7_mla_spec.py:1409-1452`.
- `test_circular_ring_recovery_is_non_tautological_and_falsifiable` present (`test_w7_mla_spec.py:232-251`), including a wrong-reference falsification leg. Receipts, tests (22), and `w7_results.json` gates/metrics are mutually consistent. Lean side: `MLASpecObstructionCert.lean` Pure-Init, `VerifyAxioms.lean` lists all 190 theorems, `W7_LEAN_RECEIPT.md` reports 0 disallowed axioms — consistent with `STAGE1_VERDICT.json` (175 [] / 5 [p] / 10 [p,Q]).

**W8 P1-2: CLOSED.**
- Lean witness isolated to `PRCollapseWhiteningCert.lean:698-770`: `x8/cpos8/cneg8` defs (lines 698-707), norms 841/625/841 and dots 709/20 (lines 720-730), spiked dots 2704/8000 (line 728). I re-derived the margins: `709/725 - 20/841 = +581769/609725`, `2704/(104*32) - 8000/(104*85) = 13/16 - 200/221 = -327/3536`. Exact match.
- Python exact-Q witnesses at `verify_w8_pr_wwhite.py:100-122`: integer `(1,4,24,4,4,0,0,0)` giving `+3/25 -> -1/2 -> +3/25` (I re-derived 4/25-1/25=3/25; 1/8-5/8=-1/2) and squared-cosine `54/85 -> -9699/1053026 -> 54/85` (re-derived 25/34-1/10=54/85; (10201*101-40000*26)/(401*26*101) = -9699/1053026). `w8_results.json:430-560` matches exactly.
- Zero cross-attribution: `STAGE1_VERDICT.json` W8 `scope_note` explicitly states the Python witnesses are "distinct from Lean's (x8, cpos8, cneg8)... verified in verify_w8_pr_wwhite.py, not Lean"; `STAGE1_REPORT.md` §3.2 and `ASTRA_WS_WAVE4_RECEIPT.md` §2 repeat the same separation. No contradictions found in `W8_PY_RECEIPT.md`, `W8_LEAN_RECEIPT.md`, `test_w8_pr_wwhite.py` (which asserts the Python values, not the Lean ones).

**W9-P1-1: CLOSED.**
- `DAGGuardCert.lean:766-867` confirmed: `structure PlanNode` (line 766), `naiveValid` (line 803), `guardedValid` (line 822), `witnessPlan` (line 838), `witness_naive_success_guarded_failure_collision` (line 841-857) — all clean-room, no upstream TypeScript.
- The relabeling is explicit and consistent in all three root artifacts: `STAGE1_REPORT.md` §2.1 item 2 and §2.3, `STAGE1_VERDICT.json` W9 `summary` and `honest_scope_boundaries[3]` ("not upstream AGPL-3.0 plan.ts source... no formal TypeScript-to-Lean semantic equivalence theorem is claimed"), `ASTRA_DAG_AION_RECEIPT.md` §2 W9 bullet ("W9-P1-1 Closure"). No residual "plan.ts P1 Defect Certification" wording found.
- `VerifyAxioms.lean` (118 `#print axioms`) matches `axioms.log` 1:1 (118 × `[]`), matching `w9_results.json` `lean` block (118/118/118, sha256 `603349...` = receipt manifest). Python oracle metrics (676/64/384/64/225, 4096/543/468/1536, 512/388/1772, 120/600, 2400 traces/14400/26006/0 lost, 6656/136/112/7000/4380, 9/9 R5) match `STAGE1_VERDICT.json` and `W9_DEVIN_RECEIPT.md` exactly. W10 omission correctly explained as intentional.

## 3. Findings by Severity

- **P0:** none.
- **P1:** none.
- **P2 (non-blocking polish only):** `W8_PY_RECEIPT.md` reports a prior-run peak RSS of 30.31 MiB vs 20.89 MiB in the current verdict — explicitly disclosed as a prior run, not a contradiction. `MLASpecObstructionCert.lean` and `PRCollapseWhiteningCert.lean` were spot-checked in slices rather than read end-to-end; all sampled regions were consistent with the receipts.

## 4. Final Verdict Block

- `W7`: **PASS** (P0: 0 | P1: 0 | P2: 0)
- `W8`: **PASS** (P0: 0 | P1: 0 | P2: 1)
- `W9`: **PASS** (P0: 0 | P1: 0 | P2: 0)
- `OVERALL`: **PASS** (P0: 0 | P1: 0 | P2: 1)
~~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
# ROUND-2 INDEPENDENT SIGN-OFF AUDIT — W7 / W8 / W9

Scope: read-only against `astra-ws-wave4/` and `astra-dag-aion/`. No shell, no writes, no execution; all arithmetic below was cross-checked by hand from the source constants and the shipped JSON.

## 1. Coverage (files and 1-indexed ranges actually read)

```
File                                                             Lines read          Note
astra-ws-wave4/STAGE1_REPORT.md                                  1-68                full
astra-ws-wave4/STAGE1_VERDICT.json                               1-161               full
astra-ws-wave4/ASTRA_WS_WAVE4_RECEIPT.md                         1-80                full
w7_mla_spec_obstruction/verify_w7_mla_spec.py                    1-420,421-840,      4 slices, full (1-1644)
                                                                 841-1260,1261-1644
w7_mla_spec_obstruction/test_w7_mla_spec.py                      1-301               full
w7_mla_spec_obstruction/W7_PY_RECEIPT.md / W7_LEAN_RECEIPT.md    1-15 / 1-14         full
w7_mla_spec_obstruction/VerifyAxioms.lean                        1-192               full (190 active #print)
w7_mla_spec_obstruction/MLASpecObstructionCert.lean              1-80,1550-2246      SLICED (spot-check + tail)
w7_mla_spec_obstruction/w7_results.json                          1-200,2080-2620     SLICED (gates/r5 + ssm)
w7_mla_spec_obstruction/lakefile.toml|lake-manifest|toolchain    1-6 / 1-6 / 1       full
w8_pr_collapse_wwhite/verify_w8_pr_wwhite.py                     1-436               full
w8_pr_collapse_wwhite/test_w8_pr_wwhite.py                       1-113               full
w8_pr_collapse_wwhite/W8_PY_RECEIPT.md / W8_LEAN_RECEIPT.md      1-33 / 1-14         full
w8_pr_collapse_wwhite/VerifyAxioms.lean                          1-266               full (264 active #print)
w8_pr_collapse_wwhite/PRCollapseWhiteningCert.lean               1-60,690-775,       SLICED
                                                                 1060-1080,1990-2219
w8_pr_collapse_wwhite/w8_results.json                            1-60,430-560,       SLICED
                                                                 2040-2069
w8_pr_collapse_wwhite/lakefile.toml|lake-manifest|toolchain      1-6 / 1-6 / 1       full
astra-dag-aion/STAGE1_REPORT.md                                  1-99                full
astra-dag-aion/STAGE1_VERDICT.json                               1-207               full
astra-dag-aion/ASTRA_DAG_AION_RECEIPT.md                         1-82                full
w9_dag_ownership_guard/DAGGuardCert.lean                         1-60,760-870        SLICED
w9_dag_ownership_guard/VerifyAxioms.lean / axioms.log            1-119 / 1-118       full
w9_dag_ownership_guard/verify_w9_dag_guard.py                    1-330,331-643       2 slices, full
w9_dag_ownership_guard/test_w9_dag_guard.py                      1-141               full
w9_dag_ownership_guard/w9_results.json                           1-97                full
w9_dag_ownership_guard/W9_DEVIN_RECEIPT.md                       1-60                full (60-line track receipt)
w9_dag_ownership_guard/lakefile.toml|lake-manifest|toolchain     1-9 / 1-5 / 1       full
```

Disclosed limits: `MLASpecObstructionCert.lean` (1-80, 1550-2246), `PRCollapseWhiteningCert.lean` (1-60, 690-775, 1060-1080, 1990-2219), `w7_results.json` (1-200, 2080-2620), `w8_results.json` (1-60, 430-560, 2040-2069), and `DAGGuardCert.lean` (1-60, 760-870) were spot-checked per the manifest, not read end-to-end.

## 2. Round-1 P1 Closure Checks

### W7 P1-1 — CLOSED

Genuine finite circular ring, not an abstraction:
- `class CircularCheckpointRing` at `verify_w7_mla_spec.py:886-936`; `capacity` stored 889-892; `slot = step % self.capacity` 907; prefix wrap counted 908-909; `restore` raises `KeyError` on step mismatch 928-935; `can_restore` 916-920.
- `evaluate_circular_ring_recovery` 939-1049 sets `capacity = gamma + 1` (949), forces `wrap_overwrites == prefix_steps` (1028, anti-vacuity), restores each window step and compares to the closed form (965-967), replays forward from the restored state to the final step vs closed form (969-972), and replays the prev slot + one step vs closed form (974-977).
- Both negative legs are real, with positive raw drift asserted: evicted prefix step `ring.restore(0)` -> `KeyError`, raw drift vs ref(0) (998-1003); undersized `gamma`-slot ring -> `KeyError` + raw drift (1005-1018); conjunction at 1020-1025.
- Independent closed forms are non-iterative: `singular_gdn_closed_form` 1052-1069 (explicit `P·S₀ + β((n−1)Pv + v)kᵀ`), `forget_reset_closed_form` 1126-1135 (`β·v_{n−1}kᵀ`), `decay_closed_form` 1189-1204 (impulse response). Each is wired in: GDN 1097-1103, forget 1149-1155, decay 1241-1247.
- No `f(x)==f(x)` tautology: every drift term compares a ring-restored/replayed state to a closed-form value; the only self-referential equality is the structural `ring.capacity == capacity` / wrap counter, not a state comparison.
- Hand-check of the negatives (confirms the JSON, not f(x)==f(x)): with `P = I − kkᵀ`, `k=(3/5,4/5)`, `v=(2/5,1/5)`, `S_n − S_m = (n−m)(Pv)kᵀ`. Evicted slot holds `S₉` vs `S₀` -> max |·| = `168/125`; undersized slot holds `S₁₂` vs `S₄` -> `8·|(Pv)kᵀ| = 128/125`. Both match `w7_results.json:66,73` exactly.
- Controls wired: `R5_CTRL_4_SINGULAR_GDN_ZERO_CACHE_COLLISION` 1474-1494 (requires distinct states, exact gamma-step collision, and `adversarial_overwrite_detected`); `R5_CTRL_5_FP64_DECAY_INVERSION_BLOWUP` 1496-1514 (requires `fp64_catastrophic_drift_detected` and `adversarial_overwrite_detected`).
- Tests: `test_ring_buffers_restore_every_step_on_all_witnesses` 179-203 asserts capacity `= gamma+1`, `wrap_overwrites == prefix_steps`, zero drift, evicted/undersized rejection with positive raw drift; falsifiability `test_circular_ring_recovery_is_non_tautological_and_falsifiable` 205-224 drives a `wrong_ref` and asserts `pass == False` with `max_abs_drift > 0` (and exercises `KeyError` at 213-214).
- Results/receipts agree: `w7_results.json:61-92` (ctrl4/ctrl5 metrics incl. `168/125`, `128/125`, `825878111096992287/819200000000000000`, `225886776593751323639/204800000000000000000`, `ring_capacity 9/13`, `wrap_overwrites 4`), `w7_results.json:2101-2198` and `2464-2597` (per-step rows wrap slots 8/12 -> 0/1/2/3, all `max_abs_drift "0"`, `prev_slot_replay_drift "0"`); receipts `W7_PY_RECEIPT.md:11`, `STAGE1_REPORT.md:35`, `ASTRA_WS_WAVE4_RECEIPT.md:24`, `STAGE1_VERDICT.json:93-94`.

Verdict: CLOSED.

### W8 P1-2 — CLOSED

Lean-certified witness, correctly scoped to Lean:
- `x8/cpos8/cneg8` at `PRCollapseWhiteningCert.lean:698-706`; `spikeScale8` 707-708; norms `841/625/841` 718-725; dots `709/20` (and spiked `2704/8000`) 727-732; margins `cosWithNorm 8 x8 cpos8 29 25` vs `... cneg8 29 29` 745-747; spiked `104 32` vs `104 85` 749-751; restoration 760-762; `PR 8 whiteSpectrum8 = 8` 766-770.
- Arithmetic is exact: `709/(29·25) − 20/(29·29) = 709/725 − 20/841 = +581769/609725`; spiked `2704/(104·32) − 8000/(104·85) = 13/16 − 200/221 = −327/3536`; whitening (`1/20` first coord) restores the original vectors -> `+581769/609725`. Matches the claimed literal margins.

Python exact-Q witnesses, correctly scoped to Python:
- `verify_w8_pr_wwhite.py:100-122`: integer witness tuple `(1,4,24,4,4,0,0,0)` at 101; staged scaling 103-106; integer margin 3/25 -> −1/2 -> +3/25 (white restores because `scale_head` is cumulative, `20·(1/20)=1`); squared-cosine margin 54/85 -> −9699/1053026 -> 54/85 via `comparison_without_x_norm` 117-120. Confirmed by hand: iso `25/34−1/10=54/85`; spike `10201/10426−40000/40501=−9699/1053026`; white `=54/85`.

Attribution is clean, no cross-claims:
- `STAGE1_VERDICT.json:104` — Lean `+581769/609725 -> -327/3536 -> +581769/609725 on (x8,cpos8,cneg8)`, then "The distinct Python exact-Q witnesses … are verified in verify_w8_pr_wwhite.py, not Lean."
- `STAGE1_REPORT.md:50` (Lean 581769 chain) vs `:56` ("Distinct from Lean's `(x8, cpos8, cneg8)` witness, the Python exact-Q oracle … 54/85 … `(1,4,24,4,4,0,0,0)` … +3/25 -> -1/2 -> +3/25").
- `ASTRA_WS_WAVE4_RECEIPT.md:28` (Lean) vs `:29` ("Distinct from Lean's `(x8, cpos8, cneg8)` witness, the Python exact-Q oracle verifies …").
- Receipts `W8_PY_RECEIPT.md:5` and `W8_LEAN_RECEIPT.md:12`; results `w8_results.json:435-487` (iso/spike/white `integer_margin` and `cos2_margin`); tests `test_w8_pr_wwhite.py:37-43` assert `spike cos2_margin == -9699/1053026`, `white == 54/85`, `spike integer_margin == -1/2`, `white == 3/25`.

Verdict: CLOSED.

### W9-P1-1 — CLOSED

Clean-room `PlanNode` boundary relabeled everywhere, with the AGPL wall stated:
- `STAGE1_REPORT.md:28` heading "Clean-Room `PlanNode` Model of the Acyclic-Only Validator Defect (matching dossier-reported `plan.ts` P1)"; `:30` "certifies the clean-room `PlanNode` model boundary, not upstream AGPL-3.0 `plan.ts` source"; `:47` repeats the boundary + "no formal TypeScript-to-Lean semantic equivalence theorem is claimed".
- `STAGE1_VERDICT.json:30` ("certifies the PlanNode model boundary, not upstream AGPL-3.0 plan.ts source") and `:96` honest-scope entry.
- `ASTRA_DAG_AION_RECEIPT.md:23` (inline) and `:25` "Clean-Room `PlanNode` Model Boundary (`W9-P1-1` Closure)".
- Model is bespoke and matches the claim: `PlanNode` 766-770, `naiveValid` 804-805, `guardedValid` 828-829, `witnessPlan` 839, `witness_naive_success_guarded_failure_collision` 843-860 (naive `true`, guarded `false`, `dupFreeNatB [0,0]=false`, `prefixOverlap [0][0]=true`), `dedup_witness_needs_collision_detection` 862-867.
- Python mirror: `verify_w9_dag_guard.py:168-196` (`plan_checks`/`check_plan`) reproduces `(True, False, False)`, and proves fixing only dedup or only separation still fails; `w9_results.json:72-81` (`naive_valid true`, `guarded_valid false`, `no_active_overlap false`, `no_dup_needs false`).
- No upstream TypeScript appears in the snapshot; the Lean file names only the clean-room model.

Verdict: CLOSED.

## 3. Findings by Severity

P0: none.

P1: none. All three Round-1 P1 remediations are genuinely closed on the code, not just on paperwork.

P2 (non-blocking polish / evidence asymmetry):
- P2-1 (W7) — No captured `axioms.log`. `W7_LEAN_RECEIPT.md:12` states the `175 [] / 5 [propext] / 10 [propext,Quot.sound]` breakdown and `VerifyAxioms.lean:3-192` enumerates all 190 declarations, but the raw `#print axioms` output is not checked in (contrast W9, which ships `axioms.log:1-118` plus a fail-closed auditor at `verify_w9_dag_guard.py:567-607`). Reported breakdown is consistent; only the diffable artifact is missing.
- P2-2 (W7) — `prev_slot_replay_max_abs_drift` is definitionally `ZERO` at `rollback_units == 0` (`verify_w7_mla_spec.py:978-979`), because the window's lower edge has no in-window predecessor. All `k≥1` rows compute it genuinely (`w7_results.json:2166-2192`, `2539-2590`). Boundary artifact, not a tautology.
- P2-3 (W8) — `W8_PY_RECEIPT.md:31` still reports peak child RSS `30.31 MiB`, while `STAGE1_REPORT.md:14` and `ASTRA_WS_WAVE4_RECEIPT.md:5` report the current `20.89 MiB` and explicitly label 30.31 as the "prior" W8 receipt run. Disclosed, but the sub-receipt was not regenerated.
- P2-4 (W8) — Same audit-evidence asymmetry as P2-1: `W8_LEAN_RECEIPT.md:12` states `122 [] / 11 [propext] / 131 [propext,Quot.sound]` and `VerifyAxioms.lean:3-266` enumerates all 264 declarations, but no `axioms.log` is checked in.

Integrity confirmation (Lean): both certificates are Pure-Init (no `import` in `MLASpecObstructionCert.lean` or `PRCollapseWhiteningCert.lean`; only `import <Cert>` in the VerifyAxioms files). No `sorry`/`axiom`/`native_decide`/`Classical.choice` occurred in any inspected range; the decidable proofs use `by decide` (kernel reduction), not `native_decide`, and the reported `disallowed: 0` breakdowns are consistent with the enumerations. W9 additionally passes a mechanical banned-token scan over the real source (`verify_w9_dag_guard.py:525-559, 567-607`). Zero upstream-code copies are claimed and nothing in the snapshot contradicts that.

## 4. Final Verdict

```
W7:      PASS    (P0: 0 | P1: 0 | P2: 2)
W8:      PASS    (P0: 0 | P1: 0 | P2: 2)
W9:      PASS    (P0: 0 | P1: 0 | P2: 0)
OVERALL: PASS    (P0: 0 | P1: 0 | P2: 4)
```

W7 P1-1, W8 P1-2, and W9-P1-1 are all CLOSED. The four P2 items are documentation/evidence-polish only and do not gate promotion.

session_id: local-491af631dccead7381c738ef16fd9968594bec1d9f4135a995bca1f9afe1914b
~~~~
