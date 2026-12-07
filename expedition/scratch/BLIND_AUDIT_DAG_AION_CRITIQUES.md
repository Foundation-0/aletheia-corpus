# Blinded External Panel Verbatim Critiques — `astra-dag-aion` (`298/298` Pure-`Init` Lean `4.36.0`: `W9`/`W10`)

- **Audit Round:** `AUDIT-ASTRA-DAG-AION-DEC05` (`2026-12-06T04:50Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/279b6fde-4d80-40ff-bdc6-c5df445a4dfa/scratch/PROMPT_BLIND_DAG_AION.md` (`66` lines, `7546 B`, `sha256:7042261b4f1074359ea6cfb2bbb486861e98d74737380b790e80ebb57197147c`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/dag_aion_audit/` (`23` read-only `0444`/`0555` files = `22` files in `$HOME/Projects/expedition/studies/astra-dag-aion/` + `$HOME/Projects/expedition/scratch/ASTRA_DAG_AION_RECEIPT.md`; `diff -rq = 0`; `aletheia audit-check PASS` on both study & snapshot; deleted post-verdict -> `SNAP_GONE=1`, `PYCACHE=0`, `0 .lake/`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `115.5s`, `6` assistant turns / `6` reasoning entries, `38` completed `file_system.read_file` calls / `0` denied calls, `384,708 B` JSON log `sha256:239a4f69eb17cec5e1b3e4cc72b6e334ecc5beb95bd62784de0db2933748d9b2`, extracted `6787 B` / `67 lines` critique `sha256:bc5aaf1dc79c9c84483ef04fbfc78467a5f5a8db462bc02d08845c7ab2890287`, `homing=ORBITING p_fail=0.22 score=+0.56` -> `W9`: **`PASS`** `P0=0 | P1=0 | P2=1`; `W10`: **`PASS`** `P0=0 | P1=0 | P2=3` *(note: `vibe` left template literal `PASS | REVISE | FAIL` in Final Block alongside `P0=0 | P1=0` counts and zero P0/P1 findings)*)
  2. **Panel B (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `route=PASS`, `h4=PASS`, `rc=0`, `367.8s`, `17516 B` / `272 lines` log `sha256:f8dd82a439b4471c523e291e69f00f5e78dba48651f2aa74fc93bbbc9f47839b`, `homing=ORBITING p_fail=0.19 score=+0.63` -> `W9`: **`REVISE`** `P0=0 | P1=1 | P2=7`; `W10`: **`PASS`** `P0=0 | P1=0 | P2=9`; Overall: **`REVISE`**)

---

## Panel A — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 23 files have now been read (with disclosed spot-sampling inside `w10_results.json`). Audit complete — here is the report.

---

# Adversarial Audit Report — `astra-dag-aion` (W9 + W10)

## 1. Files and Exact Line Ranges Read (static, read-only; nothing executed)

| File | Ranges read |
|---|---|
| `ASTRA_DAG_AION_RECEIPT.md` | 1–81 (full) |
| `astra-dag-aion/STAGE1_REPORT.md` | 1–98 (full) |
| `astra-dag-aion/STAGE1_VERDICT.json` | 1–206 (full) |
| `w9_dag_ownership_guard/lakefile.toml` | 1–9; `lake-manifest.json` 1–5; `lean-toolchain` 1 (full) |
| `w9_dag_ownership_guard/DAGGuardCert.lean` | 1–430, 431–860, 861–1270 (full, 1,270 lines) |
| `w9_dag_ownership_guard/VerifyAxioms.lean` | 1–119 (full) |
| `w9_dag_ownership_guard/axioms.log` | 1–118 (full) |
| `w9_dag_ownership_guard/verify_w9_dag_guard.py` | 1–330, 331–643 (full, 643 lines) |
| `w9_dag_ownership_guard/test_w9_dag_guard.py` | 1–141 (full) |
| `w9_dag_ownership_guard/w9_results.json` | 1–97 (full) |
| `w9_dag_ownership_guard/W9_DEVIN_RECEIPT.md` | 1–60 (full) |
| `w10_swa_yarn_qknorm/lakefile.toml` | 1–9; `lake-manifest.json` 1–5; `lean-toolchain` 1 (full) |
| `w10_swa_yarn_qknorm/SWAYaRNQKNormCert.lean` | 1–370, 371–740, 741–1104 (full, 1,104 lines) |
| `w10_swa_yarn_qknorm/VerifyAxioms.lean` | 1–181 (full) |
| `w10_swa_yarn_qknorm/axioms.log` | 1–90, 91–180 (full, 180 lines) |
| `w10_swa_yarn_qknorm/verify_w10_swa_yarn.py` | 1–270, 271–522 (full, 522 lines) |
| `w10_swa_yarn_qknorm/test_w10_swa_yarn.py` | 1–111 (full) |
| `w10_swa_yarn_qknorm/W10_DEVIN_RECEIPT.md` | 1–179 (full) |
| `w10_swa_yarn_qknorm/w10_results.json` | **1–400**, spot slices **1000–1059, 4700–4759, 7340–7399, 8495–8514**, and **8515–8563**. **Unread: lines 401–999, 1060–4699, 4760–7339, 7400–8494** (middle of `exp_a`, `exp_b`, `exp_b_seed_L128`). No full-JSON coverage is claimed. |

Toolchain/manifests confirmed by direct read: both `lean-toolchain` = `leanprover/lean4:v4.36.0` (line 1); both `lake-manifest.json` = `"packages": []`; neither certificate contains an `import` line in the ranges read (implicit `Init` only); no `sorry`/`axiom`/`native_decide`/`unsafe`/`private`/`macro`/`syntax`/`elab` tokens appear in the read certificate text.

## 2. Findings

### W9
- **P2 — read-display anomaly, disclosed:** `DAGGuardCert.lean` reads as an empty line 1 (`DAGGuardCert.lean:1`) with no visible `namespace W9` opener anywhere in lines 1–1270, yet it closes with `end W9` (line 1270) and `VerifyAxioms.lean:2-119` / `axioms.log:1-118` reference `W9.*` names. Since the logged axiom names prove the module compiled under namespace `W9`, this is almost certainly a first-line display artifact of the read tool, but I could not execute to confirm. Non-blocking; recommend host re-verification of line 1.

### W10
- **P2 — read-display anomaly, disclosed:** same pattern — `SWAYaRNQKNormCert.lean:1` reads empty, no visible `namespace W10` in lines 1–1104, but `end W10` at line 1104 and `W10.*` names throughout `VerifyAxioms.lean`/`axioms.log`.
- **P2 — first-record anomaly, disclosed:** `VerifyAxioms.lean:2` prints `W10.nadd_mul`, but `axioms.log:1` reads `'W10.nmul_assoc' ...`; no `'W10.nadd_mul'` record appears in the read lines 1–180. The in-script auditor (`verify_w10_swa_yarn.py:271-287`) enforces `found.keys() == set(names)`, so if `w10_results.json` was generated by this code the coverage holds; I could not execute to confirm. Non-blocking.
- **P2 — minor:** `W10_DEVIN_RECEIPT.md:3` is dated `2026-12-05` while the sprint/receipt date is `2026-12-06` (`ASTRA_DAG_AION_RECEIPT.md:4`, `STAGE1_VERDICT.json:8`).

No P0 or P1 findings. Spot-checked theorem statements are non-vacuous and algebraically correct: `nlogn_scaling_8x_le_9x_iff` reduces exactly to `24b <= a + bk` (valid at `k=0`); `framed_worker_sequential_commutation`/`execWave_permutation` genuinely read post-predecessor state via `disjoint_agreeOn_after_patch` + `reads`; `midrise_unbounded_error` is universal over `b>=1, C, j<2^b`; `coord_bounded_kv_perturbation` has no `M` in its statement/bound; `arch_final_total_eq` = `2,288,829,440 + 2,048 = 2,288,831,488`; `L=3W` tie and `+13/57` at `16W` check out arithmetically. Both oracles are stdlib-only, seeded (`random.Random`), `require()`-based (0 bare asserts), and `--check` is read-only (W9 `verify_w9_dag_guard.py:631-636`; W10 `verify_w10_swa_yarn.py:505-516`). All 9 W9 and 7 W10 R5 controls are non-tautological and recorded rejected. Scope boundaries (quiescent drain, abstract `RepoLog`, synthetic single-layer proxy, `L<=W` zero savings, `L>3W` symmetric refutation, `-4.11 dB` local cost) are stated consistently across all artifacts.

## 3. Cross-Artifact Reconciliation (all verified against read evidence)

| Claim | Artifacts | Evidence | Status |
|---|---|---|---|
| W9 118/118 `[]`, 0 private | VERDICT:33-48, w9_results `lean`, axioms.log:1-118 | 118 log records all "does not depend on any axioms"; 118 `#print axioms` in source order | Consistent |
| W10 180 = 132[]/15[p]/1[Q]/32[p,Q] | VERDICT:96-101, W10 receipt §2, axioms.log:1-180 | Counted from read log: 132/15/1/32; 0 `Classical.choice`/`sorryAx` | Consistent (see P2 first-record note) |
| CAS 2,400 traces, 14,400 accepted, 26,006 rejections, 0 lost | report §2.2, w9_results `cas`, receipt | `accepted = 6*traces` enforced in code; rejection subcategories 3305+1797+6239 are single-cause only, remainder multi-cause | Consistent |
| 4,096 graphs / 543 DAGs / 1,536 executions / 468 removed | w9_results `graphs`, test:42-44 | 4096-543=3553 cyclic matches | Consistent |
| Params 2,288,831,488; 19/64 @32768; 13/57 @16W; 756W vs 798W | VERDICT W10 metrics, w10_results:1-400 & 8515-8563, report §3 | Recomputed by hand from read formulas | Consistent |
| Exp A M=200 4b raw 149.6424/3.560 dB vs rms 0.7328/15.021 dB | report §3.2 table, receipt §6, w10_results:1000-1059 | JSON slice matches all four values | Consistent |
| Exp B local SWA 0.7798→0.75, 7.711→3.601 dB | report table, w10_results:8515-8563 `exp_c.local_L128` | Exact match | Consistent |

## 4. Final Block

```
W9_VERDICT: PASS | REVISE | FAIL
W9_COUNTS: P0=0 | P1=0 | P2=1
W10_VERDICT: PASS | REVISE | FAIL
W10_COUNTS: P0=0 | P1=0 | P2=3
OVERALL_VERDICT: PASS | REVISE | FAIL
```

Caveats: this was a strictly static, read-only inspection; no Lean kernel, Python execution, or hash recomputation was performed. The two certificate line-1/namespace and the `axioms.log` first-record anomalies are disclosed as P2 because the in-repo auditor code enforces the corresponding invariants and the logged `W9.*`/`W10.*` names imply the namespaces existed at build time, but host re-execution is the only way to close them definitively.
~~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
STATIC AUDIT — READ-ONLY, NO EXECUTION

1. FILES AND EXACT LINE RANGES READ

Read in full (22 of 23 files):
  ASTRA_DAG_AION_RECEIPT.md                 1-81
  astra-dag-aion/STAGE1_REPORT.md           1-98
  astra-dag-aion/STAGE1_VERDICT.json        1-206
  W9/lakefile.toml 1-9 | lake-manifest.json 1-5 | lean-toolchain 1
  W9/DAGGuardCert.lean                     1-430, 431-860, 861-1270 (=1-1270, full)
  W9/VerifyAxioms.lean                     1-119
  W9/axioms.log                            1-118
  W9/verify_w9_dag_guard.py                1-330, 331-643 (=full)
  W9/test_w9_dag_guard.py                  1-141
  W9/w9_results.json                       1-97
  W9/W9_DEVIN_RECEIPT.md                   1-60
  W10/lakefile.toml 1-9 | lake-manifest.json 1-5 | lean-toolchain 1
  W10/SWAYaRNQKNormCert.lean               1-370, 371-740, 741-1104 (=full)
  W10/VerifyAxioms.lean                    1-181
  W10/axioms.log                           1-180
  W10/verify_w10_swa_yarn.py               1-270, 271-522 (=full)
  W10/test_w10_swa_yarn.py                 1-111
  W10/W10_DEVIN_RECEIPT.md                 1-179

Partially read: W10/w10_results.json (8,563 lines total). Read windows:
  1-400, 400-471, 470-539, 690-781, 780-899, 4719-4770, 4784-4849,
  4880-4999, 5000-5089, 5090-5209, 7349-7420, 8515-8563
  => contiguous coverage: 1-539, 690-899, 4719-4770, 4784-4849,
     4880-5209, 7349-7420, 8515-8563  (~1,315 distinct lines, ~15%)
UNREAD, explicitly: 540-689, 900-4718, 4771-4783, 4850-4879,
  5210-7348, 7421-8514. No claim is made about those lines.
  In particular I did NOT read the bulk of exp_a (L=16/32/48/64/8 rows),
  exp_b context lengths 16/32/48/64/8 (5210-7348), or exp_b_seed_L128
  seeds 211-839 (7421-8514) except the 103 seed head (7349-7420).

Static-only disclosure: nothing was executed. Lean build/leanchecker,
unittest runs, RSS peaks, CRLF/symlink counts, and every SHA-256 value are
UNVERIFIED by this audit. Where numbers are "recomputed" below, that means
hand arithmetic over the code/formulas I read, not execution. Counts that
cannot be re-derived by inspection (468 redundant edges, 1,536 orders, 388
accepted phase assignments, 1,772 walks, 26,006 rejections, 4,380 accepted
n log n cases, 543 DAGs) are unverified by this audit; they are internally
consistent across JSON/report/receipt/test.

2. FINDINGS BY SEVERITY

W9 — P0: none.
  The 118 declarations are true, non-vacuous, and the framing argument is
  genuine. Spot-verified specifics:
  - Framing is real, not vacuous: FramedWorker.reads/writes (DAGGuardCert.lean:17-20);
    execWorker applies the patch to the *current* state (489), so
    execWorker wb (execWorker wa s) truly lets wb read wa's result (507-513);
    the proof closes via disjoint_agreeOn_after_patch (495-500). This is the
    strongest claim in the track and it holds.
  - execWave is a separate, state-dependent recursion (491-493) and
    execWave_permutation (521-527) uses framed_worker_sequential_commutation
    for the swap case — not a frozen-origin substitute. The frozen-origin
    variant (waveFrom, 422-427) is confined to wave/wave_permutation.
  - nlogn_scaling_8x_le_9x_iff (1248-1269): workNLogN a b (k+3) = 8*2^k*(a+b(k+3)),
    9*work = 9*2^k*(a+bk); reduces to 24b <= a+bk. k=0 gives 8a+24b<=9a,
    i.e. 24b<=a — correct, including a=0/k<24 boundary.
  - phase_zero_two_violation (928-929) discharges the hnoskip hypothesis of
    steps_discrete_ivt as necessary, so the IVT theorem is not vacuous.
  - Axiom coverage: I counted 118 "theorem" declarations by reading all
    1,270 lines; VerifyAxioms.lean has exactly 118 #print commands in the same
    order; axioms.log has 118 records, all "does not depend on any axioms".
    118/118 [] confirmed textually.

W9 P1 (1):
  W9-1 External "plan.ts P1 defect certification" is not evidenced in-bundle.
    STAGE1_REPORT.md:28,30 and ASTRA_DAG_AION_RECEIPT.md:23 assert that
    `witness_naive_success_guarded_failure_collision` certifies a P1 defect in
    plan.ts. No plan.ts, excerpt, or line reference exists among the 23 files.
    The Lean objects (PlanNode, naiveValid, guardedValid at
    DAGGuardCert.lean:766-860) are bespoke models; no theorem relates them to
    plan.ts source. The model-level witness is genuinely proven
    (naiveValid=true, guardedValid=false, dupFreeNatB=false,
    prefixOverlap [0] [0]=true, pathKey [0]=0, plus constant_collision_zero_one).
    So this is an attribution/fidelity overclaim (scope), not a false theorem.
    Fix is documentary: attach the plan.ts excerpt, or relabel as "model of an
    acyclic-only validator". No Lean/Python change needed.

W9 P2 (7):
  W9-2 "0 lost updates" is a definitional field, not a measurement.
    verify_w9_dag_guard.py:426-430 sets lost_updates = traces*6 - accepted
    immediately after require(accepted == traces*6). The real checks are the
    CAS-iff require (372) and the ledger/head invariant (388-389). The number
    is always 0 once the run passes; STAGE1_REPORT.md:41 / VERDICT:83 present
    it as a headline result.
  W9-3 Rejection breakdown does not reconcile to the total.
    STAGE1_REPORT.md:41 and STAGE1_VERDICT.json:82 give 26,006 rejections with
    "(3,305 head-only, 1,797 epoch-only, 6,239 pause-only)"; those sum to
    11,341, leaving 14,665 multi-cause rejections unstated. The JSON keys are
    precise (w9_results.json:15-19) but the parenthetical reads as a partition.
  W9-4 Two non-composable control models are presented as one lattice.
    mergeCtrl/ctrl_merge_algebra (DAGGuardCert.lean:1012-1044) proves
    unconditional .paused absorption; resumeAt (1022-1023, 1055-1077) and
    deliver() (verify_w9_dag_guard.py:306-314) implement epoch-aware
    "newer epoch resumes, pause is sticky only within an epoch". No theorem
    composes ctrlFold with resumeAt, and the Python oracle implements only the
    epoch-aware semantics. STAGE1_REPORT.md:34 lists both under one
    "Pause > Resume causal join-semilattice" claim.
  W9-5 R5 `same_level_only` mutant premise tests the wrong pair.
    verify_w9_dag_guard.py:520 passes set(owners[0]).isdisjoint(owners[1]) as
    the "mutant passes" premise, but the demonstrated collision is between
    workers 1 and 2 (owners {1:[1],2:[1]}, lines 512-521). The semantic witness
    (order_respects(x) and order_respects(y) and run(x)!=run(y)) is valid; the
    modelled mutant is mis-specified.
  W9-6 Textual auditor is a denylist with gaps (W9-only).
    verify_w9_dag_guard.py:526-528 bans sorry/admit/axiom/native_decide/
    partial/unsafe/implemented_by/extern/Classical.choice/Lean.ofReduceBool/
    trustCompiler, and 557 rejects strings/backticks/#/macro/syntax/notation —
    but `constant`, `opaque`, `noncomputable`, `set_option`, `run_cmd`,
    `@[...]` attributes and `example` are not rejected (W10 bans most of
    these at verify_w10_swa_yarn.py:261-263). End-to-end it still fails closed
    because any axiom actually used is named by #print axioms and the log is
    whitelisted to {propext, Quot.sound} (601-603).
  W9-7 "Trace/CAS serializability" headline is definitional.
    acceptedTrace_fold_stateeq (DAGGuardCert.lean:1187-1191) closes with
    `exact ih` because foldPatches unfolds identically to AcceptedTrace's step;
    it is bookkeeping, not a serializability theorem. Interleavings are only
    exercised in the finite simulator (verify_w9_dag_guard.py:350-430), which
    the scope note at STAGE1_REPORT.md:45-46 does disclose.
  W9-8 The path-overlap -> write-collision link is asserted, not proven.
    witness_naive_success_guarded_failure_collision (843-860) bundles
    prefixOverlap [0] [0]=true with Not(StateEq ...) over key 0, joined only by
    pathKey [0]=0 (831-833). There is no theorem "prefixOverlap p q -> shared
    write key", so the composition is an interpretive step.

W10 — P0: none.
  Verified textually:
  - 180 declarations (counted over 1-1104); VerifyAxioms.lean 1-181 = import +
    180 #print in exact source order; axioms.log 180 records in the same order.
  - Axiom split recomputed from axioms.log: 132 [], 15 [propext],
    1 [Quot.sound] (visibleLayerCount_seven, line 170), 32 [propext,Quot.sound];
    47 entries contain propext, 33 contain Quot.sound (receipt:35 ✓);
    zero Classical.choice/sorryAx/ofReduceBool/trustCompiler.
  - arch_final_total_eq: 409,659,392 + 28*67,113,216 = 2,288,829,440; +2,048 =
    2,288,831,488 ✓; block decomposition 16,777,216 + 50,331,648 + 4,352 =
    67,113,216 ✓ (verify_w10_swa_yarn.py:155-162).
  - Crossovers: bitsMix42Sym 56L+84m vs bitsUnif3 42L+126m => 14L vs 42W =>
    L=3W tie; at 16W 980 vs 798 = 13/57 = +22.81% ✓;
    bitsMix42K2V 756 (~-5.26%) ✓; bitsMix32K2V 644 vs 665 vs 798 ✓.
  - KV ratios 1, 5/8, 1/2, 11/32, 19/64, 131/512 ✓ from 7L+21min(L,W).
  - midrise_unbounded_error: levels are (2j-(2^b-1))*h with h=C+2; coefficient
    is odd and nonzero (940-954), so |level|>=h and |1-level|>=h-1=C+1 — both
    conclusions true for every j, so the statement is sound.

W10 P1: none found.
  Scope boundaries for the PARTIAL verdict are disclosed in four artifacts:
  short-context zero savings (STAGE1_REPORT.md:95, VERDICT:181, Lean 844-846),
  symmetric 4b/2b refutation at L>3W with 13/57 (96, 182, 867-893),
  local SWA -4.11 dB / -2.98 pp (97, 183; 7.71147224-3.60076634 = 4.1107 dB,
  0.7797619-0.75 = 2.976 pp), inverted22_44 KL 0.36805866 / 11.8x / 79.46%
  (92; JSON 5023-5031), and synthetic single-layer limits (98, 184,
  W10_DEVIN_RECEIPT.md:97, JSON design.model 371).

W10 P2 (9):
  W10-1 Unused premises / decorative guard.
    SWAYaRNQKNormCert.lean:751 binds (_hBk : 0 ≤ Bk) and (_hek : 0 ≤ ek) but
    never uses them (Bk≥0 is re-derived inside qknorm_logit_ceiling:695);
    at 997/1010 the `∀ j, j < 2^b ->` guard is introduced as `intro j _hj` and
    never used — the result holds for all j. Also conjunct `C < C+1` (999) is
    trivially true.
  W10-2 hybridKV_asymptotic_quarter is one-sided.
    848-860 proves 4*h ≤ (1+1/eps_den)*full (relative gap ≤ 1/eps), i.e. only
    the upper half of hybrid/full -> 1/4. The companion 4*h ≥ full is never a
    theorem, so "formal asymptotic 1/4 convergence" (STAGE1_REPORT.md:61) is a
    squeeze with one side unstated.
  W10-3 "Strictly independent of outlier scale M" is a formalization artifact.
    coord_bounded_kv_perturbation (812-825) and outlier_scale_cancellation
    (705-709) contain no M in their statements; independence is achieved by
    hypothesizing normSq q <= Bq and a coordinate cap delta on the perturbation.
    Nothing derives Bq's M-independence — that is an assumption about QK-RMSNorm,
    stated only in prose (STAGE1_REPORT.md:58).
  W10-4 Exp A RMS "invariance across M" is construction-forced and re-printed.
    Each key is individually RMS-normalized (verify_w10_swa_yarn.py:417-419), so
    the M factor cancels analytically. The JSON proves it: the rms joint cells at
    M=1 (480-504) are byte-identical to M=200 (840-865), e.g. 0.01128854 /
    0.73276291 / 15.0210275 in both. "Invariant to 8 decimal places"
    (STAGE1_REPORT.md:79) is true but tautological; only the raw-vs-rms contrast
    carries information.
  W10-5 R5 `output_bound` probe does not isolate the output bound.
    verify_w10_swa_yarn.py:213 calls simplex_output((1,), (2,), (0,), (1,), 1);
    p and ph are not simplex vectors (mass 1 vs 2), so the probe violates both
    the bound (2 > 1) and the mass invariant at 72. It is rejected under the
    right label, but a stricter control should be mass-feasible and fail only
    the bound.
  W10-6 W10 lacks the file-hygiene guards W9 has.
    verify_w9_dag_guard.py:610-615 and 634 reject CRLF and symlinks on its
    inputs/output; verify_w10_swa_yarn.py:290-292 and 510-514 do neither, yet
    ASTRA_DAG_AION_RECEIPT.md:5 claims "0 CRLF, 0 symlinks" for the study.
  W10-7 "Exact source order" is not enforced by the auditor.
    verify_w10_swa_yarn.py:272-274 compares sorted(line) multisets, and
    axioms.log is parsed into a dict (275-283), so order is order-insensitive.
    (I verified by reading that both files are in fact in source order.) The
    same order-insensitivity exists in W9 at 588-603.
  W10-8 Dead definitions and a naming indirection.
    mirroredRadius (73) and checkpointCount (77) are never referenced by any
    theorem or #print. halfStep C is defined as C+1 (70), while the report says
    "half-step h = C+2" (STAGE1_REPORT.md:57): correct only because
    midrise_unbounded_error instantiates mirroredLevel b (C+1) (998); a reader
    comparing def to prose sees an apparent off-by-one.
  W10-9 Axiom log is a trusted input, not re-derived.
    audit() (256-287) validates the supplied axioms.log against the supplied
    sources; a hand-forged log consistent with a tampered certificate would pass.
    The same trust boundary exists in W9 (567-607). The real evidence is the
    receipt's claimed leanchecker run, which this static audit cannot confirm.

3. CROSS-ARTIFACT RECONCILIATION

W9 (claim -> evidence -> status)
  118 public / 0 private / 118 []      -> 118 theorem decls; 118 #print; 118 log -> MATCH
  118/118 no axioms                   -> axioms.log 1-118 all "no axioms"      -> MATCH
  676 disjoint static cases           -> 169 owner-patch pairs x 4 states       -> MATCH
  64 local / 384 waves / 64 collisions-> 4*4*4; 16*24; 8*2*4                  -> MATCH
  225 ordered prefix pairs            -> 15 paths squared                       -> MATCH
  4,096 graphs / 543 DAGs             -> 4,096 enumerated; 543 hard-coded at
                                         verify_w9:247 and test:40              -> CONSISTENT, not re-derived
  468 redundant / 1,536 executions    -> counted at runtime only                -> UNVERIFIED
  512 assignments / 388 accepted      -> 8 edge-subsets x 64 phases = 512      -> 512 MATCH; 388/1772/2 UNVERIFIED
  120 orders / 600 prefixes           -> 5! and 5*120                           -> MATCH
  2,400 traces / 14,400 accepted      -> 12*200 and 6*2,400                    -> MATCH
  26,006 rejections                   -> 3,305+1,797+6,239 = 11,341            -> MISMATCH of presentation (W9-3)
  0 lost updates                      -> require at 413 + field at 429          -> MATCH (definitional, W9-2)
  6,656 retry / 136 linear / 112 quad -> sum (b+2)(8b+2) b=0..12; 8*17; 7*16   -> MATCH
  7,000 n log n / 4,380 accepted      -> 50*5*28 = 7,000                        -> cases MATCH; 4,380 UNVERIFIED
  RC=(0,0), 0 warnings, 22.36 MiB     -> receipt only                           -> UNVERIFIED (no execution)
  e7919ca05502...                     -> same value in manifest:70, report:14,
                                         verdict:58, receipt:33                  -> INTERNALLY CONSISTENT; not recomputed

W10
  180 / order / 132-15-1-32           -> counted; order compared line-by-line   -> MATCH
  72 vector trials                    -> 8 seeds x n=0..8                       -> MATCH
  7/7 R5                              -> controls() list of 7                    -> MATCH
  2,288,831,488 and 67,113,216        -> recomputed incl. block decomposition   -> MATCH
  1, 5/8, 1/2, 11/32, 19/64, 131/512  -> 7L+21min(L,W) / 28L                    -> MATCH
  616/644/665/756/798/980 per W       -> recomputed at L=16,W=1                 -> MATCH
  13/57 (+22.81%) at 16W              -> 980/798-1 = 182/798 = 13/57            -> MATCH
  756 vs 798 (-5.26%)                 -> -42/798                                -> MATCH
  Exp A M=200 raw 4b 149.6424/6.9699/+3.560 -> JSON 768-775                    -> MATCH
  Exp A M=200 rms 4b 0.7328/0.0113/+15.021  -> JSON 857-865                    -> MATCH
  Exp A rms "identical across M"      -> JSON 480-504 == 840-865                -> MATCH (tautological, W10-4)
  raw vs rms at M=1 differ <0.38 dB   -> 15.0210275-14.6423824 = 0.3786451     -> MATCH
  prefix/global unif33 0.6786/0.1144/7.264  -> JSON 5073-5081                  -> MATCH
  prefix/global mix42_22 0.9107/0.0312/11.583 -> JSON 5043-5051               -> MATCH
  local/SWA unif33 0.7798/0.1333/7.711 -> JSON 4927-4935 (== exp_c 8539-8547)  -> MATCH
  local/SWA mix42_22 0.75/0.4195/3.601 -> JSON 4897-4905                       -> MATCH
  local -4.11 dB / -2.98 pp            -> 7.71147224-3.60076634; 0.7797619-0.75 -> MATCH
  inverted22_44 KL 0.3681 / 11.8x      -> JSON 5023-5031; 0.36805866/0.03124207 = 11.78 -> MATCH
  224 queries / 9,856 logits           -> 28*8; (7*128+21*16)*8                  -> MATCH
  298 totals / 250 [] / 48 dependent   -> 118+180; 118+132; 0+48               -> MATCH

4. FINAL BLOCK

W9_VERDICT: REVISE
W9_COUNTS: P0=0 | P1=1 | P2=7
W10_VERDICT: PASS
W10_COUNTS: P0=0 | P1=0 | P2=9
OVERALL_VERDICT: REVISE

Note on the two verdicts: W10 passes because every universal claim I checked is
true as stated and every limitation (0% saving at L<=W, 4b/2b refutation beyond
3W, -4.11 dB local cost, KL 0.3681 negative control, synthetic single-layer
probe) is disclosed in the report, verdict JSON, and receipt. W9's mathematics
is equally sound; its single P1 is a documentation/attribution defect (a P1
defect in an external plan.ts is asserted as "certified" with no plan.ts in the
bundle and no model-fidelity proof), which is why it is REVISE rather than PASS.
This diverges from the sprint's own pass-6 self-audit claim of "P0: 0 | P1: 0"
(ASTRA_DAG_AION_RECEIPT.md:48).

session_id: local-86bc9bd3fd5161a2c5cf450228c92ebd52fa7f54b7c05b029e81a8a10709dec3
~~~~
