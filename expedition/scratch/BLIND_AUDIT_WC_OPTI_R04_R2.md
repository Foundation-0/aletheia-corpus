I have completed a full read of every manifest slice (including the early-truncation gaps at modal 292–451 and test 696–700), cross-checked raw↔published parity on all key ranges, and verified the arithmetic. Here is the audit.

---

# Independent Blinded Technical Audit — Round 04 Bundle

## 1. Executive Summary

**Coverage.** Read in full: `PREREGISTRATION.md` (92 ln), `REPORT.md` (190 ln), `INDEX.md` (12 ln), `README.md` (87 ln), `verify.py` (1146 ln), `test_round4.py` (926 ln), `infra/modal_round4_h200.py` (2600 ln), and the specified `results.json` / `modal_raw.json` ranges (1–250, 715–950, 5085–5320, 9455–9690, 13830–14250, 15705–15950, 17158–17287, 17420–17873). Actual files are each **+1 line** vs the manifest (trailing newline): both JSONs 17873, verify 1146, test 926, REPORT 190, modal 2600. Two early truncations (modal slice 1 at 291, test slice B at 695) were back-filled; no slice skipped.

**Raw↔published parity.** `modal_raw.json` and `results.json` are **byte-identical** on every sampled key range (header/meta/arm_a ortho+kernel bench, all three Arm A model summaries, complete Arm B, Arm C header+both summaries, Arm D tail+kill_gates). Both lack the runner's newer sufficient-stat keys (grep confirmed), consistent with the disclosed frozen-payload/updated-runner skew.

**Key arithmetic re-derived (all match).**
- Spend: `185.946 × 4.54 / 3600 = 0.2344986 → 0.2345` (≤ $2.50, 9.38%→"9.4%"); wall 185.946 ≤ 1500; client 203.62. `final_gpu_alloc_bytes 33554944 = 32.0 MiB`; `arm_d.post_teardown 734659072 = 700.6 MiB`.
- **G3 dual failure**: geomean `(0.04408/0.05501 · 0.11238/0.12346 · 0.13760/0.15245)^⅓ = 0.8699 < 1.25`; `triton_vs_dense_f32_max_abs 0.015526 > 1e-5` (≈1553×). Both enforced unrelaxed in modal:2126–2134 and verify.py:666–674; disclosed in REPORT:25/75, INDEX, prereg:81.
- G1 falsified: u64 NVFP4_g16 Δ = −0.048/−0.064/−0.093 dB (<0); NVFP4_g64 cov drift u64 > identity 3/3 (0.011344>0.010112, 0.008304>0.007382, 0.007148>0.006431).
- G4/G5: gains 0.053532/0.064425 & 0.824025/0.862774 re-derived from SQNR diffs; bw16 |ΔSQNR|=0, max|Δrel| 9.02e-17/8.33e-17, broken 0%; rm14 broken 0.66864/0.6745 on 1/32768 grid; membership 5-field 32768/0.
- G6 falsified solely by qwen NV16 `0.058596 > 0.058401` (+0.000195→"+0.00020"); G7 falsified solely by `2.28 < 2.5`.
- Arm A all-rotation NV16 loss range −0.042..−0.108 dB, u64 −0.048..−0.093 dB; INT4 win +0.434..+0.892 dB; R5 drop 19.9–21.0 dB; roundtrip ratio 1.93× — all reproduced from JSON.
- NVML physics (E/wall, E/steps, E/3600, tok/J) and Arm D output-GB/s (`128·2304·1152·2 / ms`) re-derived; 24L cache 216+24+48=288, misses=48, speedup 2914.161/77.766=37.473.

**Assessment.** The bundle is mathematically sound, fail-closed, and honest: all four falsifications (G1/G3/G6/G7) are correctly enforced and disclosed with zero goal-post moves; Arm B re-derivation scope is explicitly bounded; operators (U_64=½H4⊗¼Had163, RM(1,4) 32 masks, Conway-Sloane D_16 CVP, Q_16, Σ^¼ vs Σ^½, Triton H4 butterfly, NVFP4/INT4 scaling, trapezoidal NVML) verified correct. No critical or significant defects found. Remaining items are minor hardening/precision/test-polish (P2). SHA-256 lock is cross-consistent and runtime-enforced by `verify_meta`; independent hash recomputation was not possible under read-only/no-execution constraints.

## 2. Findings by Severity

### [P0] Critical
**None.**

### [P1] Significant
**None.**

### [P2] Minor

**P2-1 — Boolean `false` admitted by float-zero parity comparisons; `_strict_eq` list fallback.**
`verify.py:232` `all(ortho[k] == 0.0 …)`, `:303` `kp["triton_vs_dense_bf16_max_abs"] == 0.0`, `:566–567` `row0_ref_max_abs == 0.0` / `boundary_tile_max_abs == 0.0`, `:696` `broken_block_fraction_1e6 == 0.0` (also :251, :378, :644, :655, :738–739). Since `False == 0.0` is `True`, a JSON `false` in these gate-critical zero-parity fields passes, inconsistent with the `_is_int` bool rejection (`verify.py:97–98`) applied to integer fields. `_strict_eq` (`verify.py:101–108`) recurses dicts but falls back to `==` for lists (`[True]==[1]` would pass) — not reachable via `kill_gates` (no lists). *Impact:* latent adversarial-robustness gap; frozen payload uses proper floats so no active failure; R5 tests cover bool only for int fields. *Fix:* type-guard float-zero checks (`type(x) is float`), recurse lists in `_strict_eq`, add R5 controls injecting `false` into ortho/parity/row0 fields.

**P2-2 — Verifier re-derivation hardening gaps (data consistent).**
`verify_arm_c` (`verify.py:481–540`) re-derives summary means but never enforces per-projection `out_sqnr_db == −20·log10(rel_out_l2)` (Arm A enforces the analogous identity at `verify.py:281–286`); data satisfies it (e.g. `results.json:17180` 0.095169 ↔ 20.430119). `verify_arm_a` (`verify.py:296–330`) trusts `rw_bytes` without checking `== shape[0]·shape[1]·4` or `sd["shape"]` vs slug. `verify_arm_d` (`verify.py:578–587`) counts `caught is True` but doesn't validate each fault's expected code (runner ties them at `modal:1583`; frozen codes correct). *Impact:* defense-in-depth only. *Fix:* add these identity/consistency checks.

**P2-3 — Runner↔verifier gate-logic drift (no verdict impact).**
`modal.evaluate_kill_gates` G7 (`modal:~2185–2200`) uses truthy `v["passed"]` and omits `len(failure_codes)==0`; verifier G7 (`verify.py:730–745`) uses `is True` + `failure_codes==0`. Runner G2 omits `len(matrices)==21` (verifier `verify.py:657–660` has it); runner G6 uses `max(h16,1e-12)` denominator vs verifier `h16`. Both produce identical 3/7 on the frozen payload (`results.json:17856–17870`), so `_strict_eq` passes. *Fix:* align runner logic to the stricter verifier.

**P2-4 — Unchecked / imprecise prose numbers.**
`REPORT:28,125` "15/16 sub-clauses"/"1 of 16" uses a different grouping than the verifier's **22** atomic G6 checks (`verify.py:706–722`, 21 pass); not prose-verified. `REPORT:167` "within `0.2%`": 1.64624 vs 1.64282 = **0.208%** (>0.2%). `REPORT:25,75` "`16 FLOPs/B` << 206": dense 64×64 = 128 FLOPs/elem (2/MAC) ÷ 4 B = **32** FLOPs/B; "16" mixes 1-FLOP/MAC with the 2-FLOP/MAC ridge (conclusion unaffected). Correct-but-unneedle-checked duplicates: `REPORT:29` "27/27","40..55"; `:25` "~1,553x","0.1525 vs 0.1376 ms"; `:28` "−36.4%" (vs U_64: 0.0329/0.05176=−36.44%, correct); §4 "−62.3%" L57 (`results.json:17180/17253` 0.095169→0.035851, correct), "11/12", "kappa_64=3.79e8" (`results.json:14085` 379429931.69, correct); Table 0 "14.6/28/62.6 GiB". All corroborated by checked tables/needles or structural enforcement. *Fix:* 0.2%→0.21%, clarify FLOPs/B convention, reconcile the sub-clause tally, optionally extend needles.

**P2-5 — Test coverage/comment polish.**
`test_round4.py:773` comment "ALL columns incl. previously skipped 11 cols!" overclaims: dedicated cell-tamper controls exist for Table 2 cols 2/5/7/9, Table 3 cols 2/6, Table 4 cols 2/4/5/6, Table 5 cols 2/3/5, Table 6 cols 1/2/4/6, but **not** Table 2 cols 3/4/6/8, Table 3 cols 3/4/5, Table 4 cols 3/7, Table 5 col 4, Table 6 cols 3/5. `verify_report_parity` checks all of these (`verify.py:838–960`), so runtime corruption is caught — only unit coverage is partial. Most prose needles lack dedicated tamper tests (4 tested). Tables 2/4/5 header labels unenforced (only Table 3 "4 B/elem" `verify.py:867` and Table 6 "output GB/s [2 B/elem]" `verify.py:915`); manual inspection confirms correct labels. *Fix:* add per-column/per-needle controls + header checks; correct the comment.

**P2-6 — Hygiene / version-skew notes.**
`modal:15` docstring `$HOME/.venvs/aletheia-gpu/bin/python3` references a personal venv (variable-relative; not a literal absolute host path or secret; README uses plain `python3`). Runner emits fields absent from the frozen payload: `paired_delta_stats` (`modal:873`), `broken_block_count_1e6`/`rel_err_diff_sum`/`err_pow_*` (`modal:803–806`), per-item prompt SHAs (`modal:~2540`), `gb_per_s_basis` (`modal:1758`). The Arm B skew is explicitly disclosed (`REPORT:112`, `verify.py:479`, `test_01`); the others are optional/benign (aggregate prompt SHA + `test_07` corpus cross-check cover disjointness; Table 6 header covers the output-GB/s basis). *Impact:* none on integrity. *Fix:* optionally document the broader runner/payload skew; neutralize the docstring venv path.

## 3. Checklist Matrix

| Area | Verdict | Exact evidence |
|---|---|---|
| Prereg ↔ modal ↔ verify ↔ test ↔ results ↔ REPORT/INDEX/README gate alignment (G1–G7) | **PASS** | prereg:79–85 = modal:2079–2230 = verify.py:640–778; verdicts `results.json:17856–17870` = REPORT:21–29 = INDEX; minor logic drift only (P2-3) |
| **G3 ≤2e-2 BF16 AND ≤1e-5 FP32 dual failure, unrelaxed** | **PASS** | modal:2128–2129 & verify.py:668–669 both clauses; `0.8699<1.25` + `0.015526>1e-5`; REPORT:25/75, INDEX disclose both; test_09 flips 1.01e-5 & 0.015526 |
| Raw H200 payload immutability (results vs modal_raw) | **PASS** | byte-identical on 1–250, 715–950, 5085–5320, 9455–9690, 13830–14250, 15705–15950, 17420–17873; both 17873 ln |
| `preregistration_sha256` / meta spend & timing arithmetic | **PASS** | SHA consistent across all files + runtime-enforced `verify.py:188–195`; `185.946·4.54/3600=0.2345` (P2: hash not independently recomputed, no execution) |
| Arm A: U_64=½H4⊗¼Had163, Had163 masks, GSR-64 QR, U_64^T vs U_64 control, BF16 ortho, NVFP4/INT4 scaling, Triton kernel, 4 B R+W, NV16 loss ranges | **PASS** | modal:397–470 (kron/QR seed 20260401), :58–62 masks = prereg:31, :497–540 quantizers, :1180–1230 butterfly; ortho 0.0×6 / gsr 0.01944521; ranges −0.042..−0.108 / −0.048..−0.093 reproduced |
| Arm B: D_16 CVP, 32-coset RM(1,4), Q_16 Parseval/RMS, 1/32768 grid, Markov/tail, z16/paired bounds, clipped, 5-field membership, **scope honesty** | **PASS** | modal:632–700 CVP/masks; verify.py:335–480; `results.json:13834–13990` no suff-stats → scope `summary_identities…` (verify.py:479, test_01); REPORT:112 discloses bounded paired_z/moments honestly |
| Arm C: Σ^¼ vs Σ^½ vs diag_half, disjoint topics+SHA, 2048/1024, BOS=2 on 31B, held-out L2, G6 falsification | **PASS** | modal:912–1010 (s_qtr/s_half/d_half), :2008–2030 BOS strip; SHAs `results.json:13994–13995` = verify constants; test_07 corpus cross-check; G6 +0.00020 qwen NV16 |
| Arm D: mxfp8 [:8] CPU ref + 128-expert torch.equal, 6/6 R5, K=1152 bench, 24L 20 Hz trapezoidal+boundary NVML, teardown vs final, output vs R+W labeling | **PASS** | modal:1500–1535 [:8]+full_eq, :1583 6 faults, :1090–1130 trapezoid+boundary; `results.json:17424–17852`; REPORT:167/171 "output GB/s [2 B/elem]" vs Arm A "4 B/elem" (verify.py:867,915) |
| Strict JSON: dup keys, finite/underflow/overflow/−0.0, constants, `_is_int` bool, `_strict_eq` | **PASS** | verify.py:68–108; test_02/03 cover all; bool-in-float-zero edge = P2-1 |
| `verify_report_parity` Table 0 + all numeric cols Tables 1–6, dup-row rejection, headers, prose | **PASS** | verify.py:782–1010: T0 7 rows, T1 verdicts+dup, T2 8 cols, T3 5 cols+header, T4 6 cols, T5 4 cols, T6 6 cols+unit+header, 40 prose needles; unchecked prose nits = P2-4 |
| R5 negative controls (G1–G7, −0.0, bool, dup keys, cell/row/prose, Arm B/C/D) | **PASS** | test_02–10 all present, `_expect_fail` asserts code, `_sub`/`_dup_row` assert needle exists (no vacuity); coverage polish = P2-5 |
| Honesty, scope, hygiene (zero-spin, qualifiers, no secrets/host paths) | **PASS** | 4/7 honest FALSIFIED, [:8]/U_64/output-GB/s/Arm B-scope qualifiers present; grep: no secrets/literal host paths; `$HOME/.venvs` docstring = P2-6 |

## 4. Final Verdict

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=6
