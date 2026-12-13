All evidence gathered. Here is the audit report.

---

# Audit Report: `studies/sleep-consolidation-nanbeige43-part2b/` + CI workflow

## 1. Overall Verdict: **PASS WITH NITS**

All 9 preregistered gates and the emergent finding recompute exactly from the sealed receipts; the verifier, mutation suite, packaging, and CI hygiene are genuine. Two non-blocking nits: (a) the Holonomy column for the six null-control rows in the `STUDY.md` P2 table does not match the sealed receipt/stdout values; (b) `run_sleep_part2b.py` uses `trust_remote_code=True` with an unpinned HF revision (mitigated by pinned Docker image + bit-exact weights SHA-256 gate).

## 2. Gate-by-Gate Verification Table

Recomputed ratios: `11.01x = 1.531171/0.139073 = 11.0098`; `4.94x = 0.686398/0.139073 = 4.9355`; AdvAmp `-46.1% = (0.366706−0.1976)/0.366706 = −46.11%`; `+363.5% = (1.699623−0.366706)/0.366706 = +363.48%` (raw `adv_pert_l2_over_l1_prenorm` at eps 2.50, `stage_p2_rem_ladder.json`); emergent `+0.00281 = 0.197351−0.19454`; DreamAmp `−10.0% = (0.5368−0.5963)/0.5963 = −9.99%`; AdvAmp `−3.6% = (0.2564−0.2661)/0.2661 = −3.65%`.

| Gate | STUDY.md claim | Raw receipt evidence | Recomputed | Result |
|---|---|---|---|---|
| `P0_parity` VERIFIED | PPL 31.7334, 9/16, Hol 5.341537, Dream 0.571383, Adv 0.366706, cos 0.014497, gen_cond 3987.656, orth_leak 4.10e-8, k_eff 64/64 | `stage_p0_parity.json`: wt2_ppl 31.7334, n_correct 9, holonomy 5.341537, dream 0.571383, adv 0.366706, cos 0.014497, gen_cond 3987.655518 (rel diff 7.71e-6), max_v_rem_orth_leak 4.0978e-8, min_k_eff 64 | All within prereg tolerances | MATCH |
| `P2a_therapeutic_window` VERIFIED | eps*=0.30, KLD 0.022246, 9/16, Dream −9.58%, Adv −10.71%, mean −10.14% | `stage_p2_rem_ladder.json` gates: eps_star 0.3, rem_kld 0.022246, rem_prompts 9, dred 0.095815, ared 0.107064, mean 0.10144; beats orth (0.074533) and raw (KLD 0.073526) | 9.58%/10.71%/10.14% exact | MATCH |
| `P2b_live_overdose_cliff` VERIFIED | KLD 0.1391→0.3686→0.6864→1.5312 (11.01x), PPL 31.03→92.88, prompts 7→2, AdvAmp −46.1%→+363.5% | Receipt gates: kld_at 0.139073/0.368595/0.686398/1.531171, kld_jump_2p5_over_1p0 11.0098, ppl_ratio 2.92681, min_prompts 2; eps_2.50 adv raw 1.699623 | 11.0098, 2.9268, +363.48% | MATCH |
| `P1b_uncapped_3b` PARTIAL | max_abs 1.4219 ≤ 1.45 all 4; best 2.2396/120.91 beats base 3.5907 and capped 2.3375, not Hard-SHY 1.6794/76.45 | `stage_p1c_pcwsc_uncapped.json` gates: all_configs_gibbs_free true, best_wt_3b_rtn_kld 2.239585, ppl 120.905552, beats_hard_shy false, beats_part2_capped true → PARTIAL | classifier reproduces PARTIAL | MATCH |
| `torpor_freeze_anti_example` PARTIAL | 3b pass (2.2396<3.9491; 2.4781<4.7758); 4b fail (0.0503>0.0305 BF16; 0.4583<0.4748 RTN) | Receipt gates: torpor_3b_pass true, torpor_4b_pass false, wt_safe_1_bf16 0.05031 vs torpor_4b 0.030472 | PARTIAL correct | MATCH |
| `P1c_4b_pcwsc_drq` FALSIFIED | base 0.19454 beats wt_safe_1 0.201137 (+0.006597) and torpor 0.196512 | Receipt gates: base_4b 0.19454, wt 0.201137, torpor 0.196512, beats_base/beats_torpor false → FALSIFIED | delta +0.006597 exact | MATCH |
| `P1c_3b_pcwsc_drq` FALSIFIED | base 1.156981 beats best_wt_3b 1.664064 (+0.507083), torpor 1.452216 | Receipt gates: 1.156981 / 1.664064 / 1.452216, FALSIFIED | delta +0.507083 exact | MATCH |
| `P3_braid` FALSIFIED | rel_frob 0.001580, BF16 0.070256 > 0.06, pc4 0.210010 > 0.194540, interaction −0.002300 / +0.006062 | `stage_p3_braid.json`: commutator rel_frob 0.0015803, bf16 kld 0.070256, int −0.0023, pcwsc 0.21001 vs base 0.19454, int +0.006062 → FALSIFIED | all exact | MATCH |
| `zero_drift` VERIFIED | sha before == after == f013136a…c415 | `stage_p3_braid.json` zero_drift_verification exact_bit_match true, both SHAs match | MATCH | MATCH |
| Emergent `rem_only(0.30)+4b PC-WSC+DRQ` | +0.00281 KLD (0.19735 vs 0.19454), DreamAmp −10.0% (0.5963→0.5368), AdvAmp −3.6% (0.2661→0.2564) | `stage_p3_braid.json` factorial pcwsc_drq_4b: kld_rem_only 0.197351, kld_base 0.19454; stage2 log line `P3 4b PC-WSC+DRQ [rem_only]: PPL=31.8948 KLD=0.19735 P=7/16 Dream=0.5368` | +0.002811, −9.99%, −3.65% | MATCH; framed in STUDY.md as "secondary signals" of the factorial table, not as a preregistered gate — appropriately exploratory |

Cross-checks: spend arithmetic `1312×0.8/3600=0.291556`, `1269×0.8/3600=0.282`, `1188×0.8/3600=0.264`, total `3769×0.8/3600=0.837556` all match `hf_job_execution_metadata.json`; NVML blocks (61.438/77.464 W, 15.97045 Wh, 9276 samples; 63.174/79.080 W, 21.7854 Wh, 12320 samples) match between STUDY.md, metadata, and receipts. No rounding drift, sign errors, or gate-moving detected; verifier classifiers in `verify_sleep_part2b_receipts.py` are textually identical in logic to the preregistration gate strings.

## 3. Verifier & Mutation Rigor Assessment

- `verify_sleep_part2b_receipts.py` (798 lines): fail-closed `require()` throughout, no bare asserts, recomputes every gate from raw receipt fields (rel-reductions, eps* selection, best_wt_3b selection, factorial interactions, spend arithmetic, self-hashes, resume links), and never trusts stored verdict booleans. Neutral-hygiene scanner builds forbidden tokens via concatenation (e.g. `"/ho"+"me/"`) and scans every study file; bytecode artifacts rejected.
- `test_mutants.py` (532 lines): exactly **23** tamper fixtures (counted `_add` calls) covering prereg body/lock, script byte, self-hash, resealed PPL/orth-leak/verdicts/eps*/AM-GM/resume-SHA/zero-drift/factorial/NVML-disclaimer, spend, neutral leak, bytecode, zero-power — all genuine single-field attacks, most resealed with correct self-hash so only semantic checks can catch them. Boundary oracles exercise every classifier branch including exact `<` vs `<=` edges. 215 AST mutants claimed; mechanism (single-site Compare/BoolOp inversion + classifier boundary flips, killed via oracles/clean-study/tamper suites) is sound and non-vacuous.
- `check.sh`: zero-bare-assert AST scan, `sha256sum -c`, 3-mode byte-identical verifier/mutant runs (`-I -B`, `-I -O -B`, `-I -B -W error`), `mktemp -d` + trap cleanup, bytecode-free tree check.
- `SHA256SUMS`: 15 entries covering all 15 inventory files (code, docs, receipts, logs, checksums file itself excluded correctly); no model weights or binaries committed (`.gitignore` covers bytecode).
- Leak scan: no secrets, tokens, `/home/` paths, internal tracking codes, or vendor/assistant names in any study file (job IDs are public HF job identifiers).

## 4. Security & Static-Analysis Findings

- `run_sleep_part2b.py`: all `torch.load` calls use `weights_only=True` (Z-cache, Hessians, weight snapshot, packed store); no `pickle`, no `eval`/`exec` (the `exec` in `test_mutants.py` is test-harness-only, operating on the verifier's own AST); no subprocess/shell; atomic receipt writes via tmp+fsync+`os.replace`.
- **Nit (risk, mitigated):** `trust_remote_code=True` in `AutoTokenizer/AutoModelForCausalLM.from_pretrained` (~line 4455) and unpinned `hf_hub_download` revision — the stdout logs themselves show the unpinned-remote-code warning. Mitigated by pinned Docker image `pytorch/pytorch:2.6.0-cuda12.4-cudnn9-devel`, pinned `transformers 4.51.1`, and the bit-exact `weights_sha256_before` gate that aborts on any weight tampering. Recommend pinning `revision=` in a follow-on.
- CLI inputs (`--out-dir`, `--work-dir`, `--resume-from-dir`) are operator-supplied local paths, not network-facing; no path traversal surface.
- Edge cases handled: NaN/Inf guarded in Hessian mean-diag and Cholesky fallback chain; division-by-zero guarded with `max(...,1e-12)`; fp64 Cholesky fallback counted and required to be 0; `min(mean_nll,50)` PPL overflow guard; weight restoration verified by SHA.
- CI workflow: both actions pinned to full SHAs (`actions/checkout@11d5960…`, `actions/setup-python@a26af69…`), `permissions: contents: read`, `persist-credentials: false`, clean-tree enforcement (`git status --porcelain` empty), `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, 10-min timeout. No issues.

## 5. Prose & Framing Findings (`STUDY.md`)

Clear, technically exact, self-contained; negative/partial outcomes (3 FALSIFIED, 2 PARTIAL) are reported prominently in the gate table with the same formatting as VERIFIED gates; the emergent `rem_only + 4b PC-WSC+DRQ` result is presented as a secondary signal of the factorial table, not smuggled into the preregistered verdicts; NVML methodology disclaimer is explicit; scope limits section names model/splits/probes. No marketing boilerplate.

## 6. Blockers

None.

## 7. Nits / Non-Blocking Suggestions

1. `STUDY.md` P2 dose-response table (lines ~60-75): Holonomy column for the six null-control rows disagrees with sealed evidence — e.g. `null_rand_raw eps=0.30` listed as `5.3834` but receipt `holonomy_delta_vs_bf16=0.055117` → 5.396654 (stdout log: 5.3967); `null_rand_rem_orth` rows listed 5.3534/5.3672/5.4460 vs log 5.3436/5.3505/5.3682. Non-gate column; recommend correcting to receipt values.
2. `run_sleep_part2b.py` (~lines 4455-4462): add pinned `revision=` to `from_pretrained`/`hf_hub_download` to remove the `trust_remote_code` unpinned-download residual risk flagged in the stage logs.
3. `STUDY.md` could label the `rem_only(0.30)+4b PC-WSC+DRQ` result explicitly as "exploratory / not preregistered" in one clause (currently implied by "secondary signals").
4. `preregistration.json` anchor `base_4b_pcwsc_drq_kld: 0.19311` vs measured 0.19454 — anchor unused by any gate; harmless, but worth a comment if anchors are meant as parity references.