# External Verifier 2 Audit (`AUDIT-214-S114-EXT2`) — `track-s114-silisphere-fused-kernel-transformer/`

- **Harness & Role:** External Verifier 2 (`claude 2.1.332 -p --strict-mcp-config --effort medium --max-turns 35 --permission-mode plan`), SOP-11 zero-model-pollution prompt (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, strictly read-only, `0` GPU runs, `0` file edits).
- **Target Scope:** `track-s114-silisphere-fused-kernel-transformer/` (`18` files; cross-checked against `notes/holosphere_kernel_transformer_2026_11_25/PREREG_S114_SILISPHERE_FUSED_ENTITY.md` & `PREREG_S114_AMENDMENT1_S107_S108_CONVERGENCE.md`).
- **Verdict:** **`NEEDS_FIX`** (`4` PR blockers + advisory hardening / wording items identified prior to `Foundation-0/aletheia` staging).

---

## Verdict

**NEEDS_FIX**

The audit runs clean on the evidence as it stands: `--check` passes, `--standalone --json` matches the stored certificate byte for byte in all 3 `-I` modes, and the verdicts `H14a=CONFIRMED`, `H14b=CONFIRMED`, `H14c=FALSIFIED` are recomputed from the raw data. Three core issues (split across `4` concrete blocker sites) block a public PR:
- **H14a kernel binding:** the H14a zero-spill result is checked against a different kernel than the one H14a ran on.
- **PREREG check fails open:** the audit silently skips the PREREG hash check when the file is missing, which is what will happen in a standalone public repo.
- **Report accuracy & preregistration accounting:** the report makes one factually false claim at `T=512`, leaves out an unfavourable `RoPE-2D-Std` baseline comparison, and omits disclosing that the `H14b` arm expansion was not locked in any preregistration.

## Trust-Boundary & Circularity Audit

**What holds**
- **Inner hashes are recomputed, not trusted.** Every inner hash (`result_sha256`, `receipt_sha256`, `cert_sha256`) is recomputed from the file contents (`s114_holosphere_audit.py:139-145`).
- **Verdicts and gates are recomputed from raw data.** `H14a`/`b`/`c` gates and verdicts come from raw `runs` and timing arrays. Recorded verdicts are only compared against the recomputed ones, using `is` for booleans (`:605-611`, `:686-691`).
- **`--check` compares the whole certificate** to a fresh recomputation (`:830`), not just its hash.
- **Numbers that are read are validated.** Every value read goes through `_as_float`, which rejects `bool`, `NaN` and `Inf` (`:130-136`).
- **Other checks:** the three receipt hashes must be distinct (`:770`), the result's `completed_utc` must fall inside the receipt's start/end window (`:356`), and the `ptxas` receipt's `cu_sha256` must match the current `.cu` (`:305`).
- **No bare asserts.** `-O` gives identical results.
- **All 27 `ptxas` kernel symbols are unique.**

**Gaps**
1. **H14a is checked against the wrong kernel (blocker).** `s114_h14a_gpu_results.json` records `cu_sha256 = 8c9c40ff...`. The current `.cu`, the `ptxas` receipt, `v2` and `h14bc` are all `15f9b3a2...`.
   - The audit checks the kernel SHA for `v2` (`:490`) and `h14bc` (`:745`), but never for `h14a`.
   - H14a's zero-spill gate (`C1`) is graded from the V2 `ptxas` receipt (`:434`). That receipt was generated at `22:47:39Z`, about 17 minutes after the H14a run ended (`22:30:14Z`), and for a different binary.
   - The V1 "9/9 zero-spill" claim (`REPORT:40`, `:152`) has no artifact in the track to back it.
2. **PREREG check fails open (blocker).** `:719-722` skips the PREREG hash check when the file isn't found, and the certificate doesn't record whether it ran. In a standalone public staging repo `notes/` won't exist, so it will skip silently.
   - The R5 test `test_sandbox_local_prereg_fallback_passes` (`test_s114_holosphere_audit_r5.py:85-88`) actually exercises that skip: the sandbox contains no PREREG copy.
   - The results' `preregistration_sha256` is only compared to a constant, which is circular when the PREREG file itself is absent.
3. **Zone-B receipts are not authenticated.** `receipt_sha256` is an unkeyed self-hash. A receipt edited and re-hashed in memory passed `_verify_inner_hash`.
   - Receipts contain no result-file hash, command, script hash or kernel hash, and `git_head` is `null`. The only link between a receipt and its result is the time window.
   - Swapping receipts between campaigns fails only because the time windows don't overlap. A forged receipt with a widened window would pass, as long as it isn't a duplicate.
   - `REPORT:160` ("binds all 3 ... receipt_sha256") overstates this.
4. **Hash and number edge cases.**
   - `_canonical_bytes` (`:98`) accepts `NaN` (`{"x":NaN}` was produced), so `NaN` in fields that are never read still hashes fine.
   - The `ptxas` fields (`:314-322`) and seeds (`:548`) use `int()`, so `0.9`, `False` and `"0"` all become `0`.
5. **Equal-wall-clock training budget is not checked.** The audit never compares `equal_wallclock.train_time_s` with `t_budget_s`. The raw data overshoots by at most `+0.115 s` (harmless), but the check is self-reported.
   - Parameter parity reads only the first seed's row (`rs[0]`, `:558`, `:663`).
6. **Command-line and error handling.**
   - `--write` silently takes precedence over `--check`.
   - `--check` accepts absolute or `../` paths (read-only, so low risk).
   - Symlinks are not rejected.
   - `AttributeError` and `OSError` aren't converted to `S114AuditError` (`:817`). They still exit `1`, but as an untyped traceback.
7. **The report is only checked for one substring.** The audit just confirms the PREREG hash appears somewhere in the report (`:727`). None of the report's numbers are checked by machine, which is how the errors below got through.
8. **Code that produced the results is not pinned.** The certificate doesn't pin the generating scripts or Amendment 1. `s114_h14a_gpu_bench.py`, `s114_fused_ops.py` and `su2_holonomy_triton.py` were last modified at `22:45-22:47Z`, after the H14a run.
9. **R5 test blind spots.** No tests cover: H14a kernel SHA, forged-but-re-hashed receipts, `NaN` in fields that aren't read, `int()` truncation, symlinks, the training-time budget, or per-seed parameters.

## Law-4 & PREREG_S114 Deviation Calibration

All inspected numeric metrics in the report match the JSONs and the certificate: H14a ratios, V2 ratios, Zone-B windows, durations and temperatures, all H14b rel%/t/p_t/mJ ratios, parameter delta `0.18%` and `0.26%`, all H14c accuracies, margins and `t` values, and the `R_test` means (`3.156` / `3.491` / `6.719` / `13.914`).

The negative results are graded literally against the locked thresholds, with no threshold moved after the fact:
- **H14c is FALSIFIED.** Covariant `S_3` OOD is `35.30%` against the `50%` floor, the margin over QK-only is `+4.24 pp`, and `A_5` is `2.42-2.58%`.
- **Full-Entity fails `C3`** at `1.3073x` / `1.3576x` mJ/tok, even though it has the best equal-step BPB.

**Problems**
- **False claim (`REPORT:119`).** The report says `CayleySU2` "achieves the lowest equal-wall-clock BPB at both T=512 (2.6203) and T=2048 ... across all 3 seeds". At `T=512`, `RoPE-2D-Std` is lower on the mean (`2.5846`) and on every seed. `Stage1a` also beats `CayleySU2` on seed 42 (`2.6279` vs `2.6295`). The claim is only true at `T=2048`.
- **Omitted comparison (`REPORT:118-119`).** Equal wall-clock `RoPE-2D-Std` beats every HoloSphere arm in-distribution at `T=512`, and it has the lowest inference energy (`0.4755 mJ/tok`; `CayleySU2` uses `1.21x` / `1.11x` as much).
  - "Proving ... come directly from ... fusion" is a causal overclaim. The MTP control only rules out MTP.
  - The gains mix two effects: more steps, because the fused kernel is faster (`887` vs `600`), and the architecture itself (equal-step gains of `-6.35%` to `-7.14%`).
- **Arm expansion was never locked (blocker).**
  - **What was preregistered:** the PREREG locked two arms, `SiliSphere-Fused-Unlooped` and `SiliSphere-Fused-Entity`. CONFIRMED means at least one arm passes, so adding `CayleySU2` and `Stage1a` raises the chance of a pass.
  - **No locked document covers it:** Amendment 1 covers only `H14d`/`H14e`, and `verification/AUDIT_LOG.md` has no entry for the extra arms. The H14b script was finalized at `22:58:57Z`, after the H14a and V2 results were known.
  - **The verdict survives:** `HoloSphere-V2-SU2-Unlooped`, which maps to the preregistered unlooped arm, passes `C1`, `C2` and `C3` on its own.
  - **But section 4 needs three things:** the arm-name mapping, an explicit statement that the verdict rests on that arm, and a label marking the added arms as exploratory and not locked.
- **H14a mixes V1 and V2 (`REPORT:18`).** The locked grade is based on V1 data, but the headline is V2 numbers (`0.6313x`, `6.35x`, `124.41x`). V2 was designed after seeing the V1 results, so it is not "pre-execution" with respect to H14a (`REPORT:150`).
  - The `146.99x` fiber-major figure is not the gated measurement. The gate `C4` metric is the BHTD-with-permute speedup, `37.86x` / `46.05x`.
- **Mislabelled BF16 error (`REPORT:49`).** "Worst BF16 Abs Err 2.129e-3" is the producer's summary value, which equals a `max_rel` field. The audit's recomputed max-abs is `1.953e-3`.
- **Overstated mechanism (`REPORT:144`).** "Confirming the softmax convex-hull closure obstruction" claims more than was tested; there is no ablation. Also, `Abelian-SO2-Phase` is statistically indistinguishable from the covariant arm on `S_3` (`p_t = 0.47`). "Consistent with" is the accurate wording.
- **Smaller wording and scope issues.**
  - "SFU-free" (`REPORT:6`, `:119`) is wrong: the SASS shows `179` `MUFU.RCP` and `81` `MUFU.RSQ` instructions. "Trig-free" is accurate.
  - There is no limitations section covering: a single consumer laptop GPU (`GA104M`), `n=3` seeds with `t(df=2)`, and the `15M`-parameter / `2.5 MB` corpus scale.
  - Amendment 1 (`H14d`/`H14e`) is not mentioned at all; it needs a status line.
  - "356.6 GB/s STREAM Triad" has no artifact behind it in this track.

## Blockers & Advisory Nits

**Blockers**
1. `s114_holosphere_audit.py:387-486`, `:434`, `:745` -- H14a zero-spill (`C1`) is graded against the V2 kernel `15f9b3a2`, but H14a ran on `8c9c40ff`.
   - **Fix:** add the V1 `ptxas` receipt for `8c9c40ff`, and require `h14a.cu_sha256` to equal that receipt's `cu_sha256`. If the receipt can't be produced, downgrade H14a's `C1` to "attested in the audit log only" and say so in the report.
2. `s114_holosphere_audit.py:719-722` -- the PREREG check fails open.
   - **Fix:** require the PREREG file, or add `prereg_verified: bool` to the certificate and fail `--check` when it is `false`. Fix `test_s114_holosphere_audit_r5.py:85` to match.
3. `REPORT_S114_HOLOSPHERE_GPU_EVAL.md:118-119` -- false "lowest T=512 ... across all 3 seeds" claim, plus the fusion-causality overclaim.
   - **Fix:** limit the claim to `T=2048`, state that `RoPE-2D-Std` is better at `T=512` and on energy, and remove "proving ... directly from fusion".
4. `REPORT_S114_HOLOSPHERE_GPU_EVAL.md:150-153` -- the arm expansion is not marked as unlocked.
   - **Fix:** add the PREREG-to-run arm-name mapping, state that H14b CONFIRMED rests on `HoloSphere-V2-SU2-Unlooped`, and label `CayleySU2` and `Stage1a` as exploratory.

**Advisory nits**
- `s114_holosphere_audit.py:336-384`: document that receipts only detect accidental edits, not forgery. Bind each result file's SHA into its receipt in future runs. Also fix `REPORT:160`.
- `s114_holosphere_audit.py:98`: use `allow_nan=False`.
- `s114_holosphere_audit.py:314-322`, `:548`: type-check values as `int` (not `bool`) instead of coercing with `int()`.
- `s114_holosphere_audit.py:539+`: check `train_time_s <= t_budget_s + epsilon`, and check parameters for every seed.
- `s114_holosphere_audit.py:817`: add `AttributeError` and `OSError` to the caught exceptions. Make `--write` and `--check` mutually exclusive, and reject symlinks.
- Pin the generating scripts and Amendment 1 in `pinned_file_sha256`. Disclose that the H14a scripts were modified after the H14a run.
- `REPORT:49`: relabel as relative error, or use the audit's `1.953e-3`.
- `REPORT:6`, `:119`: change "SFU-free" to "trig-free".
- `REPORT:144`: change "confirming" to "consistent with (untested)".
- `REPORT:18`: separate the locked V1 grade from the post-hoc V2 numbers.
- Add a limitations section and an Amendment 1 status line.
- Internal references in `su2_holonomy_scan_sm86.cu:4,1456,1458` (`Track S114`, `PREREG-S114`, `S110 #1 Winner`, `S110_S111_SURGICAL_INTEGRATION.md`). Editing them changes `cu_sha256` and breaks the `ptxas`/`v2`/`h14bc` binding. Either publish the file as an unedited archive and disclose that, or ship a cleaned copy separately.
- `REPORT:121`: the local `hf-releases/...` path is internal.
- Receipts expose a host fingerprint (`profile_id`, `os_release`). Low sensitivity.
- File modes: results and receipts are `0600`, everything else is `0644`. Normalize to `0644` before staging.
- `REPORT:161` cites `aletheia audit-check --strict-ancestors --safety-scan` and `mutate --guards` (verified in companion `publish/aletheia-fix-lean-gates-v2` / `aletheia-fast-mutate`; base local CLI installs didn't expose those flags to this verifier without that `PYTHONPATH`).

## Verification Runs Executed

All runs used `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`. No GPU code ran and no files were modified.
- **`--check`:** `python3 -I -B s114_holosphere_audit.py --check` and `-I -O -B` both PASS, exit `0`, `cert_sha256 356c2979...`.
- **`--standalone --json`:** byte-identical across `-I -B`, `-I -O -B` and `-I -B -W error`. Output SHA `e2cd0960...` equals the stored certificate file.
- **Missing certificate:** `--check nonexistent.json` gives `AUDIT_FAIL [MISSING_JSON]`, exit `1`.
- **R5 tests:** ran the `6` read-only non-temp tests directly (live certificate, three grading-boundary tests, paired stats, timestamp/number guards) — pass in all `3` `-I` modes. The remaining `6` call `tempfile.mkdtemp` / `--write` (not invoked here under strict read-only prompt constraint).
- **`aletheia` audit check:** local v11 source `audit-check track-s114-silisphere-fused-kernel-transformer --strict-unseeded`: `PASS` (`18` files, `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `0` unseeded RNG). (`--strict-ancestors` / `--safety-scan` belong to sibling `publish/aletheia-fix-lean-gates-v2`, checked separately by Verifier 1.)
- **In-memory probes:** confirmed forged re-hashed receipt acceptance, `NaN` in `_canonical_bytes`, `int()` truncation of `0.9`/`False`, and `_resolve_prereg_path` returning `None` on unknown directory; verified `27` unique `ptxas` kernel symbols.
- **Hashes and timestamps:** verified `PREREG` `5fa927a0...`, Amendment 1 `b661b543...`, `.cu` `15f9b3a2...`, H14a `cu_sha256` `8c9c40ff...`, `0` `/home/`/`CRLF`/email leaks in `track-s114-silisphere-fused-kernel-transformer/`.
