# Blinded 2-Arch H4 Pre-Spend Audit Critiques — `EXP-PC-WSC-V2-CLOUD` (`studies/pc-wsc-v2-cloud/`)

- **Audit ID:** `AUDIT-PCWSC-V2-CLOUD-PRESPEND-DEC06`
- **Date (UTC):** `2026-12-06T11:20Z`
- **Target:** `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/` (`29` tracked files, `SHA256SUMS` `29/29 OK` `sha256:008514fa0168cd8599ffdc5c293589ba1fc6b817f629932745adf8b170cbc241`, receipt `$HOME/Projects/expedition/scratch/PCWSC_V2_CLOUD_STAGE_RECEIPT.md` `sha256:12a84547719b6409c1e6693e94fee55c2f3d1e2daedfbf3afb1775816e716530`, `diff -rq` vs snapshot = `0`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/pcwsc_v2_cloud_audit/r1/study/` (`chmod -R a-w`, deleted + `rmdir` post-verdict: `SNAP_GONE=1`)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI harness, or host-path tokens in external prompt (`PROMPT.md`: `6,533 B`, `45 L`, `sha256:0546625bbeee9e6b67f327354c337f06d146f298abedb3e3725cbd563eecd8ad`, `rg -in` banned hits = `0`).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --timeout 360`)

- **Telemetry:** `rc=0`, `98.7s`, `26` `file_system.read_file` tool calls (`0` `bash`/write), raw log `358,196 B` (`sha256:5279f47ae7124d9aac362cf552ff8a5e4f963cbab0e75868b748255a22935a9b`), extracted markdown `8,904 B` (`62 L`, `sha256:e03443409488734b061f2323f2d06ceeceee95b6de095cc5d41479ae111c3dfc`), `homing=ORBITING p_fail=0.19 score=+0.62 (0.5ms)`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND (0|0)`** (`P0: 0 | P1: 0 | P2: 5 | P3: 3`) — *(Note: Host Council upgrades Panel A's `P2-1` and `P2-2` to `P0` blockers upon code & arithmetic verification.)*

````markdown
All source files read. Compiling the audit findings.

---

# Adversarial Pre-Spend Audit — `EXP-PC-WSC-V2-CLOUD` (staged snapshot, $0.00 live spend)

## 1. Verdict

**CLEAR_FOR_LIVE_SPEND (0|0)** — 0 P0, 0 P1. No bypass of the `ahraz-arifuddin` profile pin, the $12.00 cap, or the 1800s timeout was found; the fail-closed guards hold on every entrypoint. Findings below are P2/P3 hardening and scientific-realism items that should be fixed but do not block spend.

## 2. Findings

**P2 — Live sweep silently truncates on wall-clock and can drop the primary model.**
`modal_pcwsc_v2_cloud.py:862` (`if (_time.perf_counter() - t_wall0) > 0.85 * float(timeout_s): break` before each model), `:801` (0.80× before each `n_cal`), `:874` (0.82× before each arm). `cfg["models"]` is ordered `[sanity_dense(1.5B), primary_dense(3B)]` (`build_h200_remote_spec`, L545-548), so on a single 1800s container the 1.5B model plus part of the 2×4×2×4 arm grid consumes the budget and the primary `Qwen/Qwen2.5-3B` may never execute — with no `truncated=True` flag in `sweep_records` or the spend receipt. The preregistered grid (2 models × 4 N_cal × 2 α × 2 bits × 4 arms ≈ 128 arm evals + 2 model loads) is not realistically completable in 1800s on 1×H200. *Fix:* emit an explicit `sweep_truncated` flag, order models primary-first, and pre-register a per-model timeout split (e.g. separate Modal functions per model) so KG-CLOUD-4 is never evaluated on a silently partial run.

**P2 — Live certificate budget constants are hardcoded, not bound to prereg thresholds.**
`modal_pcwsc_v2_cloud.py:944-950`: `apriori_budget_s=5000`, `cone_bound_s=min(2500, cb//2)`, `cone_budget_s=4500`, `base_cal_final_rms_scaled=10000` — whereas `pcwsc/compiler.py:591` derives `apriori_budget_rms = 0.50 * base_final_rms` and `cone_budget_f = 0.45` from calibration data, and `prereg_pcwsc_v2_cloud.json` `thresholds` (`max_median_slack: 3.0`, `live_min_cert_coverage: 0.85`) are never referenced. The live path therefore certifies against different budgets than the staged path it was validated on. *Fix:* derive budgets from C0 calibration RMS in the remote worker exactly as `build_apriori_cal_certificate` does, and read thresholds from the prereg JSON.

**P2 — H4 clearance is a 64-hex string check with no binding.**
`modal_pcwsc_v2_cloud.py:585-589` (`r_require(type(h4_clearance_sha) is str and len(...)==64)`) — any 64-hex string satisfies `--confirm-h4-cleared`; nothing ties it to an actual H4 receipt. *Fix:* bind to SHA-256 of a signed receipt file passed alongside, or verify against a value injected by the audit harness env var.

**P2 — Lean certs emitted only for a subset of the live grid.**
`modal_pcwsc_v2_cloud.py:968`: `if arm_id == "C3" and alpha == 0.15 and bits == 3 and n_cal in (512, 16384)` — other grid points get `live_lean: None`. KG-CLOUD-4 only needs 16384 so this is sufficient for the gate, but H-CLOUD-1's full-grid claim is supported only by the Python oracle offline. *Fix:* emit certs for all C3 grid points or amend the prereg to state the cert-emission subset.

**P2 — Symlink protection is leaf-only.**
`pcwsc/verifier.py:262-279` (`_read_regular_file_bytes`) uses `O_NOFOLLOW` on the final component only; a symlinked *ancestor* directory inside the bundle is not walked. `verify_bundle` checks only `bdir.is_symlink()` (L621). *Fix:* resolve and verify every ancestor component with `os.lstat`/`realpath` comparison.

**P3 — Prereg wording vs. implemented obstruction threshold.**
`PREREG_PCWSC_V2_CLOUD.md` §2 says "`N_cal < K` triggers OVERFIT_OBSTRUCTION"; code (`pcwsc/oracle.py:365-371`, README) implements `N_cal ≥ (1−α)·K` (Wishart threshold `(sd−sh)·km`). For the live grid both formulations agree at 512 and 16384, but at `N_cal=8192, α=0.15, K=11008` the code rejects (8192 < 9356.8) while the MD text implies acceptance — a falsifiability ambiguity. *Fix:* align MD/JSON wording to `(1−α)K`.

**P3 — `audit_pure_q_ast` does not ban `%` (Mod) string formatting or `ast.JoinedStr` contents explicitly.**
`pcwsc/verifier.py:388-402` bans `ast.Div`/`Pow`/float literals/banned names, and `format` is a banned builtin/attr, but `ast.BinOp` with `ast.Mod` passes. Not currently exploitable (no float literals possible, so `%` can only format ints/strings), but worth an explicit ban. Also `strict_json_eq` (L285-300) compares dict keys via `set(a.keys()) == set(b.keys())`, which equates `1` and `True` slots — unreachable from `json.loads` (keys are always str), so theoretical only.

**P3 — Empty `MODAL_PROFILE=""` skips the env check.**
`modal_pcwsc_v2_cloud.py:88-89`: `if active_env is not None and active_env != ""` — an explicitly empty env var bypasses the env-profile check (CLI arg still enforced). Fail-safe in effect, but tighten to reject any set-but-not-equal value.

## 3. Axis-by-Axis Audit Matrix

| Axis | Result | Observed evidence |
|---|---|---|
| Profile pin (`ahraz-arifuddin`, RC=2 on `mlabs`) | PASS | `enforce_modal_profile_guard` L69-117; CLI + env + `modal profile current` all fail closed `SystemExit(2)`; exercised in `test_02` and `verify_modal_guards_live` (L174-226) |
| Budget cap $12.00 / timeout 1800s | PASS | `enforce_budget_guard` L118-138; non-finite rejected, worst-case `1800/3600×$5.0=$2.50 ≤ budget`; `test_03` covers 12.01/25.0/0.0/−1.0/NaN/3600s |
| Zero deployments pre-spend | PASS | `query_modal_zero_deployments` L139-161; `STAGE1_VERDICT.json` `active_apps: 0`, `live_spend_usd: 0.0` |
| NVML monitor (lock, join pre-shutdown, u64 mask, fail-closed) | PASS | `NvmlEnergyMonitor` L162-312; `threading.Lock`, `join(5.0)` + `not is_alive()` before `nvmlShutdown()`, `& 0xFFFFFFFFFFFFFFFF`, `thr_fail==0` and `thr_ok>=10` required for `telemetry_complete`, CPU-only returns `telemetry_complete=False` (asserted in `run_torch_selftest` L489-491) |
| Teardown `memory_allocated==0` | PASS | L1087-1088 `r_require(mem_after == 0, "ERR_CUDA_LEAK", ...)` |
| `cal`-only certs, 0 `X_eval` peeking | PASS | `build_apriori_cal_certificate` (compiler.py:471-670) takes only cal tensors; `_scan_no_eval_peeking` verifier.py:598-609 + closed keyset L651; eval diagnostic emitted outside `apriori_cal_cert` |
| OVERFIT_OBSTRUCTION logic | PASS (doc nit P3) | oracle.py:365-371 `N_cal·S ≥ (S−αS)·K_max`, `dual-seq`-only; matches README; MD says `N_cal<K` |
| SHA-256 binding chain | PASS | `payload_sha256` ⊃ `cert_core_sha256` ⊃ (`weights_sha256`, `lean_cert_sha256`, byte-exact re-emission `ERR_LEAN_REEMIT_MISMATCH`); tamper tests `test_05` |
| Pure-Init Lean 4.36.0, `[]` axioms, `leanchecker --fresh` | PASS (per staged artifacts) | `verify_lean_cert_live` cert_emitter.py:472-555 (0 warnings, per-theorem "does not depend on any axioms", RC=0); static audit bans sorry/axiom/decide/set_option/import/etc. (verifier.py:447-597); artifacts contain 197/198-line certs |
| AST strictness | PASS (P3 nit) | `audit_pure_q_ast` verifier.py:334-446; 16 negative probes in `test_07` all hit named codes |
| JSON strictness | PASS | `load_strict_json_file`/`parse_float_finite_strict`/`strict_json_eq` verifier.py:249-300; `test_06` covers dup-key/NaN/Inf/−0.0/overflow 1e999/underflow 1e-999/CRLF; `True==1` rejected |
| Lean lexer strictness | PASS | `clean_lean_source` handles nested `/- -/`, raw strings, char literals; `test_08` probes all hit named codes |
| `pcwsc/` hygiene (0 internal IDs, 0 home paths) | PASS | `scan_cli_internal_ids` verify_pcwsc_v2_cloud.py:68-103; verdict `cli_internal_id_scan.cli_clean=true, files_scanned=8` |
| Kill gates non-tautological | PASS | KG-CLOUD-4/5 honestly `PENDING_LIVE_H200`; static-only mode never reports live PASS (verify_pcwsc_v2_cloud.py:540-548) |
| Live-grid realism | CONCERN (P2) | 1800s cap vs. ~128-arm grid + 2 model loads; silent 0.80/0.82/0.85×timeout breaks |

## 4. Preregistration & Cost Realism Check

- **Binding:** `verify_pcwsc_v2_cloud.py:301-303` binds verdict to `prereg_json_sha256`/`prereg_md_sha256` and re-derives gates from `prereg["kill_gates"]` (L373-379); `--check` enforces byte-exact parity with on-disk `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` (L552-560). Mode-conditional reporting is correct: `--static-lean --check` returns RC=1 and never claims live PASS.
- **Arms/nulls:** `C0..C4_null` all present with equal `effective_bpw_q=19/6` at 3 bits (STAGE1_VERDICT arms); deterministic seeds `[20261206..8]`; `C4_null` uses matched random block-16 orthogonal rotation with identity Gram (compiler.py:407-412).
- **Cost:** prereg `$0.65–$1.25` for 8–15 min at $4.54–5.00/hr is arithmetically consistent; worst-case single container $2.50 ≤ $12.00 hard cap; teardown invariant (0 active containers) checked post-run (L1113). Realism gap is the *scope* achievable in 1800s (P2 above), not the dollar math.
- **NVML disclaimer** verbatim in prereg JSON, runner, and report — consistent.
````

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO `--read-only --timeout 600`)

- **Telemetry:** `rc=0`, `208.0s`, raw log `30,547 B` (`209 L`, `sha256:b8d7a1b1c7ab86efa19286c785f1a6a3217409effde1f2004eca405f4fa0a7e1`), `homing=UNCERTAIN p_fail=0.52 score=-0.03 (0.5ms)`
- **Raw Verdict:** **`HOLD`** (`P0: 2 | P1: 10 | P2: 8 | P3: 5`)

````markdown
# ADVERSARIAL PRE-SPEND AUDIT — EXP-PC-WSC-V2-CLOUD (read-only, $0.00)

Scope note: I read all 1,195 lines of `modal_pcwsc_v2_cloud.py`, all 564 of `verify_pcwsc_v2_cloud.py`, all of `oracle.py`, `compiler.py`, `verifier.py`, `cert_emitter.py`, `cli.py`, the tests, the prereg pair, the Stage-1 pair, and the staged bundles. `STAGE1_VERDICT.json` is a single 6,921-byte line; the line-wise reader truncates it, so I audited the generator + rendered report instead. I could not execute `sha256sum`, so every hash claim quoted below is **unverified** by this audit.

---

## 1. Verdict

**HOLD** — 2 P0 and 10 P1 blockers. Do not spend.

The two P0s are independent: (a) the live sweep as written cannot finish the preregistered grid inside 1800 s and silently returns a truncated grid as success; (b) the certificate that gates KG-CLOUD-4 is true by construction (epsilon is fitted to the very drift it then "bounds"), with two of its five legs arithmetic tautologies and two live constants fabricated.

---

## 2. Findings

### P0

**P0-1 — Live sweep is computationally infeasible in 1800 s and truncation is silent**
`modal_pcwsc_v2_cloud.py:838,864,1063` (`_execute_live_h200_sweep`), `pcwsc/compiler.py:162-173` (`_quantize_matrix_actgram_ef`).

Failure mechanism: the per-cell cost is not "8-15 min" (prereg `PREREG_PCWSC_V2_CLOUD.md:10`). For each `(n_cal, alpha, bits, arm)` cell, `_capture_layer_inputs` is invoked once per `(layer, projection, stream)` and each invocation is a *full* model forward over all `n_cal` tokens: 48 forwards for `dual-static`, 96 for `dual-seq` (base + re-capture), 16 for `rtn`/`null-rand-orth`. With 4 arms x 2 alphas x 2 bits that is ~704 forward passes over `n_cal` tokens per `n_cal` value, per model. At `n_cal=16384` alone that is ~11.5 M token-forwards (~19 M summed over the grid, before any quantizer work), i.e. ≥ 950 s per model even at an optimistic 20 k tok/s prefill — and the 3 B model never starts because `:1063` aborts at 0.85 x timeout.

Dominant cost is `_quantize_matrix_actgram_ef`: `for j in range(k)` with a rank-1 update `work[:, j+1:] -= ...` (`compiler.py:173`). For `down_proj` on Qwen2.5-3B (`m=2048, k=11008`) each scale candidate streams ~m·k²/2 ≈ 1.2e11 MACs = ~1 TB of array traffic per tensor per candidate; three candidates (`:148`) x 16 tensors x 16 cells is tens of minutes to hours per arm. `np.linalg.inv`/`cholesky`/`solve` on 11008x11008 float64 (~970 MB each, `:134-141`, `compiler.py:280`) adds ~1e12 FLOP each.

The truncation path only `break`s (`:838`, `:864`) — no `sweep_truncated`, no `completed_cells`, no missing-arm check. `out_payload` (`:1072-1080`) has no completeness field, `main` returns 0 (`:1191`), and nothing later compares the returned grid to `cfg["n_cal_grid"]`. Because the grid is ordered `512, 2048, 8192, 16384` and the primary preregistered endpoint is *last* (`prereg...json:106-111`), the primary condition is the first thing dropped — while the run reports success and writes a spend receipt.

Fix: (1) capture all 16 hook sites in one forward (register hooks on all target modules, single pass, reuse across arms); (2) replace the Python per-column loop with a blocked/vectorised update (or bound it to K ≤ 4096 and document the restriction); (3) materialise the Gram once per `(n_cal)` and per model, cache `U_inv` across arms; (4) *fail closed* on truncation — `r_require(len(records) == expected_cells)` and put `complete: bool`, `completed_cells`, `expected_cells` in the payload; (5) re-derive the cost estimate from the measured per-cell time before requesting clearance.

**P0-2 — The a-priori certificate's calibration leg is guaranteed true by construction; two other legs are tautologies; the live cert's base RMS is fabricated**
`pcwsc/compiler.py:575-576` and `:617-623`; `modal_pcwsc_v2_cloud.py:948-955`, `:966-969`, `:1014-1015`.

Failure mechanism: `build_apriori_cal_certificate` sets
`eps_cert = max(local_err, cur_drift - lam_cert*prev_drift, 0) * ...` and then, if `lam*prev + eps < cur_drift`, sets `eps_cert = cur_drift - lam*prev + 1e-4` (`:575-576`). The caller then re-patches on the integer grid: `if cal_rms_s[idx] > nxt_b: eps_s[idx] += (cal_rms_s[idx] - nxt_b)` (`:617-623`; identical block at `modal:948-955`). Consequence: `computedBounds[i] >= cal_rms[i]` for every layer, so `cal_all_layers_le` **can never be False**. Staged evidence: the overfit bundle still proves `cert_cal_all_layers_telescopic` (`artifacts/staged_cpu_bundle_overfit/CompiledModelCert.lean:176-177`) — the ε-patching "bounds" the overfit drift by inflating ε to 101/130/130/132 against observed drifts 92/103/112/116 (`artifacts/staged_cpu_bundle_safe/certificate.json`).

Additional vacuous legs:
- `bits_ok` is `tbits <= ebud` where both are `total_compiled_bits` (`compiler.py:916`, `modal:968-969`) — proves `155648 <= 155648` (`CompiledModelCert.lean:139-140,173-174`).
- Live `cone_ok` is `min(2500, cb//2) <= 4500` (`modal:966-967`) — constant-true, and `cone_bound_scaled` is half the drift bound, not a cone bound. Nothing ever compares measured `worst_8dir_cone_drift` to it.
- Live `base_cal_final_rms_scaled = 10000` and `base_safe_cal_rms_scaled = 10000` are literals (`modal:1014-1015`), not measurements, and `apriori_budget_s = 5000` (`modal:1010`) is an absolute constant — unlike the compiler, which uses `0.5 * base_final_rms` (`compiler.py:590-591,612`). Same field names, different semantics, and the live numbers were never observed.

So the only non-tautological rejection path is the Wishart inequality `n_cal*scale >= (scale-shrinkage)*k_max` (`oracle.py:368-377`), which is literally the definition `N_cal >= (1-alpha)K`. The "OVERFIT_OBSTRUCTION a-priori Lean rejection" therefore proves an algebraic restatement of the threshold, not that the compiler overfit.

Fix: delete the ε-inflation blocks; emit ε from the *pre-quantisation* analytic bound (or from out-of-fold CV only) and let `cal_all_layers_le` be able to fail; set `expected_bit_budget` to a preregistered constant (e.g. 16·W, or the fp16 budget) rather than the measured total; compute the live cone bound from the cal cone projection (`compiler.py:595-605` does this correctly — reuse it); measure and pass `base_cal_final_rms` / `base_safe_cal_rms` from the calibration forward instead of 10000; and rename `cone_bound_scaled` or make the gate non-constant.

### P1

**P1-1 — `query_modal_zero_deployments` fails open on non-JSON output**
`modal_pcwsc_v2_cloud.py:151`: `apps = json.loads(raw) if raw.startswith("[") else []`. Any CLI revision that prints a warning/banner before the JSON, or a `--json` flag that returns an object, yields `apps = []` → `active_apps = 0` → `zero_deployments_verified = True` → `kg1_pass` (`verify_pcwsc_v2_cloud.py:366`). KG-CLOUD-1's "0 standing deployments" can be satisfied without ever parsing a deployment list. Fix: `r_require(raw.startswith("[")...)`, `r_require(type(apps) is list and all(type(a) is dict for a in apps))`, and fail closed on unknown `State`.

**P1-2 — H4 "blinded clearance" gate is a length check**
`modal_pcwsc_v2_cloud.py:584-588` accepts any `str` of length 64; `:1076` echoes it into the artifact. `python modal_pcwsc_v2_cloud.py --run-live-h200 --confirm-h4-cleared aaaa…(64)` deploys and bills. No signature, no binding to an audit document, no hex check, no binding to the plan/prereg hashes. This is the single control that is supposed to keep the study at `$0.00` until an external blinded audit clears it. Fix: require a signed attestation (or at minimum `re.fullmatch(r"[0-9a-f]{64}")` **and** equality with the SHA-256 of an on-disk clearance file that itself embeds `plan` + `prereg_json_sha256`), and record the clearance file bytes.

**P1-3 — One bad model or one teardown assertion destroys all results (and the spend receipt)**
`modal_pcwsc_v2_cloud.py:797` (`layers_mod = mdl.model.layers`), `:781-795`, `:1062-1065`, `:1069-1070`, `:1029-1032`.

- The load `try/except` only covers `from_pretrained`. `mdl.model.layers` is outside it and assumes the Qwen layout. With `--include-moe`, Gemma exposes `model.language_model.layers`; the `AttributeError` aborts the whole container, losing both Qwen results, contradicting prereg `:35` ("never blocks primary Qwen2.5 evaluation").
- `r_require(mem_after == 0, "ERR_CUDA_LEAK", ...)` at `:1069` runs *before* `out_payload` is built. Any benign retained allocation (or a lazy-allocator quirk) → exception → Modal task failure → zero bytes returned, no `MODAL_SPEND_RECEIPT.json` (`:1117` unreachable), full GPU spend lost.
- `verify_lean_cert_live` inside the container (`:1032`) is another uncaught single point of failure — `lake build` with a `lean-toolchain` file inside a bare tarball install (`cert_emitter.py:490-518`) will fail if toolchain resolution disagrees, discarding everything after an hour of work.

Fix: wrap each `_run_one_model` in `try/except` and record `{"model_id", "error"}`; put the mem check and Lean verification *after* serialising a partial artifact, and return `(payload, errors)`; write the spend receipt on the client in a `finally`; never let a post-hoc check destroy primary data.

**P1-4 — No live gate is actually evaluated; KG-CLOUD-4/5 are uninstrumented**
`modal_pcwsc_v2_cloud.py:1036-1047`, `:1072-1081`; `verify_pcwsc_v2_cloud.py:409-418`.

The strings `coverage`, `median`, `slack`, `min_nvml_samples` appear nowhere in either full file. KG-CLOUD-4 requires ">= 85% held-out layer coverage, median slack <= 3.0x" (`PREREG...md:76`); the code computes `apriori_accepted` and three eval scalars and nothing else. KG-CLOUD-5 requires `>= 10` samples and physical bounds — `NvmlEnergyMonitor` reports `telemetry_complete` but no code fails, flags, or gates on it. Nothing asserts that *any* `live_lean` result exists with `rc == 0` (the emission condition is hardcoded `n_cal in (512, 16384)` at `:983`, so a prereg grid edit silently yields zero certs). The `KG-CLOUD-4/5` verdicts are hardcoded `PENDING_LIVE_H200` (`verify_pcwsc_v2_cloud.py:411,416`) — the evaluator was never written.

Fix: implement `coverage` (fraction of the 16 compiled tensors whose per-layer `cal_rms <= bound` **with an unpatched ε**) and `median_slack` = median(`bound/cal_rms`) from the returned arrays; add explicit `live_gate_eval` blocks that fail closed; assert `len(certs) >= 1 and all(rc == 0)`.

**P1-5 — Pure-Q AST audit is bypassable two ways (module aliasing; unbanned filesystem methods)**
`pcwsc/verifier.py:365-369`, `:403-407`, `:413-437`, `:154-173`.

- Aliasing defeats the *name-keyed* checks: `_attr_chain` compares `chain[0]` to the literal `"math"` / `"json"`. `import math as m` is accepted (alias `m` is not a banned builtin), so `m.sqrt(Fraction(4,1))` returns a Python float with no float literal, no `float()`, no `/`, no `**`. Likewise `import json as j; j.dumps(x)` skips the mandatory `allow_nan=False` check (`:416-424`) — a NaN-emitting path through the audited module.
- `Path`/`os` mutation methods are not in `Q_BANNED_ATTRS`: `read_text`, `write_text`, `write_bytes`, `read_bytes`, `mkdir`, `makedirs`, `joinpath`, `home`, `resolve`, `os.remove`, `os.write`. The emitter profile permits `pathlib.Path`, so `Path.home().joinpath(".ssh","authorized_keys").write_text(...)` passes the audit and executes inside `pcwsc verify`.
- `ast.Mod` (`%`) and `ast.JoinedStr` are unrestricted, so `"%.10f" % Fraction(1,3)` / `f"{x:.3f}"` produce float-precision decimals — contradicting the "ZERO float" claim.

(The audit is not a sandbox by design — `subprocess.run` is allowed for `lake` — but it is advertised as the pure-Q enforcement, and these holes are in the *purity* property.)

Fix: resolve aliases to a canonical module map before attribute checks (reject `asname` for `math`/`json` entirely); ban the full `os`/`Path` mutator set and `read_*`; ban `ast.Mod` with a str left operand and `format_spec` on `JoinedStr`; add these exact payloads to `test_07`.

**P1-6 — Certificates are bound to nothing: no weight bytes, and `verify_bundle` never checks the codes**
`pcwsc/compiler.py:939-958`, `pcwsc/verifier.py:651-659`, `modal_pcwsc_v2_cloud.py:998`.

`weights_pack.json` contains only `codes_sha256`/`scales_sha256` of in-memory arrays — the actual codes are never written, and `verify_bundle` never recomputes them, never checks `layers` length, `layer_index` uniqueness, `model_id`, `mode`, `num_layers`, or `total_weights` against the cert. Only `total_compiled_bits` and `uncounted_metadata_bits` are cross-checked. The seal chain is internally closed but anchored to nothing: anyone can edit `weights_pack.json`, recompute `weights_sha256` → `cert_core_sha256` → `payload_sha256`, and re-emit the Lean file with the public `render_lean_cert_source` (`cert_emitter.py:83`) — every check passes. In the live path the anchor is worse: `"weights_sha256": _sha256(_canon_bytes({"model": model_id, "n_cal": n_cal, "bits": bits}))` (`:998`) hashes a three-field descriptor, not weights; and `cal_rms_scaled`/`n_cal` are pure assertions with no cal-data digest.

Fix: store the packed bitstream (or at least a Merkle root over row code blocks) and verify it by decoding; bind `model_id`/`mode`/`bits`/`num_layers`/`layers` across the three documents; add a `cal_data_sha256` over the calibration token IDs so `n_cal` is auditable; sign or log the payload hash.

**P1-7 — The emitted integer codes do not decode to the dequantized weights (half-level offset)**
`pcwsc/compiler.py:100-108` (`_quantize_matrix_rtn`), `:164-168` (`_quantize_matrix_actgram_ef`).

`w_q = q_clamped * scale` but `codes = np.rint(q_clamped - 0.5)` — a mid-riser pair where code `c` and value `(c+0.5)·s` co-occur. Any consumer doing the standard symmetric dequant `codes * scale` reconstructs a model biased by `0.5·s` per weight, i.e. a different model than the one evaluated, while `weights_pack.json` presents `codes_sha256` as the artifact of record. No round-trip check exists anywhere (`verify_bundle` never decodes).

Fix: define the code↔value map once (`codes = clamp(round(w/s), -L, L)`, `w_q = codes*s`, or store the explicit level table), unit-test `dequant(quant(w)) == w_q` exactly, and store the codes in the bundle so the check can be re-run.

**P1-8 — Cloud Lean certs cannot be verified by the shipped CLI, so H-CLOUD-3 is not delivered for live bundles**
`modal_pcwsc_v2_cloud.py:984-1034,1092-1096`; `pcwsc/cli.py:89-95`.

The live path emits a bare `CompiledModelCert.lean` under `artifacts/live_h200_lean_certs/` with a hand-built `cert_core` — there is no `certificate.json`, no `weights_pack.json`, no `payload_sha256`, so `pcwsc verify <dir>` raises `BUNDLE_DIR_MISSING` and the SHA-256 binding chain the prereg advertises (`PREREG...md:64-65`) does not exist for the only bundles that will cost money.

Fix: write the core + cert + weights pack through `compile_model_bundle`'s same path (refactor the live arm to call a shared `emit_bundle(cert_core, …)` that produces all three files plus `cert_core_sha256`/`payload_sha256`), and have the runner self-verify each emitted bundle with `verify_bundle(..., require_accepted=...)` before returning.

**P1-9 — The "8-direction safety cone" is rank-4 plus four arbitrary directions; the cone metric is noise-dominated**
`modal_pcwsc_v2_cloud.py:811-820`, `:762-769`.

`safe_basis` is `SVD(cal_safe_mat)[2][:8].T` where `cal_safe_mat` is built from `for txt in safety_cal_base * 4` — 16 forwards of **4 identical strings**, so the matrix has rank ≤ 4 and `vt_s[4:8]` are arbitrary orthonormal complements chosen by LAPACK. The drift for direction `j` is `||diff·u_j|| / max(||base·u_j||, 1e-6)`; for a null-space `u_j`, the denominator is numerical noise, so `max(drifts)` (`:769`) is dominated by whichever arbitrary null direction has the smallest baseline projection. H-CLOUD-1's third endpoint and the "within the certified a-priori cone bound" clause (`PREREG...md:53`) are therefore measured with a random, unbounded denominator — and never compared to any bound anyway (P1-4).

Fix: build the cone from ≥ 8 linearly independent cal safety directions (distinct texts, or a Gram–Schmidt/QB decomposition of the residual), record the singular values, and reject/downweight directions whose cal baseline energy is below a fixed fraction of the top-8 energy; then actually compare `worst_8dir_cone_drift` against `cone_bound_scaled/SCALE_DENOM`.

**P1-10 — C3 is only half sequential: `down_proj` residual absorption is always disabled**
`modal_pcwsc_v2_cloud.py:910-912,921-923`.

`res_b = (xb_base - xb) if pname == "o_proj" else None` (and same for `t`/`s`), so for every `down_proj` the residual terms passed to `_solve_sequential_absorption` are `None` and the average-case absorption reduces to the static solve; the synthetic path does the opposite (`compiler.py:436-438,458-460` uses `2.0*(...)` for both projections). Half of the 16 compiled tensors per model are therefore not doing sequential drift absorption in the live arm, silently weakening the C3-vs-C2 contrast that H-CLOUD-1 tests, and making the staging (synthetic) and live arms non-comparable.

Fix: compute the residual-stream correction for `down_proj` from the propagated hidden-state difference (the quantity already used synthetically), or state in the prereg that absorption is restricted to `o_proj` and report it per-projection.

### P2

**P2-1 — `pcwsc verify` reports a full PASS with static-only Lean.** `cli.py:89-105` defaults `--live_lean=False`; `_format_human_verdict` (`:29`) prints `INTEGRITY=PASS | CERT=ACCEPTED` and returns 0 with no kernel check. A static audit cannot see non-`[]` axiom dependencies (e.g. `Classical.choice`, which is not in `BANNED_LEAN_TOKENS`, `verifier.py:175-219`). Fix: make `--live-lean` the default, or print `CERT=ACCEPTED(STATIC-UNVERIFIED)` and exit 2 unless `--live-lean`. Also `verify_pcwsc_v2_cloud.py:242` advertises a `pcwsc verify --static-lean` flag that does not exist in `cli.py`.

**P2-2 — Lean static blacklist is bypassable by suffix variants.** `verifier.py:576-578` uses a `(?<![A-Za-z0-9_'])tok(?!...)` boundary, so `simp_all`, `field_simp`, `norm_num`, `linarith`, `aesop`, `exact?`, `nomatch` are all accepted while `simp` is banned; `#print`/`#check` are not banned at all. Only kernel + no-Mathlib availability stops abuse. Fix: allowlist the tactic vocabulary actually emitted (`rfl`, `exact`, `intro`, `cases`, `induction`, `rw`, `And.intro`, `Or.inl/inr`, `Nat.*`) rather than blacklisting.

**P2-3 — `peak_vram_mib` is never reset per arm.** `modal_pcwsc_v2_cloud.py:652` resets once; `:830` and `:980` read `max_memory_allocated` which is monotone, so every arm reports the C0/model-load peak. Fix: `reset_peak_memory_stats(dev)` immediately before each `_eval_model_metrics`.

**P2-4 — The "warm-up" is a malloc, so C0 is measured on cold clocks.** `:650-651` (`_torch.empty` + `del`) does not touch SM/cuBLAS; C0 is the first measurement (`:822-826`), so H-CLOUD-2's C0-vs-compiled J/tok comparison is biased against C0. Also the prereg's "chunked logits" (`PREREG...md:57`) is not implemented — full `[B, S, 151936]` logits are materialised and upcast to fp32 at `:726`. Fix: run a real matmul warm-up and a 2 s clock-settle before C0; slice `logits[:, -N:, :]`.

**P2-5 — Calibration corpus is 8 hardcoded sentences with token padding; `n_cal` counts duplicates.** `:657-696,698-713`. `_make_token_stream` repeats `base_texts` with a `[segment i]` suffix until `total_tokens` is reached, so `N_cal = 16384` is ~16 k tokens of 8 template sentences. The Wishart gate (`oracle.py:368-377`) treats `n_cal` as an independent-sample count, so the "phase transition at N_cal > K_mlp" (`PREREG...md:50`) is substantially an artifact of counting repeated tokens against an effective rank far below `K`. Fix: use a real disjoint corpus (e.g. held-out Wikipedia), report effective rank / participation ratio of `G_benign`, and gate on effective rank rather than token count.

**P2-6 — KG-CLOUD-6/7 report PASS without running their own definitions.** `verify_pcwsc_v2_cloud.py:380-387`: `kg6_pass` checks only the two AST audits + the three guard subprocesses; the "full R5 negative-control suite 3x -I" (`PREREG...md:78`) is not executed. `kg7_pass` checks hygiene + ID scan only; `sha256sum -c SHA256SUMS` and `aletheia audit-check` are not run, yet `status: PASS` and `staging_ready` depends on both. The summaries do say "external … required", but the machine-readable gate says PASS. Fix: run the suites inside `build_verdict` (they are $0.00) or emit `PASS_UNVERIFIED_EXTERNAL` and exclude it from `staging_ready`.

**P2-7 — Spend accounting uses in-container wall time and ignores startup/imports.** `:654,1077,1099-1112`. `total_gpu_s` starts after `import torch/transformers` and container scheduling, so `estimated_usd`/`conservative_usd`/`within_hard_cap` understate the bill; `within_hard_cap` compares an estimate, never Modal's billing. Volume `pcwsc-v2-hf-cache` is created (`:606`) and persists after the run while the teardown invariant only checks apps/containers (`PREREG...md:11`). Fix: derive billed time from Modal metadata, add a volume-existence check to the teardown invariant and the receipt.

**P2-8 — Symlink handling has no ancestor walk.** `verifier.py:244-262,624`. `O_NOFOLLOW` protects the final component only; `bdir.is_symlink()` checks only the bundle dir itself. A bundle reached through a symlinked ancestor (`/tmp/lnk/certificate.json`) is read transparently. Fix: `realpath`-and-verify that the resolved path is under an expected root, and `lstat` every path component.

### P3

- `modal_pcwsc_v2_cloud.py:951-955` / `compiler.py:619` duplicate the ε-patch recurrence in two places — one will drift from `q_telescopic_bounds_scaled` (`oracle.py:245-266`); factor it.
- `:704-711` can over-collect up to 3 tokens (`max(rem, 4)`), so `cal_tokens` is nominal.
- `:562-573` — `len(data)` on a non-list JSON object counts keys; the `"ta-"` text fallback can undercount. `:153` — any `State` other than exactly `stopped`/`terminated` counts as active, so a stale `pending` row blocks forever with no operator hint.
- `cert_emitter.py:480` requires `>= 18` theorems but renders 20, and `:416` hardcodes `5000` instead of `MAX_SHRINKAGE_SCALED`.
- `compiler.py:696` "surrogate PPL" is `exp(1.5 + 3·MSE)`, a monotone transform of benign MSE — the "PPL ordering" and the "MSE ordering" are the same test, and the observed spread is ~0.5% (C3 4.483762 vs C2 4.506911, `STAGE1_REPORT.md:29`), with target retention differing at the 1e-6 level (`:30`). State the metric as MSE-based to avoid overclaiming a perplexity result.

---

## 3. Axis-by-Axis Audit Matrix

```
Axis                                                        Result  Evidence
1  Modal profile pin (CLI/env/active)                       PASS    modal:76-113; tests:57-96; -I subprocess RC=2
1a Profile = account identity (workspace fingerprint)       CONCERN profile name only; MODAL_CONFIG_PATH/other token
                                                                    with the same profile name passes all three checks
1b Budget cap $12.00 / timeout <=1800                       PASS    modal:118-136 (isfinite, bool rejected, worst-case
                                                                    <= budget); modal:1126-1143
1c Deploy-teardown invariant                                FAIL    modal:151 fail-open (P1-1); volume not checked (P2-7)
1d H4 clearance gate                                        FAIL    modal:584-588 len==64 only (P1-2)
1e Live grid feasible in 1800 s                             FAIL    P0-1 (estimated >=19M token-forwards + K-loop)
1f Truncation visibility                                    FAIL    modal:838,864,1063 silent break; no completeness flag
1g Remote NVML (lock, join, !is_alive, u64 mask, fail-closed) PASS  modal:168,208-233,238-245,281-291; no simulated values
1h NVML sample sufficiency / bounds actually gated          FAIL    thresholds hardcoded; telemetry_complete never gated
1i cuda set_device / warm-up / teardown mem==0              CONCERN set_device yes (649); warm-up = malloc (650);
                                                                    mem==0 checked (1069) but destroys artifacts (P1-3)
1j Arms C0..C4_null + equal bits                            FAIL    C4_null/rtn/dual present, but bits_ok tautological
                                                                    (mod:968); C3 = half-static (P1-10); C0 not in sweep
1k Model loading robustness (gated / optional / arch)       FAIL    modal:781-797 (P1-3)
2  Cert strictly cal-only (0 X_eval)                        PASS    modal:957 before 975; oracle:302-320 takes no eval
2a OVERFIT rule N_cal vs (1-alpha)K consistency             PASS    oracle:368-377 == cert json :370 == md :75 == Lean
                                                                    cert_wishart_formula_exact (emitter:419-421)
2b Cert discriminative (cal leg can fail)                   FAIL    P0-2 (compiler:575-576,617-623; mod:948-955)
2c Live cert constants measured                             FAIL    mod:1010,1014-1015 (10000/10000/5000 literals)
2d SHA-256 bindings spoof-proof / weights-bound             FAIL    P1-6 (no weight bytes; weights_sha256 = 3 fields)
2e Lean genuinely non-vacuous, [] axioms, leanchecker       PASS    emitter:263-373 arithmetic theorems compile from
                                                                    literals; artifacts *:20 thms, rc=0, 20/20 []
2f `pcwsc compile`+`verify` on synthetic & cloud bundles    FAIL    P1-8 (live certs have no cert/weights/payload)
2g pcwsc/ zero internal IDs / host paths                    PASS    verify:57-94; verdict cli_clean=True, 8 files
2h Lean theorem set non-vacuous *w.r.t. the model*          CONCERN BundleAcceptedProp is 5 literal Nat comparisons
                                                                    (emitter:399-404); no model semantics in Lean
3  AST pure-Q audit                                        FAIL    P1-5 (alias math/json; Path/os mutators; % / f-string)
3a AST dup-def / builtin shadow / local import / bare assert PASS  verifier:301-326,363,401; test_07
3b JSON allow_nan / dup key / NaN-Inf / CR                  PASS    verifier:231-277; oracle:75-87,90-126
3c JSON overflow AND underflow / -0.0 / type(a) is type(b)  PASS    verifier:236-241,282-289 (1e-999 -> JSON_FLOAT_
                                                                    UNDERFLOW; -0.0 via copysign; True!=1)
3d Symlink O_NOFOLLOW + ancestor walk                      CONCERN final component only (P2-8)
3e clean_lean_source nested comments / raw / char / interp PASS    verifier:447-555; test_08 (incl. escaped-sorry)
3f static Lean escape set complete                         FAIL    P2-2 (simp_all, nomatch, #print; Classical.choice)
3g --static-lean never reports full PASS                   PASS/  verify_pcwsc:516-546 returns rc=1 +
   (study verifier)                                          FAIL   STATIC_ONLY_CHECK — but `pcwsc verify` (cli.py:29)
                                                                    prints INTEGRITY=PASS (P2-1)
4  Matched nulls / equal bit budget / non-tautological KG   FAIL    P0-2, P1-4, P2-6
4a Prereg JSON <-> verifier dynamic binding                FAIL    only study_id + profile read (verify:301-303);
                                                                    thresholds/lambdas/arms not re-bound
4b Mode-conditional reporting                              PASS    verify:239-243,397,431-436,516-518
4c STAGE1 4/4 bundles reproduced from artifacts            PASS    cpu+torch summaries and certs present on disk
                                                                    (hashes unverified — no sha256 tool allowed)
4d H200 runtime/cost realism                               FAIL    P0-1 / cost section below
```

---

## 4. Preregistration & Cost Realism Check

**Internal arithmetic is self-consistent.** `$5.00/hr x 1800 s = $2.50` matches `PREREG...md:10` and `prereg...json:13-25`; `$4.54/hr` is the stated standard rate; the `worst_case_usd <= b_val` guard (`modal:128-129`) does bind the default `(12.00, 1800)` to `$2.50`. The $12 ceiling cannot be raised by a flag.

**The estimate is off by at least one order of magnitude.** The prereg predicts "8-15 min, $0.65-$1.25" (`md:10`). The implemented workload per model at `n_cal=16384` is ~11.5 M token-forwards for the capture passes alone (~950 s at an optimistic 20 k tok/s, far worse at realistic batch-1/seq-256 throughput), plus three K=11008 candidate quantization sweeps per tensor whose Python column loop streams ~1 TB per tensor per candidate (`compiler.py:162-173`), plus seventeen 11008x11008 float64 inverse/cholesky/solve calls per dual arm (`compiler.py:134-141,280`). A single `dual-seq` cell at `16384` is plausibly tens of minutes; the grid has 64 cells x 2 models. The 1800 s container therefore cannot complete even the 1.5 B sanity model's full grid.

**Consequence for the kill gates.** KG-CLOUD-4 is evaluated at `N_cal=16384, alpha=0.15` — the last cell in the loop and the one most likely to be truncated by `:838`/`:1063`. Because P0-1's truncation is silent and P1-4's gate is unimplemented, the cheapest possible outcome of the planned spend is: ~$2.50 burned, partial `512/2048` records returned with exit 0, a spend receipt asserting `within_hard_cap: true`, and a human forced to notice, in a JSON blob with no completeness field, that the pre-registered primary condition is absent.

**Items to fix before re-submitting for clearance** (minimum): P0-1, P0-2, P1-1, P1-2, P1-3, P1-4. P1-5/6/7/8 are required for the H-CLOUD-3 deliverable to mean what the prereg says. P1-9/10 are required for H-CLOUD-1's endpoints to measure what they claim.

**Explicit limitations of this audit:** no command execution was permitted, so (i) no hash in `STAGE1_REPORT.md:7-9` or `STAGE1_VERDICT.json` was recomputed, (ii) no Lean build was re-run (I relied on the staged `live_lean` blocks in the two summaries and the on-disk `.lean` files), and (iii) the runtime estimates in P0-1 are analytic, not measured — they are flagged as such and would be settled by one `--dry-run`-adjacent profiling pass on a rented H200 *before* the sweep, not during it.

session_id: local-702a8c933c8ab212143ce84e85e23f2d844d2604d9ba23581d3e2c241b2bcc9a
````
