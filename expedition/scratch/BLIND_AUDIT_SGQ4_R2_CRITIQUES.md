# Blinded 2-Arch H4 Pre-Spend Audit Critiques (R2) — `EXP-SGQ4-V1` Stage 0 (`studies/siligoedel-qwen4/`)

- **Audit ID:** `AUDIT-SGQ4-STAGE0-R2-DEC06`
- **Date (UTC):** `2026-12-06T14:16Z`
- **Target:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/` (`14` tracked files, `SHA256SUMS` `14/14 OK` `sha256:464ef48b30683d2c5e3d3aefd417d2e108d9b99ec443475b22954f2670c33412`, fix receipt `$HOME/Projects/expedition/scratch/SGQ4_STAGE0_FIX_RECEIPT.md` `sha256:3b36b1570c33c1549d933703a796ba327abc1cc592c82342712a89655c2a9b71`, `diff -rq` vs snapshot = `0`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/sgq4_stage0_audit/r2/study/` (`chmod -R a-w`, deleted + `rmdir` post-verdict: `SNAP_GONE=1`)
- **Clean-Prompt Discipline:** Zero reviewer model, vendor, tier, CLI harness, or host-path tokens in external prompt (`PROMPT_BLIND.md`: `9,454 B`, `59 L`, `sha256:cdae85272d77a8c6a8fe7edd7263b8fb70a5eb4648638ab3474d15a621be9fad`, `BANNED_HITS=0`).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --scope pure-lean --timeout 360`)

- **Telemetry:** `rc=0`, `143.9s`, `25` `file_system.read_file` completed (`1` denied `file_system.bash`), raw log `445,458 B` (`sha256:9d22ffdac34aa0069eed8414bcd4b711a3f7327d50dd97512b934eb78d217995`), extracted markdown `7,663 B` (`46 L`, `sha256:1830bcff412844936d82cfdf00643d1f47cd4a4322b172d8a0a4f83de2a3b0a1`), `homing=ORBITING p_fail=0.16 score=+0.67 (0.3ms)`.
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 2 | P3: 5)`** — *(Host Council overrides to **`HOLD`** after Panel B + Host Council live reproduction confirmed `P0-1` BF16 `freeze_ple_parameters` crash, `P0-2` fabricated `"solved_count": 3` Stage-1 filter, `P1-1` unpinned `ERR_DATASET_DRIFT` `test_sgq4_stage0.py` `RC=1`, `P1-2` incomplete `layers.1` device map + `model.visual` `cuda:0`/`cpu` crash, `P1-3` `vllm` ignoring CPU-PLE offload, `P1-4` Stage-1 missing Pass@8 eval & iid `torch.randn` `G_dual`, and `P1-5` unimplemented Stage-2/3 reachable via `--execute-live`; Host Council retains Panel A's `P2-1`/`P2-2` (`-> P2-2`, `P2-3`) and `P3-1`..`P3-5`.)*

````markdown
All files read in full. Compiling the audit report.

---

# Round-2 Blinded Pre-Spend Adversarial Audit — `EXP-SGQ4-V1` Stage 0

Scope: strict read-only pass over `PREREG_SGQ4_V1.md`, `prereg_sgq4_v1.json`, `SHA256SUMS`, `sgq4_common.py` (648 L), `sgq4_dataset.py` (1,405 L), `sgq4_lean_verifier.py` (999 L), `modal_sgq4_stage01.py` (2,338 L), `test_sgq4_stage0.py` (1,071 L), `artifacts/*.json`, `data/dataset_summary.json`. No execution performed; no `data/module_sources.json` or bulk JSONL read.

## 1. Closure Verification Table

| Finding | Status | Evidence |
|---|---|---|
| R1 P0-1 Live runner / Stage-0-3 readiness | CLOSED (static) | Real `modal.App`/`modal.Image`/`modal.Volume`/`@app.function(gpu="H200")` at `modal_sgq4_stage01.py:1730-1780` (`build_modal_h200_app_spec`); real HF/vLLM/PyTorch loading in `_remote_sgq4_h200_entrypoint` (`modal_sgq4_stage01.py:1520-1680`); Stage-2/3 remote fail-closed via `ERR_STAGE_REMOTE_UNIMPLEMENTED` (~1665); Stage-0 loop `run_stage0_baseline_eval_loop` (~1225), TJI jets (~785), co-state KKT allocator (~860), Stage-1 LoRA/Dual-Gram/frozen CPU-PLE (`1304-1519`); H4 clearance + try/finally receipt (`execute_live_modal_stage`, ~1785-1866) |
| R1 P0-2 Anti-RCE verifier | CLOSED | Unanchored bans across 4 variants (cleaned/guillemet-unwrapped/NFKC×2) on BOTH `context_prefix` and `proof_body`: `sgq4_lean_verifier.py:88-135` (`_SHARED_TERM_BANS`/`_SHARED_COMMAND_BANS`/`_SHARED_HASH_BANS`/`_PROOF_ONLY_BANS`); sandbox env `HOME=tmp_dir` + `prlimit` + `start_new_session=True` + `os.killpg` (`437-505`); single-match `#print axioms` bound to locked name (`364-436`); loopback-only authed `record_id`-bound HTTP server (`822-999`) |
| R1 P0-3 Profile/app-list fail-closed | CLOSED | `enforce_modal_profile_guard` checks CLI arg + `MODAL_PROFILE` (incl. empty string) + `modal profile current`, `SystemExit(2)` (`modal_sgq4_stage01.py:200-240`); enforced on every CLI path before dispatch (~2270); strict `parse_modal_app_list_json` / `query_modal_zero_deployments` (`242-289`) |
| R1 P0-4 Alpha-canon / splits / quarantine / licenses | CLOSED | `canonicalize_lean_signature_alpha` + `_AlphaCanon` (`sgq4_dataset.py:156-512`); `let`-aware `_find_proof_split_offset` (`668-737`); live-recomputed alpha hash in `verify_split_invariants` (`934-1050`); quarantine + root LICENSE + SPDX (`552-655`); `data/dataset_summary.json` confirms 4,699 = 3,426/485/788, ratios 0.7291/0.1032/0.1677, 5 test families, Apache-2.0: 4,411 / MIT: 288, all cross-split overlaps 0 |
| R1 P1-1 CLI profile pinning | CLOSED | `main()` guard precedes all modes (`modal_sgq4_stage01.py:2268-2270`); R5_11 subprocess RC=2 (`test_sgq4_stage0.py:430-446`) |
| R1 P1-2 Licenses | CLOSED | `verify_root_license` never skips missing LICENSE (`sgq4_dataset.py:607-655`); summary `quarantine_policy.meta_or_private_taint_admitted: 0` |
| R1 P1-3 Corpus banned constructs | CLOSED | `_CORPUS_BANNED_CONSTRUCT_RE` over cleaned + guillemet-unwrapped + NFKC (`sgq4_dataset.py:112-125`, applied ~1215) |
| R1 P1-4 No shaped partial | CLOSED | `require_ok(allow_shaped_partial is False, "ERR_SHAPED_PARTIAL_FORBIDDEN")` in `verify_proof` and engine ctor (`sgq4_lean_verifier.py:551-556`, `835-840`); all failures return `reward_bp: 0` |
| R1 P1-5 NVML monitor | CLOSED | Separated power vs throttle counters, `>=30` samples, `>=0.95` valid ratio, physical bounds `1.0<=avg_w<=800`, `<=115C`, lock + join(5s) (`modal_sgq4_stage01.py:948-1157`) |
| R1 P1-6 Budget/prereg/ledger | CLOSED | `validate_stage_limits_against_prereg` cross-checks all caps + $107 sum (`modal_sgq4_stage01.py:292-330`); `enforce_stage_budget_guard` gates Stage-2/3 + cumulative caps (`332-420`); `try/finally` receipt + ledger (`1785-1866`, `_write_spend_receipt_safe` `527-578`) |
| R1 P2-1..P2-9, P3-2..P3-6 | CLOSED | R5_16..R5_22 regression controls (`test_sgq4_stage0.py:560-844`); `artifacts/stage0_test_report.json` records 22/22 passed, hygiene clean, 3 live leanchecker-fresh verifications (artifact claim — see GAPs) |

## 2. New / Remaining Findings

| Rank | Location | Finding | Trigger / Impact | Minimal fix |
|---|---|---|---|---|
| MINOR (P2) | `sgq4_lean_verifier.py:449-486` (`_run_sandboxed_process`) | If `prlimit` binary is absent, the code silently runs `lean`/`leanchecker` with **no CPU/FSIZE/NOFILE/AS limits** (`exec_cmd = list(cmd)`); only wall-timeout + `killpg` remain | Host without `prlimit`: runaway proof eats CPU/RAM/disk until wall timeout | Fail closed (`ERR_PRLIMIT_MISSING`) when `prlimit` unavailable |
| MINOR (P2) | `modal_sgq4_stage01.py:545-560` (`_write_spend_receipt_safe`) | Spend ledger update is read-modify-write with no file lock; concurrent stage runs can lose ledger entries | Two concurrent `execute_live_modal_stage` calls undercount cumulative spend vs the $107 cap | `flock`/lockfile around ledger read-modify-write |
| INFO (P3) | `modal_sgq4_stage01.py:1638-1645` (remote Stage-1) | Remote H200 Stage-1 hardcodes `"solved_count": 3` for every trajectory, so the `<=6/8` filter is not driven by measured pass rates on the live path (it is exercised correctly in `--cpu-selftest`) | Methodological, not safety: live SFT set is effectively unfiltered | Wire measured Stage-0 per-problem pass rates into remote Stage-1 |
| INFO (P3) | `modal_sgq4_stage01.py:1456-1470` (Dual-Gram) | `G_dual` Gram matrices are built from synthetic `torch.randn` inputs, not empirical activations | Regularizer is structurally real but not data-driven; "Ledoit-Wolf Dual-Gram" claim is weaker than prereg wording | Build Gram from actual hidden-state batches |
| INFO (P3) | `modal_sgq4_stage01.py:1305-1330` (`build_qwen4_cpu_ple_device_map`) | Device map pins all 40 layers + `lm_head`/`embed_tokens`/`norm`/`visual` + `layers.1.ple.ple_embedding`→CPU, but does not explicitly map MTP (`model.language_model.mtp.*`) modules | Possible accelerate placement error at load time on live H200 | Add explicit `mtp` entries; verify in live run |
| INFO (P3) | `sgq4_lean_verifier.py:262-298` (`extract_and_check_immutability`) | `submission_mode="full_decl"` (used by tests) is not an explicitly handled mode; it silently falls through to the full-decl path | Harmless (header SHA still enforced), but undocumented mode | Treat unknown modes fail-closed instead of fall-through |
| INFO (P3) | `sgq4_dataset.py:513-530` (`default_clean_sources`) | Only 4 of the 7 prereg-listed local repos are harvested (others upstreamed under `ground0/packages/`, confirmed by summary `source_repo_theorem_counts`) | Subset of the allowed list — no quarantine violation | None required; note in prereg addendum |

No CRITICAL (P0) or MAJOR (P1) defects found. Adversarial probes against the ban lists (interp-string live code, guillemet unwrap, NFKC homoglyphs, `#`-command unanchored ban, comment/string lexer edge cases, secondary declarations, statement-header SHA lock, axiom single-match binding, loopback/auth/record binding) are all covered by code and by R5_01..R5_22 controls.

## 3. Unexecuted Verification Gaps (GAP — unexecuted in RO pass)

- Live `lean` / `leanchecker --fresh RC=0` kernel runs (incl. the 3 corpus theorems in `stage0_test_report.json`) — not run here.
- `test_sgq4_stage0.py` full suite, `--cpu-selftest`, `3x -I` bit-exact determinism, `sha256sum -c SHA256SUMS` — not run here.
- Live Modal CLI (`modal profile current`, `app list --json`), H200 container execution, NVML telemetry on real hardware — not run here.
- Accelerate device-map completeness for MTP/lm_head on the real `Qwen4MoeForConditionalGeneration` checkpoint — runtime-only check.

VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 2 | P3: 5)
````

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO `--read-only --scope pure-lean --timeout 600`)

- **Telemetry:** `rc=0`, `369.4s`, raw log `23,712 B` (`279 L`, `sha256:04950b0cfbc121738e04c833eb7eadcb647fb04d327434a564c47129288222ca`), `homing=CONVERGING p_fail=0.15 score=+0.70 (0.3ms)`.
- **Raw Verdict:** **`HOLD (P0: 2 | P1: 5 | P2: 11 | P3: 10)`** — *(Host Council live-reproduced `P0-A` [`TypeError: Got unsupported ScalarType BFloat16`], `P0-B`, `P1-A`..`P1-E` [extending `P1-D` with CPU `model.visual` LoRA wrap], `P2-03` [4/4 alpha canonicalizer edges], `P2-09`, `P2-10` [`391 != 390`], and `P2-11`; fact-checked and downgraded `P2-02` [`140.40 GiB` H200 SXM `143,771 MiB`, NOT `131.32 GiB`] to `P3-1`.)*

````markdown
# ROUND-2 BLINDED PRE-SPEND AUDIT — EXP-SGQ4-V1 (Stage 0)
Read-only pass. No shell, no network, no writes, no sub-agents. Every claim below is from static inspection of the files in this workspace; anything requiring the Lean kernel, Python, Modal, NVML, or the source repos is labelled GAP.

Cross-artifact consistency that IS statically verifiable (worth stating up front, it is good):
- `data/dataset_summary.json:375` module_sources_sha256 = 681aa5… = SHA256SUMS:5.
- `data/dataset_summary.json:454-456` split JSONL hashes = SHA256SUMS:6-8.
- `artifacts/stage0_test_report.json:63` modal dry-run hash 270c0c… = `artifacts/stage0_runner_selftest.json:10`.
- `artifacts/stage0_test_report.json:5` dataset payload 48d8ac… = `data/dataset_summary.json:376`.
- Selftest costate numbers are arithmetically reproducible from the code (`105/4`, `7/4`, turns `[3,3]`; modal_sgq4_stage01.py:874-899 + 1235).
So the artifacts are internally consistent — they are not hand-written numbers. That does not make them executable-verified.

=====================================================================
1. CLOSURE VERIFICATION TABLE (R1 findings)
=====================================================================
Format: ID | status | evidence

P0-1 | OPEN | Real Modal scaffolding exists (modal_sgq4_stage01.py:1717-1774: `modal.App`, `modal.Image`, two `Volume`s, `@app.function(gpu="H200")`, real vLLM and transformers loaders at 1572-1583 / 1609-1628, no mock in the remote path). But the live path cannot complete:
       - Stage-0/1 default precision `bf16_cpu_ple` calls `_freeze_ple` (1629) → `param.detach().cpu().contiguous().numpy()` on BF16 (1342) → TypeError("Got unsupported ScalarType BFloat16"). Crashes after paying for model load.
       - Stage-2/3 remote is `raise ERR_STAGE_REMOTE_UNIMPLEMENTED` (1692-1693) but is exposed by `--stage`/`--execute-live` (2239, 2299-2325).
       - Stage-1 never evaluates Pass@8 (1666-1691); its filter input is hard-coded (1673).
P0-2 | CLOSED | Unanchored bans on BOTH prefix and body across 4 variants (sgq4_lean_verifier.py:94-154, 299-336, 352-355); any `#<cmd>` killed by `#\s*[A-Za-z_]` (130-135); compilation uses the locked signature only (636-640); single-match `#print axioms` (364-420); sandbox HOME/XDG/TMPDIR + `start_new_session` + `killpg` (437-503); `leanchecker --fresh` + empty-stderr gate (757-787); authenticated record-indexed loopback server (898-973). Residual notes are P2/P3 only.
P0-3 | CLOSED | All three channels: CLI arg (183-188), env incl. empty (190-203), live `modal profile current` (205-226), invoked before dispatch on every CLI path (2259). App-list parser rejects empty/banner/non-list/missing-State (231-253) and non-empty active sets (275-281).
P0-4 | PARTIAL | Canon + split + licenses + quarantine all implemented and the 0/0 leak checks recompute hashes (sgq4_dataset.py:963-1050). But the canonicalizer is unsound on arrow binders and bounded quantifiers (P2-03), and realized ratios deviate from prereg (P2-01).
P1-1 | CLOSED | Single guard call at 2259 precedes every mode; subprocess RC=2 proven in artifacts (test_report:148-151).
P1-2 | CLOSED | Root LICENSE mandatory, never skipped (607-628); per-file SPDX validated against allowlist (531-549, 594-595). Residual P2-09.
P1-3 | CLOSED | Corpus ban regex on cleaned + guillemet-unwrapped + NFKC (97-107, 1186-1194).
P1-4 | CLOSED | `allow_shaped_partial is False` enforced in verify_proof (562-567) and engine (838); every non-verified path returns `reward_bp=0` (583-603); R5_17 (test:586-607).
P1-5 | CLOSED | Power and throttle counters separated (1004-1059); `>=30` samples, `>=0.95` valid ratio, physical bounds, join check (1118-1126). Residual P3-01..03.
P1-6 | CLOSED | Per-stage + cumulative caps + $107 ladder (404-430); try/finally receipt (1831-1855); ledger (501-571). Residual P2/P3 (concurrency, pre-spend only).
P2-1 | PARTIAL | Module-family-disjoint allocator (1053-1114) but realized test 16.77% vs 15% (P2-01).
P2-2 | CLOSED | `_find_proof_split_offset` let-aware (678-735); R5_19 (test:684-688).
P2-3 | CLOSED | Missing `.olean` handled through `_fail_result` (744-755).
P2-4 | CLOSED | `start_new_session=True`, no `preexec_fn` (483-491).
P2-5 | CLOSED | 0700 boundary always passed, including extra_files (574-580, 1249-1253); R5_20c.
P2-6 | CLOSED | `public/private import` matched (113-116) and enforced (1175-1178); content TOS incl. NFKC (586-592).
P2-7 | CLOSED | `--skip-leanchecker` returns RC=1 (2279) and can never mark solved (719-742).
P2-8 | CLOSED (inferred) | No inline marker; nearest control is strict JSON (R5_15e-g, test:509-511).
P2-9 | CLOSED | Bearer token, `hmac.compare_digest`, socket timeout, `record_index` binding, raw-context rejection (898-973); R5_HTTP (test:899-945).
P3-2 | CLOSED | Transient throttle errors isolated (1036-1058); R5_21 (test:744-763).
P3-3 | CLOSED | Stage-2 dry-run exits RC=2 without traceback (test:776-784).
P3-4 | CLOSED | Case-insensitive fence (159); test:308.
P3-5 | CLOSED (inferred) | No inline marker; nearest is hygiene/KG-6 (test:845-896).
P3-6 | CLOSED (inferred) | No inline marker; nearest is SHA256SUMS cross-references (verified above for data/*).

=====================================================================
2. NEW / REMAINING FINDINGS
=====================================================================

--- CRITICAL (P0) ---

P0-A  BF16 PLE freeze crashes every live Stage-0/Stage-1 run.
  sgq4_stage0_audit/.../modal_sgq4_stage01.py:1342
     h.update(param.detach().cpu().contiguous().numpy().tobytes())
  with 1622 `torch_dtype=_torch.bfloat16`, 1629 `_freeze_ple(model)` for the default
  `--precision bf16_cpu_ple`.
  Trigger: `--execute-live --stage stage0_baseline` (default flags). PyTorch cannot convert a
  bfloat16 tensor to numpy (numpy has no bf16 dtype); `.numpy()` raises TypeError. The failure is
  after `from_pretrained` (1618-1628), i.e. after ~105.84 GiB has been pulled/loaded and the GPU
  has been billed. The CPU selftest cannot catch it: the mock model is float32 (`_build_tiny_qwen4_mock_model`
  1949-2043), which is exactly why `stage1_sft_torch_selftest.ple_weights_sha256` exists in the artifact.
  Impact: the $4 Stage-0 baseline produces zero results; same bug kills Stage-1 before its first step.
  Fix: hash via `param.detach().to("cpu").view(torch.uint8).numpy()` in streamed chunks (or
  `hashlib.update(memoryview(t.view(torch.uint8).numpy()))` per shard); add a bf16 regression test
  using a bf16 tiny model. Note the auxiliary problem: `.tobytes()` materializes 38.15 GiB in host RAM,
  which alone nearly fills the 96 GiB container declared at line 74/1768.

P0-B  The `<=6/8` adaptive difficulty filter is fabricated in the live Stage-1 path.
  modal_sgq4_stage01.py:1673
     trajs.append({... "solved_count": 3, "attempts": 8})
  Every training record is declared 3/8 solved, so `filter_adaptive_difficulty` (929-940) keeps 100% of
  them and `trajectories_kept_adaptive_6_of_8` equals the input count. No sampling of 8 attempts exists
  anywhere in the live path (grep-equivalent: the only `attempts` producer is this literal and the mock at 2132-2137).
  Impact: arm `A3_sft_braid` is plain CE SFT on 32 corpus proofs, not the preregistered adaptive
  rejection-SFT; H-SGQ4-2 / KG-SGQ4-3 are unfalsifiable as implemented. This is a fabricated measurement
  in a live path, not a TODO.
  Fix: run the 8-sample rejection pass (verify each of 8 attempts with `verify_proof`), derive
  `solved_count` from real verdicts, and refuse to build trajectories if the counts are not measured.

--- MAJOR (P1) ---

P1-A  Stage-2 and Stage-3 are unimplemented yet reachable through `--execute-live`.
  1692-1693 raise `ERR_STAGE_REMOTE_UNIMPLEMENTED`; 2239 accepts `stage2_grpo`/`stage3_quant_eval`;
  2299-2325 launches them. The only barrier is two operator booleans (372-383) that no code computes
  (see P1-B). With explicit `--hard-budget-usd 65 --timeout-seconds 14400 --stage1-kill-gate-passed`,
  the container loads the model and then raises. Docstring line 3 and 22-24 advertise a full 4-stage runner.
  Fix: reject unsupported stages in `run_dry_run_plan` before any Modal object is constructed.

P1-B  Stage-1 has no evaluation, so KG-SGQ4-3 cannot be measured — and at n=32 it could not be resolved anyway.
  1666-1691 only trains and saves an adapter; no Pass@8, no A0/A1 comparison, no gate value.
  Separately, `max_eval_problems` is `plan.get(..., 32)` (1554) and is never emitted by `run_dry_run_plan`
  (1932-1943), so every stage evaluates 32 problems. For a +10 pp gate at p≈0.3, n=32 gives a 95% CI
  half-width of ~16 pp. Impact: the mandatory kill gate is simultaneously unmeasured and underpowered.
  Fix: implement the A0/A1/A3 eval in the entrypoint, persist per-problem verdicts, and set n>=200 with a
  paired bootstrap.

P1-C  The vLLM Stage-0 path ignores the CPU-PLE offload the whole feasibility model is built on.
  1572-1583: `LLM(model=model_id, ..., gpu_memory_utilization=0.88)` with no offload argument. vLLM loads
  all 105.84 GiB of BF16 weights (only `dtype` follows precision). The guard at 596-643 budgets 67.69 GiB
  and returns `feasible: True` at 86.98 GiB; the declared device is 131.3 GiB (see P2-02), so 0.88 util
  = 115.5 GiB with 105.84 GiB of weights leaves ~9.7 GiB for KV + graph capture + workspace.
  Impact: the Stage-0 baseline can OOM or silently start with a tiny `max_num_seqs`; the run is not the
  configuration that was certified.
  Fix: pass `cpu_offload_gb=38.15` (or `enable_cpu_offload`) and add it to the feasibility computation, or
  declare Stage-0 as deliberately non-offloaded and re-budget.

P1-D  `build_qwen4_cpu_ple_device_map` does not cover all of `layers.1`.
  1304-1328: layer 1 gets 10 explicit keys (1315-1325); layer 1's parent is not mapped wholesale, unlike
  every other layer (1326-1327). Any parameter under `model.language_model.layers.1` not matching one of
  those prefixes (norms, any attention variant, MoE expert/shared-expert leaves, additional `ple.*` leaves)
  is uncovered. `accelerate`'s `check_device_map`, called by `from_pretrained(device_map=dict)`, raises
  ValueError for uncovered parameters. Also `model.visual: cpu` (1308) assumes a multimodal class.
  Impact: load-time failure, or (if accelerate tolerates it) silent large CPU offload and a 10-100x
  throughput collapse, before P0-A is even reached.
  Fix: build the map from the actual module tree (`model.named_parameters()` prefixes) instead of a
  hand-enumerated list, and assert full coverage of every parameter before dispatch.

P1-E  `G_dual` is built from synthetic iid Gaussians, not benign/target activations.
  1443-1452: `x_ben = randn(...)`, `x_tgt = randn(...)` from the same generator seed; `G_b`, `G_t` are
  Wishart sample covariances of N(0,I) with n = d_in degrees of freedom, then shrunk 15% toward I.
  Both estimate the identity; `G_dual = G_b_shrunk + G_t_shrunk` is a random, nearly singular SPD matrix
  with no relation to the model's activations or the target distribution. The "anti-forgetting protecting
  general reasoning" claim is unsupported; the penalty is a noisy anisotropic quadratic form on ΔW.
  Impact: arm A3 loses its dual-gram component; A3 vs A2 retention comparison is not testing the
  preregistered mechanism.
  Fix: estimate G_benign and G_target from forward-pass input covariances on held-out benign and target
  batches (EMA over the last k batches), or drop the claim.

--- MINOR (P2) ---

P2-01 Split ratios deviate from prereg with no registered tolerance.
  Realized 0.7291 / 0.1032 / 0.1677 (data/dataset_summary.json:447-451) vs 0.75 / 0.10 / 0.15
  (prereg_sgq4_v1.json:201-205). Test is 11.8% relatively larger than registered. The allocator silently
  allows ±0.025 (1083, 1088); the prereg states no tolerance. Fix: register the tolerance and the
  module-disjointness caveat, or re-run with a corrected target.

P2-02 H200 capacity is specified in the wrong unit, producing a false feasibility PASS.
  `H200_VRAM_GIB = 141.0` (73) is 141 GB decimal; the physical device is 131.32 GiB, as the code itself
  acknowledges by requiring `>= 130.0` GiB from `total_memory` (1559). Concrete false pass:
  `check_h200_memory_feasibility(stage="stage1_sft", precision="bf16_full_h200", max_seq_len=131072, batch_size=4)`
  = 105.84 + 10.00 + 0.234 + 0.430 + 18 = 134.50 GiB, which passes the 141.0 test and would OOM a 131.32 GiB card.
  Fix: set 131.32 (and compute GiB from bytes), add a margin, and a unit test at the max seq len.

P2-03 Alpha canonicalizer is unsound at the edges, so "0 alpha overlap" is relative to an incomplete key.
  (a) Arrow binders are never alpha-renamed: `_walk` pushes a scope on "(" (307-310) but only
      `_binder_group` / `_inline_quant` / `_inline_let` bind names; `(x : Nat) → P x` and `(y : Nat) → P y`
      therefore canonicalize differently (456-505) → false split → potential undetected cross-split duplicate.
  (b) Bounded quantifiers: `∀ x ∈ s, P x` → region `[x, ∈, s]` (387-398) → `_parse_binder_specs` with no
      top-level ":" binds every identifier, so `s` is captured as a fresh bound variable and `∈ s` is
      dropped (377-385, 349-368). `∀ x ∈ s, P x` and `∀ x ∈ t, P x` collide (false merge, data loss), and
      `∀ x ∈ s, P x` ≠ `∀ x, x ∈ s → P x` (missed merge, leak risk).
  (c) `{{x : T}}` loses the type (names = `[x, T]`, 360-361).
  (d) A guillemet binder `«a.b»` binds the name `a.b` but `_resolve_token` splits on "." (290-295) and never
      finds it → its uses are never renamed.
  Fix: treat `→`/`->` binders as binders, parse bounded-quantifier regions as `names : type?` plus a guard
  term emitted into the body, and add the missing R5 cases. Note the mitigation: `verify_split_invariants`
  recomputes the alpha hash (996-1002), so this is a soundness-of-claim defect, not a forgery vector.

P2-04 `prlimit` is fail-open.
  469-481: if `shutil.which("prlimit")` is None, the command runs with no CPU/FSIZE/NOFILE/AS limits; only
  the wall-clock kill remains. The Modal image does not explicitly install util-linux (1748-1756).
  Fix: `require_ok(prlimit_bin is not None, "ERR_PRLIMIT_MISSING", ...)`.

P2-05 Stage-1 checkpoint persistence is asserted, not verified.
  1686-1691: `modal.Volume.from_name(...).commit()` inside the container is wrapped in `except: pass`,
  then `stage_payload["checkpoint_saved"]` is set unconditionally. If the commit fails, the receipt claims
  a saved checkpoint that may vanish with the container. Fix: use the mounted volume handle, check the
  return, and only set `checkpoint_saved` after a read-back.

P2-06 Prefix recompilation makes large-file records unverifiable within the Stage-0 budget.
  `context_prefix = raw_text[:decl_start]` (891) and the verifier re-elaborates it for every candidate
  (636-640). Admitted files hold up to 306 theorems (data/dataset_summary.json:217); each candidate pays
  lean (20 s default, 543) + leanchecker (180 s, 544) = up to 200 s. 32 problems × 3 turns is up to
  19,200 s of verification inside a 2700 s container (91). Impact: the Stage-0 baseline can time out with
  partial results, and GRPO reward will be dominated by timeouts on large-file records.
  Fix: cache a per-module `.olean` of the prefix and compile only the theorem, or pre-materialize a
  minimal importable context; budget verification time explicitly in the plan.

P2-07 F3 co-state allocation is a no-op in the live loop and its KKT "certificate" is a tautology.
  `total_budget = n * base_turns_per_problem` and `max_turns_per_problem = min(6, max(base,2))`
  (1236, 1242) → for base=3, budget == n*max, so every problem gets the maximum; the artifact confirms
  `turns_per_problem: [3,3]` and `improving_swaps: 0`. In the allocator, `kkt_holds` (899) compares
  `taken` against `lambda_star = min(taken)` and `untaken` against `max(untaken)` after a global sort
  (883-886), so it is true by construction; the swap scan (903-912) is likewise implied by the sort.
  Fix: pass a budget strictly below n*max in the live loop, and verify optimality against an independent
  brute-force oracle rather than re-checking the sort.

P2-08 F1 TJI "orthogonality" is not defined or measured.
  785-832: `jet_positions` are points on a synthetic 96-cell ring; `max_cover_radius` is `ceil(48/M)` by
  construction. The 8 "orthogonal strategies" (159-168) are prompt strings with no Gram matrix, no mutual
  information, and no measured decorrelation. The test asserts radius 12 == 12 (test:796-797), i.e. the
  formula checks itself. Fix: either implement/measure strategy diversity (e.g. per-jet pass-rate
  correlation on held-out problems) or label it as prompt diversification.

P2-09 Per-file SPDX can downgrade a file's license from an arbitrary text occurrence.
  531-549 / 94: `_SPDX_HEADER_RE` searches the whole file, including comments and string literals; any
  allowed tag (e.g. "MIT" inside a quoted string or a doc note) overrides the repo license, and conflicting
  tags silently fall back to the root license (549). Impact: a file with a misleading tag is recorded under
  the wrong license in `license_theorem_counts`. Fix: require the tag on one of the first N lines, outside
  string literals, and reject conflicting tags instead of falling back.

P2-10 Corpus coverage and bookkeeping.
  `@[...]`-attributed theorems are dropped twice: the regex supports attributes (119-126) but line 842
  `if cln.startswith("@["): continue` discards them, and 847 discards theorems preceded by an attribute
  line. `noncomputable theorem` also fails `_THEOREM_DECL_RE` (128-130). Audit stats show 391 scanned but
  44+2+6+293+6+39 = 390 accounted (356-368) — one file is neither admitted nor counted. Impact: silent
  corpus loss of the most common Lean idiom; unverifiable accounting.
  Fix: parse attributes into the declaration prelude instead of skipping, and count every scanned file in
  exactly one bucket.

P2-11 Dry-run self-asserts the two numbers the audit relies on, and the empty-env branch is asymmetric.
  `run_dry_run_plan` hard-codes `"live_spend_usd": 0.0` and `"modal_deployments": 0`
  (1936-1937) without calling `query_modal_zero_deployments`; test:1036 then asserts those same literals
  (tautological). Separately, `enforce_modal_profile_guard(env_profile="")` is accepted (190-203: the
  `elif` requires `env_profile is None`), which is exactly what test:408 exploits, while an empty
  `MODAL_PROFILE` from the real environment is rejected. Fix: query the app list in dry-run (it is
  read-only) and reject `env_profile == ""` in both forms.

--- INFO (P3) ---

P3-01 `phys_ok` contains `mean_t <= max_t` (1123) — always true; a vacuous conjunct that suggests a check
      that is not there.
P3-02 `throttle_supported` is not required for `telemetry_complete` (1116-1126), contradicting the
      docstring's "requires ... clock-throttle polling" (954-956); R5_21 asserts exactly that gap (test:757).
P3-03 `energy_j = avg_w * dur_s` (1105) includes time before the first sample and after the last;
      Stage-1 adds *training* tokens to `total_gen_tokens` (1672), so J/token is mislabeled (1147).
P3-04 `_theorem_name_matches` accepts any `*.local_name` suffix (432) — a same-named theorem in another
      namespace would satisfy the axiom binding; mitigated because compilation uses the locked signature.
P3-05 Axiom policy inconsistency: PREREG_SGQ4_V1.md:66 says "default strict []"; prereg_sgq4_v1.json:130-133
      registers `[Quot.sound, propext]`; the verifier default is `pure_init` (538) and the live runner
      passes `axiom_mode="pure_init"` (1605, 1662), so propext/Quot.sound are admitted by default. Align
      the three, and state per-split whether propext-dependent theorems are "zero-axiom".
P3-06 `56.82B = 35B + 20.48B + 2B` is 57.48B (PREREG:8, prereg json:74-81). With 105.84 GiB BF16 the total
      is 56.82B, so the MoE is 34.34B. A labeling/arithmetic inconsistency in the model spec.
P3-07 No R5 control exercises the empty-`MODAL_PROFILE` branch (test:408 passes `env_profile=""`, which
      bypasses it). Add a subprocess test with `MODAL_PROFILE=""` in the environment.
P3-08 Only 3 of 4,699 theorems are live-verified (test:980-1003; artifact list length 3). The prereg claim
      "live verification of real corpus theorems" holds, but the 100% R5 catch-rate and KG-1 are evidenced
      only by the artifact, not by a reproducible check here.
P3-09 Repair traces omit prompts/completions and `error_detail` (1193-1202); `zero_shot_bp` is one sample
      per problem (turn 1), not Pass@8/Pass@1 semantics (1266-1294). Add the completion and a per-turn
      sample index so the reported "Pass@8" is actually 8 samples.
P3-10 `lc_err.strip() != ""` fails a verification on any stderr output (777). Fail-closed but brittle to a
      toolchain banner; prefer matching an explicit error pattern.

=====================================================================
3. UNEXECUTED VERIFICATION GAPS (separate from code defects)
=====================================================================
GAP-1  Lean kernel / `leanchecker --fresh`: no live run in this pass. The R5 catch rates, the 3 verified
       corpus theorems, and the `#print axioms` outputs in artifacts/stage0_test_report.json:28-62 are
       artifact-only claims.
GAP-2  CPU selftest (`--cpu-selftest`) not executed; `artifacts/stage0_runner_selftest.json` not reproduced.
       In particular the assertion that the mock model passes SFT says nothing about BF16 weights (P0-A).
GAP-3  Dataset rebuild/determinism (`test_sgq4_stage0.py:958`) not executable here: it requires
       `$HOME/Projects/{ground0,math0,bayt-al-hikma,incentre-lattices}` and a live `modal` CLI (test:1027-1035
       calls the guard with `check_active_cli=True`).
GAP-4  `SHA256SUMS` not checked (no shell). The internal hash cross-references listed at the top do match.
GAP-5  Modal profile/app-list queries, `modal.Volume` commit semantics, H200 container RAM (96 GiB at 1768),
       image build (`transformers>=5.26.0.dev0`, `lean-4.36.0-linux.tar.zst`, `leanchecker --version`,
       `vllm/vllm-openai:qwen4`) — all unverified; several are likely pull/build failures (fail-closed, no GPU spend).
GAP-6  Real NVML telemetry, real `from_pretrained` with the 40-layer device map, vLLM memory allocation,
       and `accelerate.check_device_map` behaviour on the actual checkpoint — unverified.
GAP-7  No H4 clearance receipt or spend ledger exists in the workspace, so `--execute-live` is currently
       blocked at 2300-2304 regardless.

=====================================================================
4. BOTTOM LINE
=====================================================================
The verifier (P0-2), profile/app-list guard (P0-3), budget ledger (P1-6), and dataset quarantine (P0-4)
are genuinely hardened and fail closed; the R5 suite is substantive, and the artifacts are arithmetically
consistent with the code. But the live execution path is not ready for the $4 Stage-0 authorization:
every *** `bf16_cpu_ple` run dies in `freeze_ple_parameters` on BF16 numpy conversion (P0-A), and the
Stage-1 experiment fabricates its `<=6/8` filter input (P0-B). Secondary live-path defects (unimplemented
Stage-2/3, absent Stage-1 evaluation, vLLM/PLE mismatch, incomplete layer-1 device map, synthetic G_dual)
mean a "CLEAR_FOR_LIVE_SPEND" verdict would be certifying a runner that cannot produce the baseline it is
being funded to produce.

VERDICT: HOLD (P0: 2 | P1: 5 | P2: 11 | P3: 10)

session_id: local-76a54d739a07ed12ed17b3e4855dfcc6064ebb5b4e65f6ed7021473c67ca91ba
````
