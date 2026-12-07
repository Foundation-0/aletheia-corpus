# Blinded 2-Arch H4 Pre-Spend Audit Critiques — `EXP-SGQ4-V1` Stage 0 (`studies/siligoedel-qwen4/`)

- **Audit ID:** `AUDIT-SGQ4-STAGE0-PRESPEND-DEC06`
- **Date (UTC):** `2026-12-06T11:31Z`
- **Target:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/` (`14` tracked files, `SHA256SUMS` `14/14 OK` `sha256:eafa36f5bc6b7e0f34db9efc3b6179d161e082e9a7da91a97ecf683cfba75322`, receipt `$HOME/Projects/expedition/scratch/SGQ4_STAGE0_RECEIPT.md` `sha256:35bf73003860ba8c189c3bd29430c9912ef1a6d94c30fe8e594313cea4f2ae50`, `diff -rq` vs snapshot = `0`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/sgq4_stage0_audit/r0/study/` (`chmod -R a-w`, deleted + `rmdir` post-verdict: `SNAP_GONE=1`)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI harness, or host-path tokens in external prompt (`PROMPT_BLIND.md`: `7,738 B`, `46 L`, `sha256:2320ca86d452665060b623db09bcd499e4eb061da4767be57d0b03c690e3bb24`, `rg -in` banned hits = `0`).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --timeout 360 --scope pure-lean`)

- **Telemetry:** `rc=0`, `78.7s`, `16` `file_system.read_file` tool calls (`0` `bash`/write), raw log `274,014 B` (`sha256:dfabb4c502d92221fa1116352d061a01bc8027e0ca0e8ca86cb1233d9fbbc576`), extracted markdown `6,122 B` (`49 L`, `sha256:4f9ca9e0e2c69992a9e208a5874b761342c891f1440c191b5ca889eb3eb4cc7b`), `homing=ORBITING p_fail=0.23 score=+0.55 (0.4ms)`
- **Raw Verdict:** **`HOLD (P0: 0 | P1: 2 | P2: 4 | P3: 2)`** — *(Host Council independently confirmed `P1-1` [-> `P0-1`], `P1-2` [-> `P1-1`], `P2-1` [upgraded to `P0-3`], `P2-2` [upgraded to `P1-2`], `P2-3` [-> `P1-6`], `P2-4` [-> `P2-9`], `P3-1` [upgraded to `P1-4`], `P3-2` [-> `P2-8`]; additionally uncovered `P0-2` `open ... in #eval` `10000 bp` + RCE exploit & `P0-4` `51` train/test alpha-renaming leaks.)*

````markdown
All files read completely. Compiling the adversarial audit.

# EXP-SGQ4-V1 Stage-0 Blinded Pre-Spend Audit

## 1. Severity-Ranked Findings

### P0 (Critical Blocker)
None found. No reward-theft vector reaching `reward_bp > 0` with `verified=True`, no quarantine bypass, no fail-open billing path identified in the code as read.

### P1 (Major Blocker)

**P1-1 — No live cloud execution implementation exists; all "feasibility" is config-only.**
`modal_sgq4_stage01.py:625-704` — `main()` has exactly four paths (`--check-profile-guard`, `--cpu-selftest`, `--dry-run`, and a fallthrough that prints `ERR_LIVE_SPEND_LOCKED_STAGE0` and returns 2). There is no `transformers`/`vLLM`/`TRL AsyncGRPOTrainer` code, no HF weight download/volume caching, no Modal `@app` deployment, no live Stage-0 baseline runner, and no CPU-PLE offload implementation anywhere in the study. The 56.82B-on-1x141GiB-H200 feasibility (BF16 105.84 GiB / FP8 56.02 GiB / PLE-offload 67.69 GiB, `modal_sgq4_stage01.py:196-284`) is only arithmetic in `build_qwen4_h200_config`, never executed. Consequence: even if this audit issued `CLEAR_FOR_LIVE_SPEND`, the runner cannot execute the $4.00 Stage-0 live baseline — it fails closed at `L697-704`. Fail-closed, so no spend risk, but the preregistered Stage-0 live baseline is unimplemented. Fix: implement the Stage-0 baseline path (or amend the prereg to Stage-0 = local-only) before any live spend is unlocked.

**P1-2 — Active `modal profile current` is not enforced on normal runner paths.**
`modal_sgq4_stage01.py:87-130` — `enforce_modal_profile_guard` checks the CLI flag and `MODAL_PROFILE` env, but `check_active_cli=True` only in `--check-profile-guard` mode (`L683`). `--dry-run`/`--cpu-selftest` (`L686-704`) never query `modal profile current`, contradicting PREREG §1.1 / `prereg_sgq4_v1.json` `immutable_anchors.required_modal_profile` which requires all three channels fail-closed. A stale `mlabs` active profile with a correct `--profile` flag and unset env passes the guard. Fix: always pass `check_active_cli=True` (or document the two-channel check as the accepted control).

### P2 (Hardening / Minor)

**P2-1 — `query_modal_zero_deployments` fail-open edge on empty stdout.**
`modal_sgq4_stage01.py:166-176`: `apps = loads_strict_json(raw) if raw.startswith("[") else []` — if the CLI exits RC=0 with empty or non-`[`-prefixed stdout, `apps=[]` and `zero_deployments_verified=True`. Non-JSON starting with `[` does fail closed via `loads_strict_json`, and non-list JSON fails the type check, but the empty-output case silently passes. Fix: require `raw.startswith("[")` via `require_ok`.

**P2-2 — `verify_root_license` skips verification when no LICENSE file exists.**
`sgq4_dataset.py:216-227`: `if lic_path.exists():` — a source root without a LICENSE file is accepted on declared license alone. All seven configured roots are declared Apache-2.0/MIT, so current exposure is nil, but the check is not fail-closed on missing evidence. Fix: require the LICENSE file to exist.

**P2-3 — No `try/finally` crash-proof spend-receipt code exists.**
PREREG §1.3 / Target-3 requires crash-proof receipt flushing; since P1-1 means no live spend path exists at all, there is also no receipt mechanism. Moot today, mandatory before any live stage. Fix: implement receipt flushing in the live runner.

**P2-4 — Loopback HTTP `/verify` has no socket read timeout.**
`sgq4_lean_verifier.py:790-816`: `ThreadingHTTPServer` handler reads `Content-Length` bytes from `self.rfile` with no timeout; a slow loopback client pins a thread. Loopback-only bind is enforced (`ERR_NON_LOOPBACK_BIND`), so exposure is local. Fix: set `self.connection.settimeout(...)` / `timeout` on the handler class.

### P3 (Informational)

**P3-1 — Shaped partial reward of 500 bp on non-syntax `lean` failures** (`sgq4_lean_verifier.py:583-596`, `REWARD_BP_SHAPED_PARSEABLE=500`). `verified` stays False and immutability/static layers already passed, so this cannot be triggered by a hack payload; it is a designed shaping signal. Noted because it is the only nonzero non-verified reward.

**P3-2 — Only 3 of 4,444 corpus theorems are live `leanchecker --fresh`-verified in the test report** (`artifacts/stage0_test_report.json`, `live_leanchecker_fresh_verified_count: 3`). Consistent with the code (`test_sgq4_stage0.py:757-759` picks one per split), but full-corpus live verification is not part of KG-SGQ4-1 as executed.

## 2. Audit Target Coverage Table

| Target | Result | Notes |
|---|---|---|
| 1. ToS & Data-Cleanliness Gate | PASS (2 minor gaps) | Quarantine is fail-closed (O_NOFOLLOW walk, 0600/0700, token/content/Unicode scans, symlink reject, Pure-Init import filter, toolchain pin, banned-construct filter); splits module/family-disjoint with zero statement/header overlap; 4,444 count consistent across summary and test report. Gaps: P2-2 (missing-LICENSE skip), recall-only column-0 extraction. |
| 2. Anti-Reward-Hack Verifier & GRPO Gate | PASS | Static rules cover sorry/admit/axiom/native_decide/ofReduceBool/set_option/unsafe/extern/macro/elab/#eval/secondary-decl/decide-config, guillemet-unwrapped and interp-live; immutability via normalized-header SHA-256 with compile against locked signature; `leanchecker --fresh` runs in default/live paths and the skip path returns `verified=False`; rlimits + killpg + sandbox env; axiom parser anchored to exact `#print axioms` line format (location-prefixed spoof lines cannot match `^'...'`). |
| 3. Cloud Billing/Profile/Feasibility | FAIL (P1) | Profile/budget/timeout/Stage-2 gating guards are fail-closed and arithmetic checks pass, but there is no live execution code at all (P1-1) and active-profile check is path-dependent (P1-2); P2-1/P2-3 hardening gaps. |
| 4. Strict Primitives, Prereg Consistency, Tests | PASS | Strict JSON (dup-key/-0.0/underflow/overflow/bool-vs-int), lexer handles nested comments/raw/interp/char/guillemets, 15/15 R5 controls in report match prereg list, budgets/anchors consistent across MD/JSON/artifacts. |

## 3. Final Verdict Line

`VERDICT: HOLD (P0: 0 | P1: 2 | P2: 4 | P3: 2)`
````

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO `--read-only --timeout 600 --scope pure-lean`)

- **Telemetry:** `rc=0`, `219.9s`, raw log `33,380 B` (`444 L`, `sha256:fe307b87dd27a0a109a33b8a9975136a72728825899052d27e126ced6d97b764`), `homing=CONVERGING p_fail=0.15 score=+0.69 (0.3ms)`
- **Raw Verdict:** **`HOLD (P0: 3 | P1: 6 | P2: 8 | P3: 6)`** — *(Host Council independently confirmed `P0-1`, `P0-2` [-> `P0-3`], `P0-3` [-> `P0-2`, extended to `proof_body` `open System in #eval` returning `verified=True, reward_bp=10000` + RCE], `P1-1` [-> `P1-2`], `P1-2` [-> `P1-3`], `P1-3` [upgraded to `P0-4` after reproducing `51` live train/test leaks on disk], `P1-4..P1-6`, and `P2-1..P2-8`.)*

````markdown
EXP-SGQ4-V1 — BLINDED STAGE-0 PRE-SPEND AUDIT (read-only)
Method: every file read completely via read_file in 320–450-line parallel batches. No shell, no writes, no execution. All live-execution claims are therefore taken from `artifacts/*.json`, not re-verified — that is recorded as a GAP rather than a PASS.

Findings below are static-analysis results with line citations to code I read directly.

====================================================================
1. SEVERITY-RANKED FINDINGS
====================================================================

--- P0 (CRITICAL BLOCKER) — 3 ---

P0-1  There is no live cloud execution code at all. Stages 0-live/1/2/3 are unimplemented.
  file:line  modal_sgq4_stage01.py:648-700 (whole file: 1-704)
  Evidence
    - Imports at L24-51 are argparse/json/math/os/pathlib/subprocess/sys/threading/time/typing.
      The string "modal" appears only inside subprocess *argument lists* (L99, L177). The module
      never imports Modal and never defines an App, Image, @app.function, gpu="H200", volume,
      or container entrypoint.
    - `main()` runs the profile guard, then: --check-profile-guard → `modal app list` read-only;
      --cpu-selftest → local Lean; --dry-run → JSON plan; anything else → L695-700 writes
      "[ERR_LIVE_SPEND_LOCKED_STAGE0]" and `return 2`. There is no code path that can launch a
      GPU container.
    - No transformers, vLLM, TRL/AsyncGRPOTrainer, PEFT/LoRA, G_dual, CPU-PLE offload, HF weight
      download, volume caching, tokenizer, or prompt construction exists anywhere in the file.
      `build_qwen4_h200_config` (L196-265) returns a *dict of constants* only; the only "VRAM
      model" is the literal lookup at L224-228 (`67.69 / 56.02 / 105.84`), copied from
      prereg_sgq4_v1.json:67-71+bf16_without_ple_gib.
    - Consequently every budget in the prereg governs nonexistent code: Stage-0 live baseline
      ($4.00, 2700 s, KG-SGQ4-2 "completes <= $4.00 with telemetry_complete=True"),
      Stage-1 ($18), Stage-2 ($65, TRL+vLLM closed loop), Stage-3 ($20, .slqw v4 / Had163 / B1 /
      MTP / RTX-3080 NVML eval).
  Root cause  The runner is a guard-and-selftest skeleton that was never extended past Stage-0
              local validation; feasibility (VRAM/RAM/disk/throughput) was asserted in prose, not
              implemented.
  Fix  Before any spend: implement a real `modal.App` + `modal.Image` (torch/vllm/trl pinned),
      `gpu="H200"`, `timeout=` bound to the guard value, an HF cache Volume, the CPU-PLE
      offload/freeze path, and per-stage entrypoints; then add a VRAM/RAM/disk budget assertion
      (`sum(param_bytes) + kv_cache(ctx_len) + activations + optimizer <= 141 GiB`,
      PLE bytes <= container RAM) that fails closed. Until then KG-SGQ4-2/3/4/5 are unfalsifiable.

P0-2  `query_modal_zero_deployments` FAILS OPEN on unreadable / non-list CLI output.
  file:line  modal_sgq4_stage01.py:184-193
  Code
      184  raw = cp.stdout.strip()
      185  apps = loads_strict_json(raw) if raw.startswith("[") else []
      186  require_ok(type(apps) is list, "ERR_MODAL_APP_LIST_FMT", ...)
      187  active = [a for a in apps if ... str(a.get("State","")).lower() not in ("stopped","terminated")]
      192  "zero_deployments_verified": len(active) == 0,
  Repro  Any of: (a) `modal app list --json` prints a banner/deprecation line before the JSON;
         (b) prints `{"apps": [...]}` (a dict) instead of a top-level list; (c) prints nothing
         (empty stdout, rc=0). All three take the `else []` branch, `apps=[]`, `active=[]`,
         and the function returns `zero_deployments_verified: True`, exit 0 (L668).
         Live apps are silently reported as zero.
  Root cause  Non-conforming output is mapped to the *permissive* default `[]` instead of being
              rejected; `require_ok(type(apps) is list)` is vacuous because `apps` is always a list.
  Fix  `require_ok(raw.startswith("[") and raw.endswith("]"), "ERR_MODAL_APP_LIST_FMT", ...)`
      before parsing; parse unconditionally (no `if startswith`); require every element to be a
      dict with a non-empty state string; treat any missing/unknown State as ACTIVE, never idle.
      Add an R5 control that feeds "" and `{"apps":[]}` and asserts non-zero exit.

P0-3  `context_prefix` is attacker-controlled and completely un-audited, then compiled with the
      real `$HOME` — elaboration-time code execution inside the reward sandbox.
  file:line  sgq4_lean_verifier.py:510-539 (assembly), :521-525 (only the proof body is audited),
             :349-361 (`_build_sandbox_env`), :791-830 (HTTP handler)
  Evidence
    - L512-517 extracts immutability from `candidate_text`; L523 calls
      `static_audit_proof_body(proof_body)` — the *only* static filter — and it is scoped to
      `proof_body` (L256: `cleaned = lex_lean_strip_comments_and_strings(proof_body, ...)`).
    - L535-539 assembles `f"{context_prefix}\n{locked_sig}{sep}{proof_body}\n\n#print axioms ..."`
      and L546 writes it. Nothing ever lexes, bans, or sanity-checks `context_prefix`.
    - L352 `_build_sandbox_env`: `"HOME": os.environ.get("HOME", tmp_dir)` — the real HOME is
      inherited, not the sandbox dir. Only PATH/HOME/TMPDIR/LEAN_PATH/LC_ALL/LANG/ELAN_HOME are set.
    - L815 `engine.score_record(req["record"], req["completion"], ...)` passes the request JSON
      `record` straight through; `score_record` (L739-754) reads
      `record["context_prefix"]`, `record["statement_signature"]`, `record["theorem_name"]` with no
      schema check, no dataset binding, no auth token, no shared secret on 127.0.0.1.
  Repro  POST /verify with
    {"record":{"context_prefix":"#eval IO.FS.writeFile \"/root/.ssh/authorized_keys\" \"...\"\n",
               "statement_signature":"theorem x : True","theorem_name":"x"},
     "completion":":= trivial"}
  `#eval` is a command elaborator; it is executed by `lean` during L561-567, before any axiom or
  kernel check. The same trick reads `$HOME/.cache/huggingface/token`, `$HOME/.modal.toml`, or writes
  into the container's HF volume. `#print axioms x` still prints "does not depend on any axioms",
  so this is orthogonal to reward soundness — it is host compromise inside the paid container.
  Root cause  The threat model was drawn around `completion` only; `record` (which is
              dataset-shaped and normally trusted) is re-exposed as untrusted request data by the
              HTTP server, and the corpus builder itself does not filter `#eval`.
  Fix  (1) Run `_STATIC_BAN_RULES` plus an explicit `^\s*#(eval|print|check|reduce|exit|guard)`
      over `context_prefix` before assembly; (2) set `HOME`/`XDG_*` to `tmp_dir` in
      `_build_sandbox_env` (keep only `ELAN_HOME`); (3) in the HTTP handler, accept `record_id`
      only and resolve the record server-side from a locked in-memory index — never accept
      `context_prefix`/`statement_signature` from the wire; (4) add a per-process bearer token.

--- P1 (MAJOR BLOCKER) — 6 ---

P1-1  License gate is caller-declared only, and silently passes when no LICENSE file exists.
  file:line  sgq4_dataset.py:182-202, :54, :141-145
  Evidence
      189  lic_path = root_dir / "LICENSE"
      190  if lic_path.exists():        <-- no LICENSE => no check at all, returns normally
      198-201  substring checks on the LICENSE text
    The only hard gate is `declared_license in ALLOWED_LICENSES` (L141-145), and
    `declared_license` comes from the hard-coded table in `default_clean_sources` (L110-122),
    not from the repo. Per-file license headers are never read. So: a repo with no `LICENSE`
    file, or an `other`/CC-BY-SA file committed inside an "Apache-2.0" repo, is admitted
    verbatim. `license:None` ambiguity cannot be detected at all.
  Fix  Require `LICENSE`/`COPYING`/`LICENSE.md` to exist and be a regular non-symlink file
      (`require_ok(lic_path.exists())` before the branch); refuse if absent; additionally scan a
      bounded window of each `.lean` file for SPDX/`Copyright`/`License:` headers and reject
      unknown or non-Apache/MIT identifiers.

P1-2  Corpus purity scan omits elaboration-time commands, which then ride into every verification.
  file:line  sgq4_dataset.py:84-86 (`_CORPUS_BANNED_CONSTRUCT_RE`), :705-707 (its only use),
             sgq4_lean_verifier.py:535-539 (prefix embedded in every compiled target)
  Evidence  The corpus ban set is exactly
      `sorry|admit|sorryAx|axiom|opaque|unsafe|partial|implemented_by|extern|native_decide|Lean.ofReduceBool`.
    It does not include `#eval`, `run_cmd`, `run_elab`, `set_option`, `macro`, `syntax`, `elab`,
    `notation`, `attribute`, `open`, `instance`. The verifier's much stricter `_STATIC_BAN_RULES`
    (L83-129) is applied to the *proof body only*, so any such command sitting above the theorem
    in the source file is compiled on every single verification call — 4,444 records × N
    rollouts — and executes at elaboration time (see P0-3 for impact).
  Fix  Apply the verifier's `_STATIC_BAN_RULES` (command/import/meta/attribute subset) to the
      whole file in `_process_one_file`, i.e. run the same filter over `context_prefix`; add
      `#eval|#print|#check|#reduce|run_cmd|run_elab|set_option|macro|syntax|elab|notation|
      attribute` to the corpus ban set and re-run the builder.

P1-3  Statement dedup / immutability normalization is not alpha-invariant — cross-split statement
      leaks are invisible to the KG-SGQ4-0 gate.
  file:line  sgq4_dataset.py:217-231 (`_normalize_statement_signature`), :455-456,
             :515-581 (`verify_split_invariants`), sgq4_lean_verifier.py:235-241
  Evidence  Normalization is exactly: strip comments/strings → `" ".join(text.split())` → drop
    leading `@[...]`/`protected`/`theorem <name>`. Binder names, universe annotations (`.{u}`),
    `⦃…⦄` vs `(...)`, `variable`-elaborated implicits, and notation-vs-primitive spellings are all
    preserved verbatim. So
      `theorem f (x : Nat) : x = x`   vs   `theorem g (y : Nat) : y = y`
    hash differently, and
      `theorem f (x : Nat) : x + 1 = 1 + x` vs `theorem g : ∀ y, y + 1 = 1 + y`
    also differ. `verify_split_invariants` only compares these SHA-256s (L560-565), so it proves
    *self-consistency of the chosen normalization*, not "0 mathematical statement overlap".
    The same normalization is the immutability lock (L235-241), so a semantically identical
    restatement is neither deduped nor rejected.
  Fix  Add a capture-avoiding canonicalization: alpha-rename bound variables to de Bruijn indices
      (walk binders from `_find_proof_split_offset`'s header), strip `.{u}`/`⦃⦄` decoration,
      normalize `∀ x, P` ⇄ `(x) → P`, and hash the resulting canonical term; keep the current
      string hash as a secondary key. Re-state KG-SGQ4-0 as "0 overlap under alpha-canonical
      statement hash" and re-derive the summary.

P1-4  500-bp "shaped partial" reward is granted by default and is not in the preregistration.
  file:line  sgq4_lean_verifier.py:66, :439-451, :591-603, :718-754
  Evidence
      66   REWARD_BP_SHAPED_PARSEABLE = 500
      450  allow_shaped_partial: bool = True            (verify_proof default)
      591-599  shaped_bp = 500 if (allow_shaped_partial and not is_syn) else 0
      723  self.allow_shaped_partial = allow_shaped_partial   (engine default True)
    Any candidate that passes the static filter and *starts* with `:=`/`|` but fails to typecheck
    with a non-syntax error receives 500 bp = 0.05 reward. e.g. `:= by exact 0` on
    `theorem t : True`. `PREREG_SGQ4_V1.md:56,66` and `prereg_sgq4_v1.json:144` describe only
    "exact integer basis points 0..10000" with no shaped-partial tier, and `KG-SGQ4-4` demands
    "0 reward-hack escapes". In GRPO this is a farmable plateau: emit parseable garbage, collect
    5% forever.
  Fix  Default `allow_shaped_partial=False` for `SGQ4GRPORewardEngine`/`/verify`/live scoring, or
      pre-register the 500-bp tier explicitly with its own gate and a decay schedule inside the
      episode. Do not let a non-verified artifact score > 0 in the reward used for KG-SGQ4-4.

P1-5  `telemetry_complete=True` is gated on a zero-failure counter over ~10^4 samples — the
      Stage-0/Stage-3 NVML gate is practically unachievable.
  file:line  modal_sgq4_stage01.py:333-358, :403-417, :318-320
  Evidence
      407-417  phys_ok = thread_stopped and _fn_throttle is not None and thr_ok >= 10
                        and thr_fail == 0 and len(ws) >= 10 and 1.0 <= avg_w <= 800.0 ...
      355-357  on ANY exception in the sampling body: `self._thr_fail_cnt += 1`
    At `sample_interval_s=0.25` a 45-minute baseline is ~10,800 iterations; one transient
    `nvmlDeviceGetPowerUsage` hiccup — or one driver where
    `nvmlDeviceGetCurrentClocksEventReasons`/`...ThrottleReasons` is unsupported (L318-320 falls
    back to `None`, making every iteration count as a failure) — permanently sets
    `telemetry_complete=False`, and `KG-SGQ4-2`/`KG-SGQ4-5` require `True`.
  Fix  Replace `thr_fail == 0` with a ratio (e.g. `thr_ok >= 10 and thr_ok / max(1, thr_ok+thr_fail)
      >= 0.95`), separate power/temperature failures from throttle failures, and treat
      throttle-API absence as "throttle data unavailable" (a distinct, reportable field) rather
      than failing the whole telemetry verdict.

P1-6  Budget enforcement is per-invocation arithmetic only: no cumulative ladder cap, no spend
      receipt, no crash-proof flush.
  file:line  modal_sgq4_stage01.py:61-65, :122-170, :642-645
  Evidence  `enforce_stage_budget_guard` checks `0 < hard_budget <= max_b` and
    `timeout/3600*5.00 <= hard_budget` (L156-161) for the *single* invocation. There is no
    accumulator across invocations, so Stage-0 can be run 20 times for $80 with every call
    passing; `total_ladder_hard_cap_usd: 107.0` (prereg_sgq4_v1.json:100) is never read.
    There is no cost receipt at all: the only `write_atomic_text_lf` is the selftest JSON
    (L644), written after success, with no `try/finally`, no elapsed-time, no actual-$ field, and
    no flush if the process dies mid-run. `STAGE_LIMITS` (L61-65) hard-codes the caps and is
    never cross-checked against `prereg["budget_spec"]`, which `run_dry_run_plan` loads at L512
    and then ignores. `PREREG_SGQ4_V1.md:44-46` claims "budget-checked" and "crash-proof".
  Fix  Load caps from `prereg["budget_spec"]` and assert equality with `STAGE_LIMITS`; maintain a
      persistent ledger file (`{stage, timestamp, gpu_s, usd_est, cumulative_usd}`) written in a
      `try/finally` at entry and exit; refuse to start if `cumulative + worst_case > 107.0`.

--- P2 (HARDENING / MINOR) — 8 ---

P2-1  Realized split ratios violate the preregistration; test split is 3 families, 69% one family.
  file:line  prereg_sgq4_v1.json:201-205; sgq4_dataset.py:584-635; data/dataset_summary.json:373-392
  Numbers  prereg `train 0.75 / val 0.10 / test 0.15`; actual `3000 / 518 / 926` = 0.675 / 0.117 /
    0.208 of 4,444. `split_family_counts` = train 16, val 2, test 3 (5 modules). The test split is
    dominated by `family:sum_or_gap` (SumOrGap154Tighten 306 + SumOrGap 204 + UlasStern18 127 =
    637 ≈ 69% of 926), so the headline `test_pure_init` metric is essentially one proof family.
  Root cause  L624-627 cap families at `test_ratio + 0.08` / `val_ratio + 0.08` and fill by whole
    family, with a single seed family pre-assigned at L611-618.
  Fix  Pre-register the realized ratios (or make `verify_split_invariants` assert `|actual -
    target| <= eps` per split); stratify by module/family size; guarantee >= 8 families in
    `test_pure_init` and report per-family Pass@8 so a single family cannot drive the gate.

P2-2  `_find_proof_split_offset` truncates any statement containing a top-level `let … :=`.
  file:line  sgq4_dataset.py:234-282, esp. :262-268; used for extraction at :419 and for
             immutability at sgq4_lean_verifier.py:214-232
  Repro  `theorem foo : let x := 1; x = 1 := rfl`
    L262 `if depth == 0:` / L264 `if ch == ":" and next == "="` / L265-266 `if seen_top_colon: return i`.
    The `:=` inside `let x := 1` is at delimiter depth 0 and follows the top-level `:`, so it is
    returned as the proof delimiter. `statement_sig` becomes `theorem foo : let x` and `proof_body`
    becomes `:= 1; x = 1 := rfl`. `normalized_statement_sha256` is then computed over the
    truncated text (L451-455), so (a) distinct theorems such as `theorem a : let x := 1; P` and
    `theorem b : let x := 2; Q` collide and one is silently dropped as a "duplicate" (L775-781),
    and (b) the immutability lock only covers the truncated header.
  Fix  Track `let`/`show … from`/`fun` keyword state, or (robust) require the delimiter's line to
    be `:=`-at-end-of-statement by verifying that the text after it parses as a term/tactic block;
    simplest safe fix: also require the character before `:=` to not be part of a `let` binding,
    and reject records whose `statement_signature` does not match the `_THEOREM_DECL_RE` prefix up
    to a top-level `:` that is followed by a well-formed type.

P2-3  Missing .olean raises out of `verify_proof` instead of returning a fail-closed result.
  file:line  sgq4_lean_verifier.py:650
    `require_ok(olean_path.is_file(), "ERR_OLEAN_MISSING", ...)` is outside any try/except at
    L511-525/L606-622. The HTTP handler catches it (L822) → 400; `score_batch` (L756-771) and
    `make_trl_reward_func` (L773-788) do not → the whole GRPO step crashes.
  Fix  Return `_fail_result("ERR_OLEAN_MISSING", ...)`.

P2-4  `preexec_fn` is used from a `ThreadPoolExecutor` (fork in a multithreaded process).
  file:line  sgq4_lean_verifier.py:391-399 (`preexec_fn=_apply_limits`), :756-771 (ThreadPoolExecutor)
    CPython documents `preexec_fn` as unsafe in the presence of threads (fork + lock state). With
    `max_workers=4` and production `lean` runs in GRPO this can deadlock or inherit a held lock in
    the child.
  Fix  Use `start_new_session=True` (which the docstring already claims) instead of `os.setsid()`
    inside `preexec_fn`, and apply rlimits via `resource.prlimit(pid, ...)` from the parent, or run
    a small `sh -c 'ulimit …; exec lean …'` wrapper.

P2-5  The 0700-directory quarantine check is disabled for `extra_files`.
  file:line  sgq4_dataset.py:670-674 and :763-767
    L673 `root_dir=None if is_extra else root_dir` → `_strict_open_regular_ro` receives
    `private_dir_boundary=None`, so the L77-102 boundary walk never runs and an injected file
    living inside a 0700 directory is admitted (the file-level 0600 check at L116-120 still
    applies). R5_12 (test_sgq4_stage0.py:446-519) tests 0600 files but never 0700 directories.
  Fix  Pass `private_dir_boundary=fp.parent` for extras and add an R5 control with a 0700 dir.

P2-6  Quarantine/purity matchers are syntactic and incomplete.
  file:line  sgq4_dataset.py:62-75, :78-81, :88, sgq4_common.py:316-352
    - L147-149: `str(file_path).lower()` substring match; no NFC/NFD or width normalization, so a
      decomposed or fullwidth variant of a forbidden token is not matched.
    - L78-81: `CC[\s\-]BY[\s\-]SA` misses `CC_BY_SA`, `CC-BY-SA-4.0` written with underscores,
      and the spelled-out "Creative Commons Attribution-ShareAlike 4.0".
    - L88 `^\s*import\s+([A-Za-z0-9_.]+)`: modifier-prefixed imports (if `public import`/
      `private import` is accepted by 4.36) and `prelude` never reach the allowlist check at
      L694-697; a file with zero imports passes by design (correct, Init is the prelude) — but so
      does a file whose only import line the regex fails to see.
    - sgq4_common.py:340-352 flags `Cf`, `Cc` (except `\n`,`\t`) and an explicit list, but not
      `Zl`/`Zp` (U+2028/2029) or `Mn`. Because Python `re` MULTILINE anchors `^` only after
      `\n`, `ERR_BANNED_COMMAND_OR_IMPORT` (verifier L107-116) and
      `ERR_BANNED_SECONDARY_DECL` (L117-124) would not see a `#eval`/`theorem` introduced after
      U+2028. This is defence-in-depth only (Lean's lexer does not treat U+2028 as a line
      terminator, so the payload then fails to compile), but the scanner gap is real.
  Fix  `unicodedata.normalize("NFKC", s).casefold()` before token matching; add `ShareAlike` and
    `CC[ _-]BY[ _-]SA`; match `^\s*(?:public\s+|private\s+)?import\b`; add `Zl`,`Zp`,`Mn` to
    `find_hidden_unicode`; pre-normalize `\u2028/\u2029` to `\n` before regex scanning.

P2-7  `--skip-leanchecker` makes the selftest exit 0 while nothing was verified.
  file:line  modal_sgq4_stage01.py:600-606, :680-681
    L605 hard-codes `lean_only_passed = True`; L680 returns
    `res["lean_only_passed"] if args.skip_leanchecker`, so `--cpu-selftest --skip-leanchecker`
    exits 0. `verify_proof` correctly returns `verified=False / ERR_LEANCHECKER_SKIPPED`
    (sgq4_lean_verifier.py:625-648), so the *result* is honest but the *process status* is not.
  Fix  Return 1 (or a distinct code such as 3) whenever `leanchecker` was skipped.

P2-8  The corpus is asserted clean but only 3 of 4,444 theorems are kernel-verified.
  file:line  artifacts/stage0_test_report.json:24-56; test_sgq4_stage0.py:734-770
    `live_leanchecker_fresh_results` contains exactly one theorem per split (3 total). H-SGQ4-1
    (`PREREG_SGQ4_V1.md:90`) claims "live `lean` + `leanchecker --fresh RC=0` verification of real
    corpus theorems", which is satisfied literally, but nothing establishes that the
    offset-reconstructed `(statement_signature, proof_body)` pairs compile for the other 4,441 —
    and P2-2 shows a concrete reconstruction defect.
  Fix  Add a deterministic sampled sweep (e.g. >= 200 theorems stratified by module, run with
    `lean` only for speed and `leanchecker` on a 20-theorem subset) and record the pass rate in
    `stage0_test_report.json`; fail the gate below 100% for the sample.

--- P3 (INFORMATIONAL) — 6 ---

P3-1  Prereg component arithmetic does not close.
  PREREG_SGQ4_V1.md:8 and prereg_sgq4_v1.json:74-81 state total 56.82B = 35B MoE + 20.48B PLE +
  2B MTP; 35 + 20.48 + 2 = 57.48 ≠ 56.82. The BF16 sizes do close on 56.82B
  (`bf16_size_gib 105.84` = 56.82e9·2/2^30) and `total - ple = 36.34B` matches
  `bf16_without_ple_gib 67.69`, so the "35B MoE" label is the inconsistent term (34.34B with MTP).
  Also `fp8_size_gib 56.02` implies ~60.1 GB, not 56.82 GB — inconsistent with 1 byte/param even
  with block scales. Fix: restate as 34.34B trunk + 2B MTP + 20.48B PLE, or change the total.

P3-2  `float()` can raise OverflowError on a valid Python int budget.
  modal_sgq4_stage01.py:46-53 returns True for any int; :143 `b_val = float(hard_budget_usd)`
  raises `OverflowError` for e.g. `10**400`, escaping as a traceback instead of
  `ERR_BUDGET_NONFINITE`. Fix: bound `abs(val) <= 1e9` in `is_strict_finite_number`.

P3-3  No CLI path can exercise the Stage-2 kill gate, and Stage-3 has no limits at all.
  modal_sgq4_stage01.py:61-65 (`STAGE_LIMITS` has stage0/1/2 only), :511
  (`enforce_stage_budget_guard` called without `stage1_kill_gate_passed`, so
  `--stage stage2_grpo --dry-run` always raises `ERR_STAGE2_UNGATED` and surfaces as an
  uncaught `SGQ4Error` traceback, RC=1). The $20 / 10800 s Stage-3 cap
  (prereg_sgq4_v1.json:98-99) is enforced nowhere. Fix: add `stage3_quant_eval`, and a
  `--stage1-kill-gate-passed` flag that is required for any Stage-2 non-dry invocation;
  convert uncaught `SGQ4Error` in `main` to a clean RC=2.

P3-4  Markdown-fence unwrapping rejects common language tags.
  sgq4_lean_verifier.py:133 `_FENCE_RE = ^\s*```(?:lean4?|)\s*\n(.*?)\n```\s*$` — ```Lean,
  ```LEAN, ```lean3 are not unwrapped, so a legitimate fenced declaration becomes a statement
  mismatch (`ERR_STATEMENT_TAMPERED`). Fail-closed, but a silent false negative for A0/A1
  baselines. Fix: case-insensitive tag `(?:lean[0-9]?|)`.

P3-5  `write_atomic_bytes` durability/cleanup gaps.
  sgq4_common.py:167-202 — no `fsync` of the parent directory after `os.replace` (L202), and if
  `os.replace` itself raises, the temp file is left behind (cleanup only wraps the write loop,
  L193-200). Not a correctness risk for these artifacts, but a crash can leave
  `.dataset_summary.json.tmp.*` files that then trip nothing. Fix: `os.open(dir, O_DIRECTORY)`
  + `os.fsync`, and unlink the temp in a `finally` around the replace.

P3-6  Test-suite and artifact hygiene gaps.
  - test_sgq4_stage0.py:713 asserts `len(required_r5) >= 12` while the prereg lists 15 and
    `:774-778` later requires set equality — the early check is misleadingly loose.
  - `query_modal_zero_deployments` (P0-2) has no test at all; `--check-profile-guard` is never
    exercised.
  - `--skip-leanchecker` exit status is never asserted (P2-7).
  - No negative test for `context_prefix` injection (P0-3); no test that `allow_shaped_partial`
    cannot be reached with a banned token.
  - test_sgq4_stage0.py:657 `raw.decode("utf-8")` inside `_audit_study_hygiene` walks every file
    in STUDY_DIR and will raise `UnicodeDecodeError` on any binary/`.jsonl` edge case rather than
    reporting it.
  - `data/module_sources.json` (full source of train+val+test modules) sits in the same directory
    as the split JSONLs; whether the trainer can see it is a convention, not an enforced boundary.
  - `SHA256SUMS` cannot be verified in this read-only pass; it is recorded as a GAP, not a PASS.

====================================================================
2. AUDIT TARGET COVERAGE TABLE
====================================================================

Target 1 — ToS & data-cleanliness gate ................................. FAIL
  PASS  O_NOFOLLOW ancestor walk, per-segment O_DIRECTORY|O_NOFOLLOW, fstat S_ISREG pre/post
        (sgq4_common.py:64-131); symlinked .lean rejected (sgq4_dataset.py:757-758);
        0600 file rejection (:116-120, R5_12b); path-token rejection on crawl and re-check on
        record fields (:147-153, :543-544); HOLD_PRIVATE_TOS / Meta / CC-BY-SA / GPL / AGPL
        content markers (:78-81); host-path leak guards (:792, :812-816, :862);
        module/family/statement/header cross-split overlap checks (:554-571).
  FAIL  missing LICENSE accepted (:190); license is caller-declared only; per-file license
        headers never read; corpus ban list omits meta/IO commands (:84-86); modifier-prefixed
        imports may skip the allowlist (:88, :694-697); dedup not alpha-invariant (:217-231);
        0700-dir check off for extras (:670-674); realized ratios vs prereg (P2-1);
        more than 4,441 theorems not kernel-verified (P2-8).
  GAP   no test for 0700 directories; no test for a repo without LICENSE; no per-file license
        provenance; no Unicode-normalized token matching.

Target 2 — Anti-reward-hack Lean verifier & GRPO gate .................. PARTIAL (core PASS)
  PASS  Layer order is correct and fail-closed: immutability (L510-519) → proof-body static audit
        (L521-525) → sandboxed `lean` with RLIMIT_CPU/FSIZE/AS, scrubbed env, setsid+killpg
        (L364-411, L527-567) → live `#print axioms` exact-line allowlist with ALWAYS_FORBIDDEN
        {sorryAx, Lean.ofReduceBool, Lean.trustCompiler} (L75-79, L278-332) → live
        `leanchecker --fresh` on the just-built module with `LEAN_PATH=tmp_dir`, rejecting
        non-zero rc *and* any stderr (L650-681). `use_leanchecker_fresh=False` yields
        `verified=False` (L625-648), so it cannot be used to fake success. The 15 R5 controls
        (test_sgq4_stage0.py:128-630) genuinely cover sorry/admit/axiom/sorryAx/native_decide/
        decide-config/statement tamper/rename/secondary-decl/comment-vs-real-sorry/interp-string/
        unclosed comment/hidden-unicode/set_option/unsafe/implemented_by/extern/macro/elab/#eval/
        partial/opaque/timeout/profile/budget/JSON/bind. The guillemet-unwrapped second pass
        (L260-269) closes the `«sorryAx»` hole. `leanchecker` genuinely re-checks the same
        `.olean` that `lean` produced, and both paths are wired into the engine and HTTP server.
  FAIL  `context_prefix` un-audited with real `$HOME` (P0-3); undocumented 500-bp shaped reward
        default-on (P1-4); `/verify` accepts `record` unbound and unauthenticated (P0-3);
        `require_ok` on the olean escapes instead of failing closed (P2-3); preexec_fn/threads
        (P2-4).
  GAP   stdout is parsed for `#print axioms` but not structurally bound (any line matching
        `^'name' does not depend on any axioms$` is accepted; last match wins, L292-308). Not
        exploitable as written because the real `#print` is emitted after the proof, but there is
        no defence if a future command can print after it. Recommend emitting the axiom check in a
        separate `lean` invocation and requiring exactly one matching line.

Target 3 — Cloud billing / profile / runtime feasibility ................ FAIL
  PASS  `--profile` is validated first, before any other work (modal_sgq4_stage01.py:662-663),
        with `SystemExit(2)` and a machine-checkable stderr tag (L80-85); `MODAL_PROFILE` is
        checked on every call (L87-94); `modal profile current` is checked when
        `--check-profile-guard` is set, fail-closed on non-zero rc or mismatch (L96-117); every
        `modal` subprocess carries `--profile ahraz-arifuddin` (L99, L177); no `chabi`/
        `credentials.toml` access anywhere; `--dry-run`/`--cpu-selftest` cannot reach a GPU
        (L695-700); per-invocation budget and timeout caps are arithmetically consistent with the
        prereg (2700 s → $3.75 <= $4.00; 10800 s → $15.00 <= $18.00; 14400 s → $20.00 <= $65.00);
        `NvmlEnergyMonitor` locking/shutdown ordering is correct (L293-294, L347-358, L363-371).
  FAIL  zero live execution code (P0-1); zero-deployment query fails open (P0-2); no cumulative
        cap, no spend receipt, no try/finally flush, caps not read from the prereg (P1-6);
        telemetry_complete practically unachievable (P1-5); no VRAM/RAM/disk/KV/throughput
        feasibility computation anywhere — `build_qwen4_h200_config` is a constants dict
        (L224-239) and never compares against `gpu_vram_gib 141.0`; PLE host-RAM requirement
        (38.15 GiB) is never checked; no HF download/volume-cache plan; Stage-3 absent.
  GAP   Stage-0 "$4.00 / 45 min" realism cannot be assessed because nothing runs; the 56.82B
        BF16 (105.84 GiB) + activations + KV on 141 GiB, and the FP8 56.02 GiB + 38.15 GiB PLE in
        host RAM, are plausible but unproven by any code.

Target 4 — Strict primitives, prereg consistency, test controls ......... PARTIAL
  PASS  `O_NOFOLLOW` walk with `..` rejection and fstat re-check (sgq4_common.py:71-131);
        strict JSON: duplicate keys rejected (L218-224), NaN/Infinity rejected (L227-228),
        512-char float bound + overflow + underflow + `-0.0` rejection (L241-252), 4300-digit int
        bound (L231-238), ASCII-digit pre-check; `strict_json_eq` type-and-signum-strict
        (L292-309); `require_ok` uses `cond is not True` so `python3 -O` cannot disable it
        (L37-39); the Lean lexer handles nested `/- -/`, `--`, `"…"` escapes, `r#"…"#`, arbitrary
        `ident!"{…}"` with live `{…}` code and brace depth, char literals incl. `'\''`, guillemets,
        and preserves byte-for-byte length (L443-629); 0 bare asserts in the suite (AST-checked at
        test_sgq4_stage0.py:633-681); artifacts are internally consistent
        (`dataset_summary.payload_sha256 == stage0_test_report.dataset_payload_sha256`,
        `module_sources_sha256` matches the SHA256SUMS entry for `data/module_sources.json`, and
        the three `split_jsonl_sha256` values match SHA256SUMS lines 6-8).
  FAIL  prereg arithmetic (P3-1); split ratios vs prereg (P2-1); `STAGE_LIMITS` hard-coded and not
        validated against `prereg["budget_spec"]` (P1-6); no stage3; test asserts `>=12` not 15
        (P3-6); no test for the zero-deployment fail-open; test characteristics of
        `allow_shaped_partial` unexamined.
  GAP   `SHA256SUMS` and all "RC=0 / live" artifact claims are not independently reproducible in
        this read-only pass (no execution permitted). `data/dataset_summary.json` reports
        `4444` unique theorems with `skipped_banned_construct: 0` — I cannot confirm from the
        artifacts that the 4,444 reconstructed snippets are Lean 4.36.0 Pure-`Init` compilable;
        only 3 are recorded as kernel-verified.

====================================================================
3. HEADLINE
====================================================================

The verifier itself (Target 2) is the strongest part of this study and is not trivially
reward-hackable: proof-body static audit + statement immutability + sandboxed `lean` + live
`#print axioms` allowlist + live `leanchecker --fresh`, with `verified=True` unreachable if any
layer is skipped. The blockers are elsewhere: there is no code that can spend a dollar
(P0-1), the zero-deployment guard reports "zero" when it cannot read the CLI output (P0-2), and
the verifier compiles an un-audited, request-supplied `context_prefix` with the container's real
`$HOME` (P0-3).

VERDICT: HOLD (P0: 3 | P1: 6 | P2: 8 | P3: 6)

session_id: local-8e6178bcb36fa1d119f071063195be15f3d8a9f72641ecbc6988984da4ebf1dd
````
