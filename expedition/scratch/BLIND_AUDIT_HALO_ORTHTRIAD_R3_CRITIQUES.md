# Blinded 2-Architecture Non-Claude Audit Critiques: HALO `OrthTriad` Pre-Spend R3 (`2026-12-05`)

- **Audit Scope:** Pre-spend R3 delta & closure blinded 2-architecture non-Claude audit (`SOP-11` / `SOP-11b` / `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r3_audit/snap`, `0` `.git`/`chabi/*`/`__pycache__` files in snapshot, `PYTHONDONTWRITEBYTECODE=1`, deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Audited Targets (R3 Delta vs R2 `ea47ba15` / `0b9d790f`):**
  1. `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ d18c3e7193ff130e21d2d0cc279f700c7f75b543`)
  2. `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 1cc83218478bf1d1881efdcb612b6b1977aeefa0`)
  3. `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R3_RECEIPT.md` (`sha256:52e742be26bc819497d5baea94980d474c0407d791b6d0617916663e3abe7571`)
  4. `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:1f31542f6cbaea4240c85848a89b9597026346cc2f1404021e8ead7c7c0ae63b`)
  5. Upstream interface ground truth mounted read-only in snapshot: `ref/tools/halo_client.py`, `ref/halo_upstream/cli.py`, `ref/halo_upstream/scripts/training/{sft.py,preference/dpo.py,grpo/offline.py}`.
- **Prompt Blindness Verification:** Both blinded prompts (`PROMPT_R3_AUDIT.md`, `PROMPT_R3_AUDIT_MUSE.md`) passed `rg -in` zero-hit scan (`CLEAN (0 hits)`) for all reviewer model names, vendor names, model tiers, and CLI harness names; `ext_worker_run.py --dry-run` confirmed `route=PASS h4=PASS` for all launchers.
- **External CLI Quota Fallback Provenance (`profiles/council-router.md`):**
  - Attempt 1A (`qwen` CLI -> `qwen4-max`, `--read-only --timeout 900`): executed `52` read-only tool calls (`47` `read_file`, `4` `grep_search`, `1` `glob`) over `534.5s` then terminated with `rc=1` on upstream monthly token-plan quota exhaustion (`HTTP 429 insufficient_quota`, resets `2026-12-17 16:00 UTC`; `0` verdict emitted).
  - Attempt 1B (`opencode` CLI -> `opencode-go/glm-5.3`, `--read-only --timeout 540`): terminated in `2.1s` (`rc=1`) on upstream monthly Go usage limit (`HTTP 429 GoUsageLimitError`).
  - Completed Panel A (`muse` CLI -> `muse-wonder-full-1.0`, Read-Only) + Completed Panel B (`vibe` CLI -> `mistral-large-4-0`, Read-Only): **two distinct non-Claude architectures & distinct CLI harnesses**, both `rc=0`, both unanimously returning **`BLOCK_SPEND`**.

---

## 1. Panel A — `muse` CLI (`muse-wonder-full-1.0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli muse --read-only --thinking low --timeout 360` (`muse exec --json --disable-approval --trust-workspace --workspace <snap> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never`, single-agent header, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=256.0s`, `6` model calls, `26` read-only tool results (`0` write/shell/subagent calls), `homing=CONVERGING p_fail=0.14 score=+0.72`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 4 | P2: 5`)
- *(Note: absolute snapshot path prefix inside markdown links normalized to `<snap>/` strictly for host-path hygiene; all findings, line numbers, and text verbatim.)*

### Verbatim Output

# 1. Verdict

**`BLOCK_SPEND` — `P0: 0 | P1: 4 | P2: 5`**

R3 genuinely replaces the R2 stubs with real wiring and closes the named R2 PDF bypasses, but the live paths still (a) crash or mis-resolve paths against the verified upstream CLI semantics, (b) run training *before and outside* the P441/P440/budget gates they claim enforce spend, and (c) retain an aggregate-inflation DoS in the airlock. Do not authorize Modal, Meta, or White Circle spend yet.

# 2. R2 Closure Matrix

| ID | Status | Evidence |
| :--- | :---: | :--- |
| P1-1 | **PARTIAL** | Real image/mounts/volumes/secret/timeouts/dispatch exist ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:754), [modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:814), [launch_meta_ft_orthtriad.py](<snap>/wc-spec/scripts/launch_meta_ft_orthtriad.py:215)), but see P1-1a/1b/1c below |
| P1-2 | **PARTIAL** | Tokens extended ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:101)), NUL/`#00` blocked ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:881)), streams bounded-inflated + re-scanned ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:808)); aggregate DoS remains (P1-2a) |
| P2-1 | CLOSED | UTF-16 BOM scan ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:720)), strict UTF-8 on non-stream PDF bytes ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:926)); residual P2-4 below |
| P2-2 | CLOSED | All `Cc` except `\t\n\r` blocked ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:906)) |
| P2-3 | CLOSED | NFKD strip + confusable skeleton ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:186), [stage_meta_dec9_dryrun.py](<snap>/wc-spec/scripts/stage_meta_dec9_dryrun.py:108)); printable-ASCII `model_id` guard ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1196)) |
| P2-4 | CLOSED | `resolve_repo_experiment_dataset` relative-`experiments/` + `resolve().is_relative_to` confinement ([stage_meta_dec9_dryrun.py](<snap>/wc-spec/scripts/stage_meta_dec9_dryrun.py:122)), used by launcher ([launch_meta_ft_orthtriad.py](<snap>/wc-spec/scripts/launch_meta_ft_orthtriad.py:164)) |
| P2-5 | CLOSED | `(source_id, receipt_sha256)` pair/mapping binding with `hmac.compare_digest`, bare-string registry rejected ([oracle_lock_p435_p438.py](<snap>/wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py:1032)) |
| P2-6 | CLOSED | `_DECL_START_RE` includes `example\|axiom\|opaque\|instance` + `unsafe\|partial` ([oracle_lock_p435_p438.py](<snap>/wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py:127)); [VerifyAxioms.lean](<snap>/wc-spec/experiments/dec05_orthtriad_oracle_lock/VerifyAxioms.lean:1) is imports + 38 `#print axioms` only |
| P2-7 | CLOSED | Recursive whitespace-only rejection ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1158)), enforced at ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1230)); minor residual in P2-5 below |

# 3. Findings

## P1

**P1-1a — Meta launcher cannot satisfy upstream `--root` semantics; live run crashes on dataset resolution.**
[launch_meta_ft_orthtriad.py](<snap>/wc-spec/scripts/launch_meta_ft_orthtriad.py:219) runs `halo launch <method> <rel_cfg>` with `cwd=REPO_ROOT` (wc-spec) and, by default, no `--root` ([launch_meta_ft_orthtriad.py](<snap>/wc-spec/scripts/launch_meta_ft_orthtriad.py:114)). Upstream `halo launch` resolves the config, then `os.chdir(root)` to the **Halo checkout** root before exec ([cli.py](<snap>/ref/halo_upstream/cli.py:216), [cli.py](<snap>/ref/halo_upstream/cli.py:307)), and its own docstring states relative paths *in the config* resolve against that root, not the caller's cwd ([cli.py](<snap>/ref/halo_upstream/cli.py:277)). All three recipes carry wc-spec-relative datasets (e.g. [sft_lora_muse_glimmer_30b.yaml](<snap>/wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml:11), [dpo_muse_glimmer_30b.yaml](<snap>/wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml:8), [offline_grpo_muse_glimmer_30b.yaml](<snap>/wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/offline_grpo_muse_glimmer_30b.yaml:8)) plus Halo-root-relative `chat_template: jinja-templates/...` ([sft_lora_muse_glimmer_30b.yaml](<snap>/wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml:50)).
*Trace:* default `--root` (Halo) → datasets sought as `<halo-root>/experiments/meta_sam31_...` → not found in `load_script_datasets` ([offline.py](<snap>/ref/halo_upstream/scripts/training/grpo/offline.py:99), [dpo.py](<snap>/ref/halo_upstream/scripts/training/preference/dpo.py:52)). Passing `--halo-root <wc-spec>` instead makes `training_methods(root)` index `<wc-spec>/scripts/training` → empty → `no methods found under ... is --root a Halo checkout?` ([cli.py](<snap>/ref/halo_upstream/cli.py:187)). No `--root` value works. The launch plan's "run from wc-spec root" instruction ([HALO_ORTHTRIAD_LAUNCH_PLAN.md](<snap>/docs/HALO_ORTHTRIAD_LAUNCH_PLAN.md:60)) contradicts the upstream contract.
*Impact:* every Run-1 live recipe fails after environment allocation; mocked-`subprocess.run` tests cannot see this. *Fix:* emit a staging copy of each YAML with absolute dataset (and template/output) paths, or run with `--root=<halo>` plus absolute paths throughout; add a non-mocked `halo launch ... --dry_run` integration check against the real CLI.

**P1-1b — Modal container points writable caches at a read-only volume.**
The scale cache is mounted read-only ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:754), [modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:797)), yet both the image env ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:762)) and the training subprocess env ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:552)) force `HF_HOME`, `UV_CACHE_DIR`, and `TRITON_CACHE_DIR` under `/wc_cache/...`.
*Trace:* training start → Triton compiles a kernel / HF takes a cache lock or downloads `google/gemma-4-31B-it` → write to RO mount → `OSError: Read-only file system` → run dies on a billed H200. This also overrides any sane image defaults, so a pre-populated cache does not save it (locks/scratch still write).
*Fix:* point `HF_HOME`/`TRITON_CACHE_DIR`/`UV_CACHE_DIR` at the RW volume (`/opti_vol/...`) or container tmpfs; reserve `/wc_cache` for read-only inputs only.

**P1-1c — Training executes before, and outside, the P441/P440/budget gates; spend caps are post-hoc or unread.**
In the Modal stage, the full `halo launch grpo/offline` subprocess runs at step 6 ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:536)); only *after it exits 0* does any P441/P440 evaluation happen, on one synthetic rollout (`[[20,20,20,20]]`, `uncertainty_bps=5000`) plus a synthetic `[[1]*16]*16` dyadic episode ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:571)). The Modal spend check is likewise computed after the money is spent ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:595)), and the training subprocess env carries no budget variable at all. In the Meta launcher the only budget signal to the child is env `HALO_MAX_BUDGET_USD` ([launch_meta_ft_orthtriad.py](<snap>/wc-spec/scripts/launch_meta_ft_orthtriad.py:209)), which nothing in the upstream CLI/training scripts reads ([cli.py](<snap>/ref/halo_upstream/cli.py:207) only maps rollout-backend env); the actual enforcement is a pre-flight estimate comparison ([launch_meta_ft_orthtriad.py](<snap>/wc-spec/scripts/launch_meta_ft_orthtriad.py:151)) plus wall-clock timeout. This contradicts the receipt's "exact `--max-budget-usd 28.00` cap" enforcement claim ([HALO_TRIAD_HOTFIX_R3_RECEIPT.md](<snap>/docs/HALO_TRIAD_HOTFIX_R3_RECEIPT.md:19)).
*Impact:* a runaway or misconfigured training job burns the full timeout (up to 8 h GPU / full API credit) with no gate able to stop it; P441 failure after training discards the receipt, not the spend. *Fix:* gate *before* launch (probe + P441 pre-flight on real rollout descriptors), enforce spend inside the loop (per-step callback / wrapper that kills the subprocess at cap), and drop or relabel the synthetic post-hoc episode.

**P1-2a — Airlock has no aggregate inflation/stream budget: exponential CPU DoS within the 10 MiB cap.**
Per-stream inflation is capped at 1 MiB ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:55)) and nesting depth at 4 ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:56)), but `_scan_raw_pdf_threats` inflates *every* `stream...endstream` block and recursively rescans, with no stream-count or total-inflated-bytes budget ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:808)).
*Counterexample:* a 10 MiB Zone-B file of ~350k minimal zlib streams (≈30 B each), each inflating to just under 1 MiB of clean ASCII → ≈350 GiB of inflated bytes, each then fed char-by-char through `_scan_text_hidden_unicode` + NFKC + recursive re-scan ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:822)). Nesting (1 MiB inflated layer containing ~30k streams, depth ≤ 4) makes the blow-up multiplicative across levels. The gate that fronts live ingestion can be pinned for hours by a single allowed-size artifact.
*Fix:* thread a shared budget object through recursion: cap total inflated bytes (e.g. ≤ max_bytes), total streams, and total scanned chars across all depths; fail closed with `ERR_ZONE_B_PDF_STREAM_BOMB`.

## P2

**P2-1 — `probe_readonly` budget argument conflates stage cap with the $500 pool.** [modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:470) passes the *stage* cap ($45/$200/$100) as `budget_usd`; upstream computes `remaining = budget − spent_30d` ([halo_client.py](<snap>/ref/tools/halo_client.py:534)). After pilot+smoke spending ≥ $100 in 30 days, `coentry2-3h` falsely aborts with `ERR_HALO_BUDGET_EXCEEDED` — inside an already-billed GPU container. *Fix:* probe against $500 and compare `spent + stage_cap ≤ 500` explicitly.

**P2-2 — Modal live path loses work and logs on failure; datasets/volumes never preflight-checked.** Training runs with `capture_output=True` for up to 8 h (entire log buffered in RAM, discarded on failure) ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:562)); the RW volume is committed only on full success ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:636)), so a post-training gate failure (see P1-1c) can lose an 8 h checkpoint. Neither dry-run nor live code checks that `/wc_cache/corpus_stage3/...` / `corpus_coentry2/...` ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:96)) exist, and the RO volume is `from_name` without `create_if_missing` ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:754)) — first live invocation discovers any absence at GPU prices. *Fix:* stream logs to the RW volume, commit in a `finally`, and existence-check datasets + volumes in pre-flight.

**P2-3 — zlib `unused_data` tail and second gzip members escape text/hidden-Unicode scanning.** Inflated bytes get the full hidden-Unicode scan, but the post-EOF tail is only passed to `_scan_raw_pdf_threats` (token/NUL checks), never `_scan_text_hidden_unicode` ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:830)); a tail of `safe\x1b[31mFAKE_OK` therefore bypasses the P2-2 `Cc` block, and a second concatenated gzip member is scanned only in compressed form. *Fix:* treat any non-whitespace `unused_data` as a new stream body: inflate-or-reject, then apply the same UTF-8 + hidden-Unicode scan.

**P2-4 — `#XX` decoding capped at 4 passes; UTF-16 scan truncates at 4096 B and uses `errors="replace"`.** `_decode_pdf_hex_escapes` stops after 4 passes and only the raw and final views are token-scanned ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:674)), so a 5-deep encoding (each `#` itself encoded as `#23`) yields a still-escaped final view that matches no active token — a residual against any downstream consumer that iteratively decodes (a conforming PDF parser decodes once, hence P2, not P1). `_scan_pdf_utf16_boms` silently truncates spans at 4096 bytes and decodes with `errors="replace"` ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:731)), contrary to the receipt's "0 `errors="replace"`" phrasing ([HALO_TRIAD_HOTFIX_R3_RECEIPT.md](<snap>/docs/HALO_TRIAD_HOTFIX_R3_RECEIPT.md:21)); downstream NUL/strict-UTF-8 checks catch most such payloads. *Fix:* decode until fixpoint with a pass cap that *rejects* on exhaustion if escapes remain; scan full UTF-16 spans with strict decoding.

**P2-5 — P441 limiter paces a virtual clock by default; falsy scalars count as substantive policy.** The engine constructs `PacedWhiteCircleGate` with no clock/sleep fns ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:2142)), so `ExactTokenBucketLimiter` "sleeps" by advancing a virtual counter, not wall time ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1092)); the only real ≤5 ev/s pacing in the live path is `HaloClient`'s own bucket ([halo_client.py](<snap>/ref/tools/halo_client.py:726)) — a single point the recipe doesn't own. Separately, `_is_substantive_policy_value` returns `True` for any non-string/container scalar ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1168)), so `{"name":"p","rule":0}` or `"enabled": False` satisfies the P2-7 substantive-rule requirement. *Fix:* wire real `time.monotonic`/`time.sleep` (as Fractions) in live construction; treat `False`/`0` as non-substantive or require a recognized rule key.

# 4. Verified Clean Surfaces

- **HaloClient contract usage (Modal):** constructor (`key_file=None`, env-key fallback), `probe_readonly(budget_usd=...)` shape (`auth_verified`, `models_and_h4.h4_audit.h4_zero_claude_pass`, `credits.remaining_micros`, `operational_catches`), and the 4-tuple `check_event(event, environment_id, run_id, external_session_id, role, inline_policies)` adapter all match the reference signatures ([halo_client.py](<snap>/ref/tools/halo_client.py:381), [halo_client.py](<snap>/ref/tools/halo_client.py:620), [halo_client.py](<snap>/ref/tools/halo_client.py:710) vs [modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:337), [modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:402)).
- **`halo launch` method names & argv shape:** `sft`, `preference/dpo`, `grpo/offline` correspond to real `scripts/training` entrypoints with `__main__` guards ([sft.py](<snap>/ref/halo_upstream/scripts/training/sft.py:294), [dpo.py](<snap>/ref/halo_upstream/scripts/training/preference/dpo.py:37), [offline.py](<snap>/ref/halo_upstream/scripts/training/grpo/offline.py:84)); `--max_steps=/--output_dir=/--report_to=` post-config overrides are an explicitly supported upstream pattern ([cli.py](<snap>/ref/halo_upstream/cli.py:275)). The Modal recipe uses absolute dataset/output paths, avoiding P1-1a.
- **Modal structure other than P1-1b/P2-2:** stage-matched timeouts, secret name/required key, RO/RW volume split, mount targets vs `PYTHONPATH` (`/opt/orthtriad/{src,scripts,tools}`), and per-stage remote fns are internally consistent ([modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:34), [modal_halo_orthtriad_h200.py](<snap>/wc-opti/scripts/modal_halo_orthtriad_h200.py:759)).
- **R2 PDF bypasses specifically named are closed:** `/EmbeddedFiles|/EF|/Filespec|/AcroForm|/ObjStm…` across raw/decoded/NUL-stripped views, `/Flate\x00Decode` / `/Flate#00Decode` / `/F` / `/Fl`, non-zero `%PDF-` polyglots, unmatched streams, and non-zlib/binary streams under a filter token all fail closed ([orthtriad_qsi_gate.py](<snap>/wc-opti/src/wc_opti/orthtriad_qsi_gate.py:760)). Fake in-payload `endstream`, filter arrays, octal/comment name-splitting, and ASCII85/Hex/LZW/DCT filters were traced and hit fail-closed branches. The only remaining stream findings are the DoS (P1-2a) and tail gaps (P2-3, P2-4).
- **P2-1…P2-7 mechanisms** as itemized in the matrix, including strict-ancestor `O_DIRECTORY|O_NOFOLLOW` reads ([oracle_lock_p435_p438.py](<snap>/wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py:212)), HMAC+registry receipt verification in both gates, exact-`Fraction` budget arithmetic in both stagers ([stage_meta_dec9_dryrun.py](<snap>/wc-spec/scripts/stage_meta_dec9_dryrun.py:311), [stage_halo_dec13_dryrun.py](<snap>/wc-opti/scripts/stage_halo_dec13_dryrun.py:236)), and the 38-theorem bundle/`SHA256SUMS` pinning ([SHA256SUMS](<snap>/wc-spec/experiments/dec05_orthtriad_oracle_lock/SHA256SUMS:1), [stage_halo_dec13_dryrun.py](<snap>/wc-opti/scripts/stage_halo_dec13_dryrun.py:56)). Doc command lines and stage names in [HALO_ORTHTRIAD_LAUNCH_PLAN.md](<snap>/docs/HALO_ORTHTRIAD_LAUNCH_PLAN.md:40) otherwise match the launchers' actual flags.

**Bottom line:** fix P1-1a (absolute-path staging + real-CLI dry-run), P1-1b (writable cache dirs), P1-1c (gate and budget *inside* the spend loop), and P1-2a (aggregate airlock budgets), then re-audit.

---

## 2. Panel B — `vibe` CLI (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`vibe --workdir <snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file`, blinded prompt `0` hits)
- **Telemetry:** `rc=0`, `elapsed=228.9s`, `13` assistant turns (`read_file` only, `0` bash/write), `homing=ORBITING p_fail=0.20 score=+0.59`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 0`)

### Verbatim Output

All surfaces read and cross-checked. Compiling the final audit report.

---

# Blinded R3 Delta Pre-Spend Audit — Final Report

## 1. Verdict

**`BLOCK_SPEND`** — `P0: 0 | P1: 1 | P2: 0`

One P1 DoS defect exists in the Zone-B airlock (nested zip-bomb amplification). Per the decision rule, any P1 blocks live spend.

## 2. R2 Closure Matrix

| R2 ID | Status | Evidence |
| :--- | :---: | :--- |
| P1-1 Live Execution Wiring | CLOSED | `wc-opti/scripts/modal_halo_orthtriad_h200.py:80-79` (real image `public.ecr.aws/whitecircle/halo:hopper-1.3.0`), `:81-84` (volume names/mounts, `wc-spec-scale-cache:ro` / `wc-opti-cache:rw`), `:85` (`whitecircle-halo-api` secret, `required_keys=["WHITECIRCLE_API_KEY"]`), stage timeouts 3600/10800/28800 (`:89,101,113` + `@app.function` decorators), live dispatch `make_halo_live_dispatcher` → `HaloClient.check_event` matches `ref/tools/halo_client.py:680-706` signature exactly; `probe_readonly(budget_usd=...)` matches `ref/tools/halo_client.py:609-676` return shape (`auth_verified`, `credits.remaining_micros`, `models_and_h4.h4_audit`, `operational_catches`). `halo launch <method> <config> --field=value` matches `ref/halo_upstream/cli.py:262-330` (extra args forwarded as config overrides via `ctx.args`). `wc-spec/scripts/launch_meta_ft_orthtriad.py:57-59` (`ALLOWED_HALO_METHODS`), `:196-230` real `subprocess.run` under `--live --confirm-live-spend` with `HALO_MAX_BUDGET_USD`, timeout, rc check. Method inference matches all 3 YAMLs. |
| P1-2 Zone-B Airlock | CLOSED (with P1 DoS caveat — see F-1) | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:99-109` (extended token/filter regexes incl. `/EmbeddedFiles`, `/EF`, `/Filespec`, `/AcroForm`, `/ObjStm`, `/F`, `/Fl`), NUL/`#00` rejection pre/post `#XX` decode (`:873-890`), bounded 1 MiB inflate + recursive re-scan (`:690-721`, `:760-830`). All R2 payloads reproduced as R5 controls 45-52. |
| P2-1 UTF-16 BOM / strict UTF-8 | CLOSED | `:737-770` `_scan_pdf_utf16_boms`; `:924-931` zero `errors="replace"` strict decode. |
| P2-2 Cc control block | CLOSED | `:826-836` `cat == "Cc" and ch not in {"\t","\n","\r"}`. |
| P2-3 H4 confusable hardening | CLOSED | `:144-186` `_H4_CONFUSABLE_MAP` + NFKD strip in `_contains_forbidden_claude` (`:189-200`); printable-ASCII `model_id` guard `:1196-1201`; mirrored in `stage_meta_dec9_dryrun.py:67-111`. |
| P2-4 experiments/ confinement | CLOSED | `stage_meta_dec9_dryrun.py:113-134` `resolve_repo_experiment_dataset` (rejects absolute, `..`, non-`experiments/`; `is_relative_to` checks); enforced in `launch_meta_ft_orthtriad.py:162-165`. |
| P2-5 (source_id, receipt_sha256) binding | CLOSED | `oracle_lock_p435_p438.py:1033-1052` Mapping/pair forms with `hmac.compare_digest`, bare strings → `ERR_P435_G6_UNBOUND_REGISTRY`. |
| P2-6 `_DECL_START_RE` families | CLOSED | `oracle_lock_p435_p438.py:128-131` includes `example|axiom|opaque|instance` + `unsafe|partial`. |
| P2-7 whitespace-only policies | CLOSED | `orthtriad_qsi_gate.py:1161-1171` `_is_substantive_policy_value` recursive; wired at `:1229`. |

## 3. Findings

### F-1 — P1 — Nested zip-bomb amplification (unbounded aggregate CPU) in Zone-B airlock
- **File:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:690-721` (`_bounded_inflate_zlib`), `:755-830` (`_scan_raw_pdf_threats` stream loop), `:835-843` (`_scan_text_hidden_unicode` recursion), depth cap `MAX_ZONE_B_STREAM_DEPTH = 4` at `:56`.
- **Exploit trace:** The 1 MiB cap is **per-stream only**; there is no aggregate inflation budget and no per-file stream count limit. Input is capped at 10 MiB (`MAX_ZONE_B_BYTES`, `:55`). A crafted ≤10 MiB PDF containing ~10,000 `stream...endstream` blocks, each a ~1 KB zlib stream inflating to exactly 1 MiB, passes the per-stream cap. Each inflated payload is recursively re-scanned (`:782-800`) *and* per-character scanned in Python (`:835-843`). Depth 1 alone = ~10 GiB inflated + ~10^10 Python-level char iterations (hours of CPU). Because each 1 MiB inflated payload can itself embed ~1,000 more 1 KB bomb streams, nesting to the depth-4 cap yields ~10^13 inflated bytes of work — effectively unbounded CPU while memory stays bounded. Any Zone-B artifact (≤10 MiB) submitted to `inspect_bytes` triggers this.
- **Impact on live spend:** The airlock is the gate that every live recipe/rollout payload passes through in `execute_live_h200_rlvr_stage` (recipe at `modal_halo_orthtriad_h200.py:517-520`) and in `launch_meta_ft_orthtriad.py:168-171`. A hostile or corrupted dataset/PDF stalls the pre-spend gate indefinitely — a DoS vector on the spend-authorization path.
- **Minimal fix:** add a cumulative inflation budget per `inspect_bytes` call (e.g. total inflated bytes ≤ 4×`max_bytes`, tracked via a mutable counter threaded through `_depth` recursion), and/or cap stream count per file; reject when either is exceeded.

## 4. Verified Clean Surfaces

- **P1-1 wiring truth check:** container image, local mounts (`/opt/orthtriad/{src,scripts,tools,oracle_lock}`) vs `PYTHONPATH` (`modal_halo_orthtriad_h200.py:761-770`), RO/RW volume mount paths, secret name/env lookup, stage→function dispatch with matched timeouts, `HaloClient` constructor/method signatures and return shapes all match `ref/tools/halo_client.py` and `ref/halo_upstream/cli.py`; `halo launch METHOD CONFIG [--field=value...]` argv construction is CLI-conformant in both launchers; budget caps (`ERR_RECIPE_EXCEEDS_BUDGET_CAP`, `ERR_HALO_BUDGET_CAP_EXCEEDED`, `ERR_MODAL_WALLCLOCK_CAP_EXCEEDED`), teardown (`commit_volume_fn`), and fail-closed rc/timeout handling all present.
- **YAML recipes:** all three `halo_ft_meta/*.yaml` datasets are relative `experiments/...` paths; method inference (`sft` / `preference/dpo` / `grpo/offline`) matches file names and discriminating keys.
- **P2 closures:** all seven verified in source with negative controls present in R5 suites (57/57 and 30/30 claimed; control code inspected in diff).
- **Receipts/hygiene:** `SHA256SUMS` files consistent with `EXPECTED_LEAN_SHAS` and receipt digests; `VerifyAxioms.lean` contains only imports + `#print axioms` (38 lines, zero local decls); strict-ancestor `O_DIRECTORY|O_NOFOLLOW` opens and lstat-only secret checks intact; exact-Q P440/P441 math uses `Fraction` only with `hmac.compare_digest` receipt checks.
