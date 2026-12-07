# Blinded 2-Architecture Non-Claude Audit Critiques: HALO `OrthTriad` Pre-Spend R2 (`2026-12-05`)

- **Audit Scope:** Pre-spend R2 delta & closure blinded 2-arch non-Claude audit (`SOP-11` / `SOP-11b` / `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_orthtriad_r2_audit/snap`, `0` `chabi/*` files in snapshot, `PYTHONDONTWRITEBYTECODE=1`, deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Audited Targets (R2 Delta vs R1 `9e7342ab` / `14613ef6`):**
  1. `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 0b9d790f97299eee3c55d80b008c1c51f23ff5eb`)
  2. `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ ea47ba15439fcd0bccf029617ef66e4ce532055d`)
  3. `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:1a212d5ea94be28a01973c81fcc836fa238ec5a87549983a048b2ff5f5ad52e5`)
  4. `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R2_RECEIPT.md` (`sha256:2dfa679b3ade0eb267a80f7f0b3680c2b8b4aec58ba80973aa42ce88ff05f275`)
- **Prompt Blindness Verification:** Single shared blinded prompt (`PROMPT_R2_AUDIT.md`) passed `rg -in` zero-hit scan (`CLEAN (0 hits)`) for all reviewer model names, vendor names, model tiers, and CLI harness names; `ext_worker_run.py --dry-run` confirmed `route=PASS h4=PASS` for both launchers.

---

## 1. Panel A — `qwen` CLI (`qwen4-max`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`)
- **Telemetry:** `rc=0`, `elapsed=547.2s`, `7` assistant turns, `40` tool calls (`33` `read_file`, `5` `grep_search`, `2` `glob`), `homing=ORBITING p_fail=0.19`
- **Raw Verdict:** **`BLOCK_LIVE_SPEND`** (`P0: 0 | P1: 2 | P2: 6`)

### Verbatim Output

I have completed a full static read of every manifest file plus targeted line-number verification. All evidence is gathered; here is the audit report.

---

# Adversarial Pre-Spend R2 Delta & Closure Audit — HALO `OrthTriad`

**Method note:** Plan-mode, read-only. I verified by exhaustive static reading of all manifest files + manual exact-`Q`/integer math proofs + cross-file digest/count reconciliation. I did **not** execute pytest/Lean/Modal (no shell permitted); "CLOSED" below means the code + tests + receipts are present, internally consistent, and mathematically sound on inspection, not that I re-ran them.

## 1. Verdict

**`BLOCK_LIVE_SPEND`**  —  **`P0: 0 | P1: 2 | P2: 6`**

Two blocking residuals: (a) the Modal H200 **live path is a no-op stub with broken container wiring** (so the "live spend" being authorized does not run the claimed safety-gated training), and (b) the Zone-B PDF airlock **omits the `/EmbeddedFiles` / `/EF` embedded-file vector** (a concrete bypass of the `P0-1` control). Everything else in R1 is genuinely closed.

## 2. R1 Closure Matrix

| ID | Status | Evidence (`file:line`) |
|---|---|---|
| **P0-1** | **PARTIAL** | `orthtriad_qsi_gate.py:99` active-token alternation lacks `embeddedfiles`/`ef`; `:670-671` PDF Unicode scan uses `errors="replace"` (UTF-16BE blind). Core `#XX`/polyglot/Flate/NFKC/HMAC closed & R5-tested. |
| **P1-1** | CLOSED | `exact_hill_sat` `gate.py:221` = `floor(2Kx²/(K²+x²))` ≡ Lean `hillSat` (`MultiChannelQSIContraction.lean:387`); T4 `W/δ/k/K=5` bit-exact (`lean:1150-1205`), `rho_inf=4/7`, `min_slack=6`. |
| **P1-2** | CLOSED | `gate.py:1142/1154/1196` ln/exp/t² bounds provably conservative in-domain (proof §4); `df≥3` enforced; table matches true `t²` to 4 dp. |
| **P1-3** | CLOSED | `oracle_lock_p435_p438.py:70-100` `(?<![.\w])` unanchored scans; `open…in axiom/opaque/partial/import Lean`, `;opaque`, `decide(config:=)`, nested comments/raw/interp strings all caught (27 R5). |
| **P1-4** | CLOSED | `stage_halo_dec13_dryrun.py:236-256` unconditional `ERR_LEAN_BUNDLE_MISSING` + 7/7 SHA; test `test_orthtriad_qsi_gate.py:300` missing-dir → fail-closed. |
| **P1-5** | CLOSED | `__init__.py:113-127` PEP 562 `__getattr__`, sibling-export binding, pure-stdlib; `OptiFlags` eager, 0 GPU imports on gate path. |
| **P1-6** | CLOSED | `gate.py:133-138` NFKC+lower+substring+collapsed; `claude_3_5_sonnet`/`anthropic_v1`/fullwidth blocked (R5). Homoglyph residual → new P2-C. |
| **P1-7** | CLOSED | `gate.py:905-940` non-empty str `policy_ids`, non-empty Mapping `inline_policies` w/ substantive rule; `({},)`/`(None,)`/`("",…)` rejected. |
| **P1-8** | **OPEN** | Dry-run + YAML flags closed, but `modal_halo_orthtriad_h200.py:261-277` live remote = stub; `launch_meta_ft_orthtriad.py:112-140` `--live` never launches. See P1-A. |
| **P1-9** | CLOSED | Counts reconciled: 9 suites/44 R5/13 pytest (wc-opti), 27 R5/6 pytest (wc-spec), 80/80; `SHA256SUMS`↔`STAGE1_VERDICT`↔receipt digests match. (Git commit SHAs not verifiable from snapshot.) |
| **P2-1** | CLOSED | `verify_orthtriad_oracle_lock.py:5` docstring "27 R5". |
| **P2-2** | CLOSED | `11/600=1.83%≤2.5%` in verifier S9 + README. |
| **P2-3** | CLOSED | `oracle…py:150-162` `-0.0`/`1e-999`/`1e999` rejected, `0.00`/`0.0E0` accepted. |
| **P2-4** | CLOSED | `gate.py:1560-1566` `early_stops_safe` only if `stopped_early`; test `:262` final-ckpt→`full_evals_completed`. |
| **P2-5** | CLOSED | `gate.py:1418` `hi_idx` exact integer ceiling. |
| **P2-6** | CLOSED | `gate.py:840-895` strict `(t-1,t]` window, `capacity≤max(1,rate)`, `rate<1`, `ERR_HALO_CLOCK_STALLED`. |
| **P2-7** | CLOSED | `gate.py:1708-1790` all args + `live_network` + budget checked before mutation; test `:270` counters stay 0. |
| **P2-8** | CLOSED | `gate.py:1775-1781` `ERR_HALO_BUDGET_CAP_EXCEEDED` spend ledger; R5 `:960`. |
| **P2-9** | CLOSED | `gate.py:1850/1908` ablation voids `contraction_certified`; test `:283`. |
| **P2-10** | CLOSED | `gate.py:592/700-745` per-instance `os.urandom(32)` HMAC + registry + `compare_digest`; G6 `oracle…py:985`. Minor source_id note → P2-E. |
| **P2-11** | CLOSED | `gate.py:104-127/647-659` NFKC + Hangul fillers + bidi/invisible set. UTF-16BE-in-PDF residual → P2-A. |
| **P2-12** | CLOSED | `oracle…py:200-235`, `gate.py:746-793`, both stagers: root-walk `O_DIRECTORY\|O_NOFOLLOW` + leaf `O_NOFOLLOW`, `lstat`-only secrets, `exc.strerror` sanitized. |
| **P2-13** | CLOSED | `oracle…py:913-925` `q_raw<-60`→`ERR_G5_QSAFE_OVERFLOW`; both-sign bound check `:940-950`. |
| **P2-14** | CLOSED | `oracle…py:875-885` G4 basename-only; G3 VerifyAxioms imports-all + 0 local decls. `example` gap → P2-F. |
| **P2-15** | CLOSED | diff removes `(hD:D≤D)`/`have _:=hD` from `gershgorin_row_geom` (`lean:988`). |
| **P2-16** | CLOSED | `verify_orthtriad_runtime.py:150-165` `total_runs=80`, `unique_digests=1`. |

## 3. New / Remaining Findings

### P0 — none.

### P1-A — Modal H200 "live" path is a stub; authorizing spend buys a no-op / broken container (`P1-8` OPEN)
- **Where:** `wc-opti/scripts/modal_halo_orthtriad_h200.py:261-277` (`run_orthtriad_h200_remote`), `:137` (`live_network=False` hard-coded), `:220` (HaloClient only existence-checked), `:280-296` (`modal_main`).
- **Evidence / counterexample:** The `@app.function(gpu="H200", timeout=3600)` body only calls `build_wired_orthtriad_engine(...)` and returns `{"status":"READY_FOR_LIVE_RLVR"}`. It performs **zero** training, eval, GPU work, or White Circle API calls; `HaloClient` is never imported/invoked. `build_wired_orthtriad_engine` always sets `live_network=False`, and `evaluate_rollout` (`gate.py:1767`) *refuses* live dispatch — so **no code path anywhere makes a live API call**. Additionally: no `image=`/`mounts=` → the container lacks `torch` and the repo `src/`, so top-level `from wc_opti import OptiFlags` / `from stage_halo_dec13_dryrun import …` raise `ImportError` on dispatch; `timeout=3600` (1 h) < the 8 h `flagship1-8h` stage. `launch_meta_ft_orthtriad.py:112-140` `--live` likewise only validates and emits `container_command` — it never executes `halo train`. The P1-8 test (`test_orthtriad_qsi_gate.py:307`) exercises **only** `run_orthtriad_modal_dryrun`, never the remote/live branch.
- **Impact on live spend:** `modal run … --live-modal --confirm-live-spend` either crashes (missing deps) or bills an H200 (~$4.54/h) for a container that runs no safety-gated training. The receipt's "wired … into ONE executable runner" / "live P441×P440 RLVR" is not delivered; the certified safety loop never gates any real workload.
- **Minimal fix:** Implement the remote worker (mount/copy `src` + a torch image, re-verify Lean bundle + secret hygiene in-container, run the actual train/eval loop through `OrthTriadSafetyEngine`/`P441`/`P440` + a real `HaloClient`), set `timeout` per stage, and add a live-path test. Until then, keep live spend blocked.

### P1-B — Zone-B airlock misses `/EmbeddedFiles` / `/EF` (residual `P0-1` bypass)
- **Where:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:99` (`_PDF_ACTIVE_TOKEN_RE`), applied at `:615-644`.
- **Exploit (concrete):** the alternation has `embeddedfile(?![a-z0-9_])`; the real PDF name-tree key is **`/EmbeddedFiles`** (trailing `s` fails the lookahead) and the filespec stream key **`/EF`** is absent. An uncompressed embedded-attachment PDF clears the airlock:
  ```
  %PDF-1.7
  1 0 obj<</Type/Catalog/Names<</EmbeddedFiles<</Names[(p.html) 2 0 R]>>>>>>endobj
  2 0 obj<</Type/Filespec/F(p.html)/EF<</F 3 0 R>>>>endobj
  3 0 obj<</Length 38>>stream
  <html><script>alert(1)</script></html>
  endstream endobj
  ```
  No active token matches, no `/FlateDecode` (uncompressed), `%PDF-` at offset 0, no hidden Unicode → `cleared=True`. A Zone-A consumer that extracts/opens attachments gets active HTML/JS.
- **Impact:** bypasses the primary Zone-B active-content control the Co-Entry/Meta PDF spend relies on. Rated P1 (not P0) because it needs attachment extraction, not auto-exec on open like `/OpenAction/JavaScript` (which *is* blocked).
- **Minimal fix:** extend the alternation with `embeddedfiles|ef|filespec` (or reject any PDF carrying an embedded-file name tree / filespec `/EF`).

### P2 (hardening residuals)
- **P2-A — UTF-16BE / invalid-UTF-8 hidden Unicode inside `%PDF-`** (`gate.py:670-671`): PDF text is decoded `utf-8, errors="replace"`; a UTF-16BE RLO (`FE FF 20 2E`) becomes `U+FFFD` + `" ."`, evading the hidden-Unicode scan. *Fix:* detect BOM/decode UTF-16 or reject non-UTF-8 PDF text bytes.
- **P2-B — Cc controls not screened** (`gate.py:104`): `_HIDDEN_UNICODE_CATS={Cf,Mn,Mc,Me}` omits C0 `Cc` (U+0001–0008/000E–001F) → log/terminal-injection residual in text payloads. *Fix:* add `Cc` (allow `\t\n\r`).
- **P2-C — H4 confusable homoglyphs** (`gate.py:133-138`): NFKC does not fold Cyrillic/Greek confusables (`сlaude` passes). Low risk: such IDs don't resolve to real Claude models. *Fix:* optional confusable skeleton fold.
- **P2-D — launcher dataset paths not repo-confined** (`launch_meta_ft_orthtriad.py:96`): `REPO_ROOT / rel_ds` with an absolute `rel_ds` escapes the repo (hash/size oracle read; `..` is blocked). *Fix:* require `rel_ds` relative + resolved-under-root.
- **P2-E — G6 `trusted_receipts` path doesn't bind `source_id`** (`oracle…py:1031-1038`): a genuinely-issued receipt hash can be re-presented under a different `source_id` (HMAC path binds it; registry path doesn't). *Fix:* store/compare `(source_id, receipt_sha256)`.
- **P2-F — VerifyAxioms "0 local decls" check omits `example`** (`oracle…py:127`): `_DECL_START_RE` lacks `example`/`axiom`/`opaque`; escape-hatch scan + G4 SHA-pinning mitigate, so defense-in-depth only. *Fix:* add `example` to the decl regex.

## 4. Verified Clean Surfaces
- **Lean↔Python parity is bit-exact:** `hillSat`/`divFloor` and `T4_concrete_d4_witnesses` (`W`, `δ=(4,4,4,4)`, `k=(10,10,10,10)`, `K=5`) match; `rho_inf=4/7`, `min_slack=6`, 80/80 permutation×Split-K zero-drift, `gershgorin_row_geom` vestigial hypothesis removed.
- **Exact-`Q` P440 math is sound:** `_exact_q_ln_upper` (alternating-series upper, `x≥1`), `_exact_q_exp_upper` (`u⁵/60` dominates the dropped tail for `u≤½`, monotone squaring), and the Student-`t²` closed-form are provably conservative on the used domain `alpha_tail≤¼`, `df≥3`; table entries match true `t²` to 4 dp; 0 floats / 0 `ast.Div` across the 13 audited symbols.
- **Fail-closed spend/pacing gate:** `evaluate_rollout` validates args + `live_network` + budget **before** any mutation; strict `(t-1,t]` ≤5 ev/s sliding window with clock-stall detection; `policy_ids`/`inline_policies` strictly validated; ablation voids contraction certification.
- **Airlock authenticity & TOCTOU hygiene:** per-instance random HMAC-SHA256 + registry + constant-time compare reject self-consistent forgeries; root-walk `O_DIRECTORY|O_NOFOLLOW` + leaf `O_NOFOLLOW` + `fstat` regular + byte-cap; secrets checked via `lstat` only, errors sanitized to `strerror`.
- **Receipt/count integrity:** 9 suites/44 R5/13 pytest (wc-opti) and 27 R5/6 pytest (wc-spec) reconcile with test methods and `STAGE1_VERDICT` payloads; all 7 Lean pins + `SHA256SUMS` + plan digests are mutually consistent; exact-`Q` budget math ($21.50/$28, $60.88/$212, $345/$500, 40/3→160/3) checks out.

**Bottom line:** R1's formal/runtime/scanner hardening is real and largely closed, but do **not** authorize live spend until **P1-A** (live Modal/launch wiring is a stub) and **P1-B** (`/EmbeddedFiles` airlock bypass) are fixed and re-verified.

---

## 2. Panel B — `vibe` CLI (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Telemetry:** `rc=0`, `elapsed=94.3s`, `6` assistant turns, `31` `read_file` effects (`0` bash/write), `homing=ORBITING p_fail=0.19`
- **Raw Verdict:** **`BLOCK_LIVE_SPEND`** (`P0: 0 | P1: 1 | P2: 1`)

### Verbatim Output

All 5 batches read (15 turns total, within limit). Compiling the final audit report.

---

# R2 Delta & Closure Audit — Final Report

## 1. Verdict: `BLOCK_LIVE_SPEND` — `P0: 0 | P1: 1 | P2: 1`

One new P1 (live-wiring stub in the Modal H200 live path) blocks authorization of live GPU/API spend. All Round-1 findings are otherwise genuinely closed in code.

## 2. R1 Closure Matrix

| ID | Status | Justification |
|---|---|---|
| P0-1 | CLOSED | `orthtriad_qsi_gate.py:582-700` — iterative `#XX` decode (4 passes), 4 scan variants (raw/decoded/NUL-stripped), offset-independent token scan, polyglot `%PDF-` at offset>0 rejected, `/FlateDecode` rejected on offset-0 PDFs, hidden-Unicode+NFKC scan also on PDFs; 8 R5_P0_1 controls in `verify_orthtriad_runtime.py:826-870` |
| P1-1 | CLOSED | `exact_hill_sat` = `exact_div_floor(2*K*x², K²+x²)` matches `MultiChannelQSIContraction.lean:387 hillSat` verbatim; T4 witness (W, δ=(4,4,4,4), k=(10,10,10,10), K=5) matches Lean `witnessW_evade/Delta/K_hill`; Suite 3 runs 80/80 |
| P1-2 | CLOSED | `df>=3` enforced (`ERR_DYADIC_SMALL_DF`), exact-Q table + closed-form fallback, 0 floats/0 `ast.Div` enforced by AST audit; see P2 note below on fallback constant |
| P1-3 | CLOSED | Escape-hatch regexes are unanchored over lexed `cleaned_src`; `open ... in axiom/opaque/partial/import Lean` and `;`-joined decls all caught by R5 controls (`oracle_lock_p435_p438.py:1215-1240`) |
| P1-4 | CLOSED | `stage_halo_dec13_dryrun.py:236-256` unconditional fail-closed dir + `VerifyAxioms.lean` + 7/7 SHA check, gated into receipt |
| P1-5 | CLOSED | `wc_opti/__init__.py:118-127` PEP 562 lazy `__getattr__` with sibling-export binding and `__all__`; no eager heavy imports |
| P1-6 | CLOSED | `_contains_forbidden_claude` NFKC+substring+collapsed used in all 4 sites; H4 R5 controls present |
| P1-7 | CLOSED | `P441CascadeConfig.validate` (`orthtriad_qsi_gate.py:940-985`) rejects blank IDs, `None`, `{}`, non-str; requires ≥1 substantive rule |
| P1-8 | **PARTIAL** | Dry-run paths and YAMLs fully wired and consistent, but the Modal **live** remote function is a stub — see Finding 1 |
| P1-9 | CLOSED | Plan §1 counts/digests match `SHA256SUMS` files and receipt §3 verbatim |
| P2-1..P2-16 | CLOSED | Each verified in code: docstring counts, `_strict_parse_float` (-0.0/1e-999), `early_stops_safe` semantics, `hi_idx` ceiling, sliding-window `<=5` in `(t-1,t]` with clock-stall recheck, pre-mutation live_network/budget checks, budget ledger, ablation voiding, HMAC+registry (`compare_digest`, `os.urandom(32)` key), NFKC/Hangul/bidi set, strict-ancestor `O_DIRECTORY|O_NOFOLLOW` opens, `q_safe<-60` clamp, G4 traversal/G3 decl checks, Lean `gershgorin_row_geom` clean, Suite 3 `total_runs=80` |

## 3. New / Remaining Findings

**P1 — Live Modal H200 path is a wiring stub.**
- `file:line`: `wc-opti/scripts/modal_halo_orthtriad_h200.py:262-280` (`run_orthtriad_h200_remote`), reached from `modal_main` live branch (`:296-303`).
- Evidence: the `@app.function(gpu="H200")` remote function only calls `build_wired_orthtriad_engine`, checks `policy_ids` non-empty, and returns `{"status": "READY_FOR_LIVE_RLVR"}`. There is no training loop, no RLVR rollout loop, no `HaloClient` invocation, no White Circle `/api/events` dispatch, and no runtime P441/P440 enforcement during actual work. The launch plan §3 and receipt P1-8 claim a "wired live H200 + P441 + P440 launch".
- Impact: `--live-modal --confirm-live-spend` would spend real H200 GPU budget on a container that performs no training/eval — the documented live wiring does not exist.
- Minimal fix: implement the actual remote training/RLVR loop inside `run_orthtriad_h200_remote` (or fail closed with `ERR_LIVE_PATH_NOT_IMPLEMENTED` until it exists).

**P2 — Closed-form Student-t² fallback constant is theoretically non-universal (latent, not exploitable in shipped config).**
- `file:line`: `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1155-1170` (`_exact_q_student_t_sq_upper` fallback, constant `2df/(5(df-1))`).
- Evidence: for `df>5` this constant is `< 1/2`, while `P(T_df ≥ 0) = 1/2` forces any tail-bound constant of the form `C·(1+x²/df)^(-(df-1)/2)` to satisfy `C ≥ 1/2`. The bound is nonetheless conservative on the enforced domain (`alpha_tail ≤ 1/4` ⇒ true `t² ≤ ~0.59 < 1`, and the code clamps `bound_q ≥ 1`), and all alpha-tails actually used by `DyadicTwoWayConfig` (1/80, 1/160, 1/320, …) hit the exact table, never the fallback.
- Impact: none on the shipped configuration; latent risk only if a custom off-table `alpha_tail` with large `df` is ever admitted.
- Minimal fix: replace the constant with `max(1/2, 2df/(5(df-1)))`.

## 4. Verified Clean Surfaces

- **Zone-B Airlock (P0-1):** byte-level offset-independent scanning defeats polyglot/header tricks; iterative `#XX` decoding defeats nested hex-name obfuscation; receipts bound to an HMAC registry with constant-time compare — self-forged receipts rejected.
- **Exact-Q math core:** `_exact_q_ln_upper` (alternating-series upper bound, `x≥1` domain-enforced) and `_exact_q_exp_upper` (halving + inflated Taylor coefficient `1/60 > 1/120`, remainder covered for `u≤1/2`) are sound upper bounds; rate limiter enforces `≤5` events in every rolling `(t-1, t]` window with clock-stall fail-closed.
- **Lean↔Python parity:** `hillSat` formula, T4 witnesses, `rho_inf=4/7`, `min_slack=6` match `MultiChannelQSIContraction.lean` bit-for-bit; `VerifyAxioms.lean` has exactly 38 `#print axioms` lines and 0 local decls.
- **Secret hygiene:** `chabi/*` accessed via `os.lstat` metadata only (mode `0o600`, non-symlink ancestors, non-writable parent); error messages carry `exc.strerror` only — no raw host paths or secret content.
- **Fail-closed posture throughout:** every gate raises typed errors before state mutation (P2-7 verified: `live_network=True` raises with `total_rollouts==0`), and all stagers gate `overall_pass` on the Lean-bundle digest checks.
