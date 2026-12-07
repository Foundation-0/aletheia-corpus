# Blinded 2-Arch H4 Pre-Spend External Critiques — HALO Wave-2 R17 (`wt_wc_opti_r17 @ 76869941`)

- **Date (UTC):** `2026-12-06T00:12Z`
- **Target:** `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` (`fix/r17-reuse-leakage @ 76869941192cf3e398488e7bc3d5bec64cbb82c7`, parent `959a1f127b6f7d54770fda8ba6369a14fef61d28`)
- **Blinded Prompt:** `PROMPT_BLIND_WC_OPTI_R17.md` (`6,355 B`, `sha256:e06c3dba2f2939abda86d92aa18ab0db09bb6f83091c92fe65aad101870b2f49`, `audit-check --include-host-hygiene PASS`, `0` model/vendor/tier/CLI/host-path literals)
- **Diff Artifact (`959a1f12..76869941`):** `R16_TO_R17.patch` (`944` lines, `44,793 B`, `sha256:1d1a470375fd57470c8ca81bc6a6d995302ca7c0c1ff4f83274e924b3d823a65`)
- **H4 Compliance:** `0` Claude invocations across all attempts (`ext_worker_run.py` `route=PASS h4=PASS`).

## External Run Provenance Summary

| Panel | CLI / Model | Flags & Timeout | Outcome | Elapsed | Raw Log / Extracted Digest | Raw Verdict |
| :--- | :--- | :--- | :---: | ---: | :--- | :--- |
| **Attempt 1 (Timed Out)** | `devin` / `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` | `--read-only --config devin_ro_config.json --timeout 540` | `rc=124` (timeout; `0` B buffered stdout) | `600.0s` | `0 B` (`devin` `fusion` lacks direct `read` tool, orchestrating `sidekick` over manifest slices exceeded wall timeout) | N/A (`rc=124`) |
| **Attempt 2 (Timed Out)** | `devin` / `swe-2-1-xhigh` | `--read-only --config devin_ro_config.json --timeout 360` | `rc=124` (timeout; `0` B buffered stdout) | `420.0s` | `0 B` (`--verbosity 0` buffered stdout lost on wall timeout) | N/A (`rc=124`) |
| **Panel A (Succeeded)** | `vibe` / `mistral-large-4-0` (Mistral, ZDR) | `--read-only --thinking low --timeout 420` | **`rc=0`** | `76.9s` | Raw JSON `308,490 B` (`sha256:d86bd8b449954260ddd6ac9ab1a6dbc8a5983a12675e7f563bf7ec43e26a7908`); Extracted `5,027 B` (`sha256:788ee8e3ece1a9fe0a1b726e8a3f84fafbb5458025706817243fbfb7dc56515f`) | **`CLEAR_FOR_LIVE_SPEND`** (`0 \| 0 \| 3`) |
| **Panel B (Fallback Succeeded)** | `hermes` / `deepseek/deepseek-v4.1-flash-1017` (DeepSeek, off-peak) | `--read-only --timeout 540` | **`rc=0`** | `274.8s` | `12,397 B` (`167` lines, `sha256:9ca2d94f9e54d89b8a8e7e8feb0096c8e479d890cbbd1339f95dc0a517e8b555`) | **`CLEAR_FOR_LIVE_SPEND`** (`0 \| 1 \| 5`) |

---

## Panel A Full Extracted Critique (`vibe` / `mistral-large-4-0`, `76.9s`, `rc=0`)

All manifest slices read. Audit complete.

---

# Adversarial Pre-Spend Audit — R17 (`959a1f12..76869941`)

**VERDICT: CLEAR_FOR_LIVE_SPEND**
**P0: 0 | P1: 0 | P2: 3**

## 1. Zero Eval-Leakage Soundness — SOUND

- `_verify_no_eval_leakage_in_jsonl` (`scripts/modal_halo_orthtriad_h200.py:3388-3500`) now applies `_extract_row_id_values` (task_id/scene_id/theorem_name), exact SHA-256, and confusable-normalized SHA-256 (`canonical_prompt_hashes`, `src/wc_opti/eval_orthtriad_wc.py:414-431`, NFKC + hidden/combining-strip + confusable-map) **unconditionally to every row**, base and external. No bypass found.
- Excluded-seed rows (`s117..s120`) fail closed unless the row matches a `(task_id, ex_h, nm_h, completions_sha256)` fingerprint in the *verified* base corpus AND its seed token is in the base row's allowed seeds (`{""}` + base seed). `seed="s117"` on an unseeded base row is rejected; `base_train_path=None` permits zero excluded-seed rows (fail-closed default, test_14 case 3).
- Non-string/bool IDs: `_extract_row_id_values` stringifies non-bool values and skips bools; `eval_ids` holds only strings — this is strictly *more* restrictive on the train side, no bypass. Poisoned `base_train_path` cannot whitelist an eval row because `_load_verified_base_train_fingerprints` (`:3306-3385`) itself rejects any eval overlap in the base file (test_14 case 5).
- Self-vouching closed: `os.path.samefile` (`:3446`) blocks hardlink/direct; `not base_train_path.resolve().is_relative_to(reused_dir.resolve())` (`:3554`) blocks in-dir; symlink rejected at `:3440` + `O_NOFOLLOW` read.
- `_read_regular_nonempty_bytes_nofollow` (`:3290-3322`): `O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC`, `fstat` `S_ISREG`, `st_size>0`, full read loop to EOF, post-hoc `len(raw)>0`. `O_NONBLOCK` on a regular file is inert; the `is_symlink`→`open` TOCTOU is covered by `O_NOFOLLOW` + the `OSError` re-check. No FIFO/device/partial-read gap.

## 2. Run-2 Reuse Compatibility — COMPATIBLE, both layouts

- Live path: `execute_live_h200_rlvr_stage` sets `eff_wc_rescore_fn=None` whenever reuse is set (`:4750-4753`), so no live WC rescore; provenance hardcodes `wc_rescore_api_calls_made: 0` (`:3724`). `modal_main` (`:5519-5531`) pre-GPU volume `listdir` check present.
- Layout (a) pre-materialized `/wc_cache/corpus_stage3/offline_grpo_train.jsonl` + `offline_grpo_eval.jsonl`: `base_train_for_reuse = eff_train` (`:3812-3813`), symlink-checked, outside `reused_dir`, not samefile → row 269 `train_s117_T2_00` (no `seed`, WC-updated `rewards`) passes via fingerprint with `row_seed="" ∈ {""}`.
- Layout (b) pack-only: pack materialized to `eff_meta_dir/data/base_pack_provenance/` and `base_train_for_reuse = pack_train` (`:3815-3824`); the eval split in the other branch writes to `eff_meta_dir/data` (`:3801`) — no collision with `base_pack_provenance`. Run-2 legacy layout (no `wc_rescore_manifest.json`) takes `manifest_mode="legacy_verified_jsonl_pair"` (`:3626`). Covered end-to-end by test_14 cases 8 (both modes).

## 3. `resolve_sibling_projects_root` (`scripts/stage_halo_dec13_dryrun.py:47-92`) — SOUND

`O_NOFOLLOW` open of `.git`, `S_ISREG`, `0 < st_size <= 4096`, single `os.read(fd, 4096)` is complete for a ≤4096 B regular file, `gitdir:` first-line parse, `gd` must be a non-symlink dir under `.../.git/worktrees/*`, and `main_parent` must contain `wc-spec`/`halo-private`. Crafted `.git` in untrusted dirs fails closed to `direct_parent`; containers/temp snapshots without `.git` unchanged.

## 4. R15/R16 Preservation & Receipt Accuracy — PRESERVED

Patch hunks touch none of: `WAVE2_BUDGET_CEILING_USD_Q = Fraction(8,1)` (`:239`), `dr_grpo`/`dapo` loss specs (`:318`,`:341`), `save_steps` 128/250 < `max_steps` 384/500, dummy env/policy rejection (`validate_environment_id`/`validate_policy_ids`, `:499-530`), `to=user` ≥90% coverage gate (`eval_orthtriad_wc.py:57`). Receipt claims match code; no overstatement found.

## P2 Findings (non-blocking)

| # | Location | Issue | Fix |
|---|---|---|---|
| P2-1 | `modal_halo_orthtriad_h200.py:2706`, `:2648` | `_load_eval_leakage_hashes` / `_convert_teacher_pack_to_offline_grpo_splits` use `read_bytes()` after an `is_symlink()` check (small TOCTOU window); R17 hardened the reused-JSONL path but not these two readers | Route through `_read_regular_nonempty_bytes_nofollow` |
| P2-2 | `:3263-3271` | `_extract_row_id_values` stringifies non-string IDs (e.g. int `117` → `"117"`); fail-closed direction only, but can cause false-positive rejection vs. strict-string eval IDs | Compare only `isinstance(v, str)` for exact-parity semantics |
| P2-3 | `HALO_WAVE2_R17_FIX_RECEIPT.md` §2.2 | "exact semantic parity with augment_..." is accurate for seed gating but the augment path does not fingerprint-match completions; wording precision only | No code change; optional receipt clarification |

No eval-leakage bypass, no live-spend/safety-gate bypass, no guaranteed crash on the planned Run-2 reuse path, and no security vulnerability was identified.

---

## Panel B Full Critique (`hermes` / `deepseek/deepseek-v4.1-flash-1017`, `274.8s`, `rc=0`)

```text
AUDIT SCOPE: R17 (`959a1f12..76869941`) — `R16_TO_R17.patch`, `HALO_WAVE2_R17_FIX_RECEIPT.md`, both changed scripts, and tests `test_13`/`test_14` + the 3 qsi-gate hunks, cross-read against `eval_orthtriad_wc.py` (`canonical_prompt_hashes`, `parse_json_strict`, `normalize_prompt_confusable_skeleton`) and `orthtriad_qsi_gate.py` (`ZoneAirlockGate.inspect_bytes`, `assert_zone_a_ingress`).

VERDICT: CLEAR_FOR_LIVE_SPEND

Severity counts: P0: 0 | P1: 1 | P2: 5

--------------------------------------------------------------------
WHAT I TRACED AND FOUND SOUND (basis for CLEAR)
--------------------------------------------------------------------
1. Exact/normalized eval-prompt leakage is unconditionally closed.
   `_verify_no_eval_leakage_in_jsonl` (modal_halo_orthtriad_h200.py:3470-3482) applies
   `_extract_row_id_values` (task_id/scene_id/theorem_name) + `canonical_prompt_hashes`
   (exact SHA-256 and NFKC/confusable-normalized SHA-256) to EVERY row before any
   provenance exception. There is no code path (base, external, duplicate/upweighted,
   bool/int/list/dict IDs, whitespace, case) that skips these two checks: the prompt
   hash is computed from the same parsed object that is trained, so an eval row can only
   be admitted by a SHA-256 collision. `_load_verified_base_train_fingerprints`
   (3313-3385) additionally refuses to build fingerprints from any base row that
   overlaps eval by ID or exact/normalized prompt, so a poisoned base file cannot
   whitelist an eval row (test_14 case 5 covers this).
2. The base-train exception is cryptographically bound.
   Admission of an s117..s120-flagged row (3484-3494) requires a 4-tuple match
   (task_id, ex_h, nm_h, completions-SHA-256) in the verified base corpus AND a seed
   token in that corpus row's allowed set ({""} ∪ original seed). Spoofed task_id with a
   different prompt, tampered completions, forged str/int seed, and absent
   `base_train_path` all fail closed (test_14 cases 3-4, 6b). Rewards are deliberately
   excluded from the tuple, which is what makes WC-rescored Run-2 rows admissible.
3. Self-vouching is blocked: symlink (`is_symlink` + `O_NOFOLLOW`), direct samefile,
   hardlink samefile, and in-`reused_dir` base all raise (3432-3436; 3537-3552); a
   copy-outside-dir base still cannot hurt because it must itself be eval-disjoint.
4. Planned-command trace (`--stage flagship1-wave2 --max-wall-seconds 2180 --reuse-rescored-data-dir /orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data`):
   `validate_reuse_rescored_data_dir` maps to `/opti_vol/orthtriad_runs/.../data` +
   volume-rel `/orthtriad_runs/.../data` (modal_main:5523-5536 pre-checks the volume
   path); `_assert_no_symlink_in_subpath` walks only two non-symlink components;
   `parent_dir` holds exactly `orthtriad_flagship1-wave2_recipe.yaml` (3557-3563);
   layout (a) sets `base_train_for_reuse = /wc_cache/corpus_stage3/offline_grpo_train.jsonl`
   (3813-3814) and layout (b) keeps `pack_train` (3799-3806 / 3815-3823); 269-row
   `..._wc.jsonl` and 355-row `..._t2t3.jsonl` are schema-validated, leakage-checked,
   count/set-consistent (3565-3606); absent `wc_rescore_manifest.json` takes
   `legacy_verified_jsonl_pair` (3628-3631); Run-2's `run_receipt.json` train digest is
   the final t2t3 artifact because R16's `dataset_info["train"]` comes from
   `validate_offline_grpo_jsonl(eff_train)` after t2t3 upweighting (4004 + 4941);
   `wc_rescore_api_calls_made` is a literal 0 and `eff_wc_rescore_fn=None` when
   `reuse_rescored_data_dir` is set (4722-4725), so no live WC rescore can occur.
   `save_steps=128 < max_steps=384`, `generate_eval_examples: false`,
   `save_strategy: steps`, dr_grpo/dapo, and the $2.75+$2.70+$1.25+$1.20+$0.10 = $8.00
   cap arithmetic (239-248, 320-359, 2094-2132, 2305-2306) are all intact — no R15/R16
   regression.

--------------------------------------------------------------------
P1 FINDINGS
--------------------------------------------------------------------
P1-1  Seed-provenance gate is identifier-gated: a forged s117..s120 row that does not
      carry the token is never routed through the base-fingerprint check.
      file:line  scripts/modal_halo_orthtriad_h200.py:2851-2862 (detector) and
                 :3484-3494 (guard), :3272-3277 (`_extract_seed_token`)
      Scenario: the only trigger for the "must match verified base corpus" rule is
      `_row_matches_excluded_seed`. It matches on `str(seed)` equality or on
      `_sNNN_`/`sNNN_`/`_sNNN` inside `task_id`. Therefore a row written as
      {"task_id":"ext_T2_99","seed":["s117"],"prompt":...,"completions":...,"rewards":...}
      produces `seed_raw = "['s117']"`, which is neither `"s117"` nor `s120`, and a
      non-token task_id, so the guard is skipped entirely and the row is accepted
      unconditionally (its prompt simply must not equal an eval prompt — which it does
      not, since it is a different s117 theorem). Same result for `seed: {"k":"s118"}`,
      `seed: True`, or simply omitting `seed` and renaming the task_id. This contradicts
      the receipt's "fail-closed on all non-base/external rows" (HALO_WAVE2_R17_FIX_RECEIPT.md:35-38)
      and the docstring at 3400-3403. It does NOT enable exact eval-prompt leakage
      (P0 stays 0), and it is not an R17 regression (R16 used the same detector), but it
      is a real fail-open of the stated held-out-seed invariant under tampered input.
      Minimal fix: (a) normalize `seed` strictly — accept only `str`/strict `int`, and
      FAIL CLOSED on any other type instead of `str()`-repr'ing it; (b) derive the seed
      with a strict regex over `task_id` (`(?:^|[_-])s(\d{3})(?:[_-]|$)`) and compare
      the integer to 117..120 rather than substring-matching; (c) additionally require
      every row that does not match a verified base fingerprint to carry an explicit,
      non-excluded `seed` token (so an omitted/renamed seed cannot silently pass).

--------------------------------------------------------------------
P2 FINDINGS
--------------------------------------------------------------------
P2-1  Eval-ID set and row-ID extraction disagree on types, so the ID half of the leak
      check is asymmetric.
      file:line  :2731-2734 (`eval_ids` only collects `isinstance(v, str)`) vs
                 :3260-3269 (`_extract_row_id_values` `str()`-coerces int/list/dict,
                 skips bool).
      Scenario A (bypass): an eval row whose `task_id`/`scene_id` is a JSON number
      contributes nothing to `eval_ids`, so ID equality can never fire for that key and
      the row is caught only by prompt hash. Scenario B (false positive): a legitimate
      base row with `scene_id: 5` (int) plus an eval row with `scene_id: "5"` (str)
      yields "5" ∈ eval_ids → spurious `ERR_TRAIN_EVAL_LEAKAGE` that would abort the
      run. Neither is reachable on the canonical corpus (task_id-only, strings), hence
      P2, but the asymmetry is a latent fail-open/fail-closed flip.
      Minimal fix: build `eval_ids` through the same `_extract_row_id_values` helper
      (or a shared `_normalize_id_value`) so both sides coerce/skip identically.

P2-2  The new nofollow reader is unbounded and lacks the size discipline used elsewhere.
      file:line  :3280-3310.
      Scenario: `_read_regular_nonempty_bytes_nofollow` checks `st_size > 0` but never
      caps it and reads to EOF into memory, unlike `_read_regular_nofollow_text`
      (:327-350) which enforces `_MAX_JSONL_BYTES`. A poisoned reused JSONL or base file
      of many GB is fully buffered before schema validation (OOM on the H200 worker
      during preflight). Also the pre-`open` `not path.is_symlink()` at 3288 is a
      redundant TOCTOU window (O_NOFOLLOW already covers the final component); harmless
      but misleading. No FIFO/device hang exists: `O_NONBLOCK` + `fstat S_ISREG`
      correctly rejects non-regular files, and the read loop is EOF/partial-read safe.
      Minimal fix: add `max_bytes` (reuse `_MAX_JSONL_BYTES`) and the incremental
      `total > max_bytes` check from :346-348; drop the redundant `is_symlink` pre-check
      or keep it only for error-code clarity.

P2-3  `resolve_sibling_projects_root` can raise past its "return direct_parent" contract
      on a crafted `.git` marker, and does not handle a short read.
      file:line  scripts/stage_halo_dec13_dryrun.py:76-80 (`Path(raw_gd)` / `gd.is_dir()`),
                 :62 (`os.read(fd, 4096)` single call).
      Scenario: a `.git` file containing `gitdir: /tmp/x\0y` makes `Path(...).is_dir()`
      raise `ValueError` ("embedded null byte"), which is not caught by the surrounding
      `except (OSError, UnicodeDecodeError)` (63) nor by `is_dir()` (which only swallows
      OSError). Because this runs at import time of both scripts, the modal entrypoint
      dies with a traceback instead of falling back to `direct_parent`. Also, a legal
      gitdir longer than one `os.read` chunk is truncated and silently falls back.
      Minimal fix: wrap 73-87 in `except (OSError, ValueError):` → `direct_parent`, and
      read with the same `while` loop used elsewhere (or assert `len(raw) == st_size`).

P2-4  Parent `run_receipt.json` digest coupling is path-agnostic and untested, and can
      abort the planned reuse if Run-2's receipt names a different artifact.
      file:line  :3689-3708 (check) and :3591-3625 (final-train selection).
      Scenario: on reuse the selected `final_train_meta` is always the t2t3 JSONL, and
      3702-3708 compares it to `run_receipt.json.verified_datasets.train.sha256` with no
      filename check. If the Run-2 receipt recorded the 269-row wc artifact (or dedup1x)
      instead of the 355-row t2t3 file, this raises `ERR_REUSE_MANIFEST_INVALID` and
      blocks the $2.75 stage. R16 writes the t2t3 digest (4004+4941), so the planned dir
      should match, but test_14's simulated Run-2 dir never writes `run_receipt.json`
      (2934-2936 / 2823-2835), so this branch has zero coverage in the R17 matrix.
      Minimal fix: compare only when the receipt's `verified_datasets.train.path`
      basename equals `final_train_path.name` (train_meta already carries `path`), and
      add a test that creates a Run-2 receipt and reuses it.

P2-5  Receipt precision / unverifiable claims.
      file:line  HALO_WAVE2_R17_FIX_RECEIPT.md:16,31,34,35-38,51.
      - Line 34 cites `_load_verified_base_train_fingerprints (:3306-3385)`; the def is
        at :3313 (:3388-3500 for the verifier is exact). Cosmetic drift.
      - Line 51 claims test_14 covers "missing ... base_train_path". It covers
        `base_train_path=None` (case 3) and a symlink (case 6), but never an absent path,
        i.e. `_read_regular_nonempty_bytes_nofollow`'s `missing_code` branch (3292-3295)
        is unexercised.
      - Lines 35-38 overstate the excluded-seed guarantee as content-addressed when the
        *trigger* is identifier-based (see P1-1).
      - `base_train_provenance_verified` (:3725-3726) is `bool(base_train_path is not
        None)`. It reports "a base corpus was supplied and loaded", not "row(s) were
        actually vouched for"; a run where zero rows needed vouching is indistinguishable
        from one that relied on it. Suggest also recording a `base_train_vouched_rows`
        counter.
      - The 180/180 `3x -I` and "0 regressions" claims cannot be reproduced from the
        artifact (no logs in the tree); I verified the underlying invariants directly
        instead (caps sum to exactly $8.00, save_steps<max_steps, dr_grpo/dapo,
        generate_eval_examples false).

--------------------------------------------------------------------
BOTTOM LINE
--------------------------------------------------------------------
No P0: no held-out eval row can reach training on the planned Run-2 reuse, no spend or
safety gate is bypassed, and no guaranteed crash path exists on either container
`/wc_cache/corpus_stage3/` layout (pre-materialized or pack-only). The one P1 is an
inherent weakness of the identifier-based seed detector that R17 inherits rather than
introduces; it cannot leak the held-out eval prompts and does not gate this run, but it
should be fixed (strict seed typing + numeric seed/tier derivation) before the gate is
advertised as fully provenance-bound.

session_id: local-1fe86b460176f1729b560170b4a99e5334cb7002c0189ccffab9f8d241d98427

```
