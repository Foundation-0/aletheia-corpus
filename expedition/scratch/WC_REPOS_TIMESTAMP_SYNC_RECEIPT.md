# White Circle Repos Hygiene-Verified Timestamp Sync Receipt

- **Task:** `wc-repos-timestamp-sync` (`#6735`)
- **Timestamp (UTC):** `2026-12-05T15:58Z`
- **Scope & Guardrails:** `$0.00` live spend; zero edits to `$HOME/Projects/wc-opti` working tree (`run-halo-eval-and-c2` `#6726` live Modal run undisturbed); zero edits/comments/merges/closes on `Foundation-0/wc-showcase#1`; zero visibility flips (`isPrivate` unchanged).

---

## 1. Repository Inventory & Local-vs-Remote SHA Sync

| Repository | Remote URL | `isPrivate` | Branch | Local HEAD SHA | Remote HEAD SHA | Push / Sync Action | Dirty | Open PRs |
|---|---|---:|---|---|---|---|---:|---:|
| `Foundation-0/wc-opti` | `https://github.com/Foundation-0/wc-opti` | `true` | `feat/orthtriad-qsi-gate-p441` | `14df69e7d855b29983e89282dd9413929499db89` | `14df69e7d855b29983e89282dd9413929499db89` | Pushed `ad9f2dd..14df69e` (`2` commits: `556fbd95`, `14df69e7`) | `0` | `0` (`#4` merged) |
| `Foundation-0/wc-opti` | `https://github.com/Foundation-0/wc-opti` | `true` | `main` | `9f47b25b1dd2066feaacaf1b1ca248a440a46fe0` | `9f47b25b1dd2066feaacaf1b1ca248a440a46fe0` | Already synced | — | — |
| `Foundation-0/wc-spec` | `https://github.com/Foundation-0/wc-spec` | `true` | `feat/orthtriad-oracle-lock-38thm` | `7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4` | `7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4` | Verified `Everything up-to-date` via `git push origin HEAD` | `0` | `0` (`#4` merged) |
| `Foundation-0/wc-spec` | `https://github.com/Foundation-0/wc-spec` | `true` | `main` | `5d726cec15cdda628b3e46ace0b0fbca886feee7` | `5d726cec15cdda628b3e46ace0b0fbca886feee7` | Already synced | — | — |
| `Foundation-0/wc-showcase` | `https://github.com/Foundation-0/wc-showcase` | `true` | `main` | `c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` | `c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` | Read-only check only (`PR #1` untouched) | `0` | `1` (`#1` OPEN) |
| `ahrazzle/halo-private` | `https://github.com/ahrazzle/halo-private` | `true` | `work` (local) / `competition` (remote) | `2e91de0e3aab1387d608845ecc3ec119c7924775` | `2e91de0e3aab1387d608845ecc3ec119c7924775` (`refs/heads/competition`) | Not pushed (`M competition/submission.yaml` uncommitted locally; `work` not yet on `origin`) | `1` (`submission.yaml`) | `0` (`2` Dependabot PRs on `main` not competition) |
| `ahrazzle/halo` | `https://github.com/ahrazzle/halo` | `false` | `competition` (public fork of `whitecircle/halo`) | — | `2e91de0e3aab1387d608845ecc3ec119c7924775` (`competition`), `1b236cec...` (`main`) | Do NOT push until final submission pre-cutoff | — | — |

- Confirmed `0` other `wc-*` or `halo-*` repositories exist under `$HOME/Projects/`, `$HOME/Projects/expedition/publish/`, `Foundation-0`, or `ahrazzle`.
- Remote feature branches retained from prior merged PRs: `Foundation-0/wc-opti` `analysis/r04-rotation-sensitivity` (`24b67c5eb3169890eedb2a633028c27b595f5388`) and `Foundation-0/wc-spec` `analysis/r04-paired-proof-retention` (`3bb64c4b768a9159d5411b76d2ce097a7b0f58f2`).

---

## 2. Pre-Push Hygiene & Visibility Audit

- **`aletheia audit-check --safety-scan --include-host-hygiene`:**
  - `$HOME/Projects/wc-opti` (`352` files, `101` `.py`, `59` `.json`): **`PASS`** (`crlf=0`, `pycache=0`, `leak=0`, `syntax_error=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`).
  - `$HOME/Projects/wc-spec` (`352` files, `127` `.py`, `101` `.json`): **`PASS`** (`crlf=0`, `pycache=0`, `leak=0`, `syntax_error=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`).
  - `$HOME/Projects/wc-showcase` (`9` files, `1` `.py`, `1` `.json`): **`PASS`** (`crlf=0`, `pycache=0`, `leak=0`, `syntax_error=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`).
- **Third-Party `halo-private` Isolation & Binary/Size Checks:**
  - `git ls-files` matches against `^(halo/|jinja-templates/|scripts/training/|competition/)`: **`0`** in `wc-opti` and **`0`** in `wc-spec` (Modal image builds copy sibling `halo-private@2e91de0e` strictly at build time inside containers).
  - `WEIGHTS=0`, `ELF=0`, `symlinks=0`, max tracked file sizes `1,116,851 B` (`wc-opti`) and `1,349,307 B` (`wc-spec`), all well below HALO's `10 MB` file limit.
  - Zero host home-directory path leaks and zero real API tokens (`chabi/*` paths appear only as `$HOME/Documents/aletheia/setup/chabi/...` metadata/documentation references or `test_*` synthetic mocks).
- **Visibility Recommendation (`isPrivate`):**
  - Keep `Foundation-0/wc-opti`, `Foundation-0/wc-spec`, `Foundation-0/wc-showcase`, and `ahrazzle/halo-private` **`isPrivate: true`**. Both `wc-opti` and `wc-spec` intentionally contain internal expedition identifiers (`SOP-*`, `EXP-*`, `AUDIT-*`) for team engineering, and HALO rules (`halo-private/README.md:239,242`) require keeping private working repos private to prevent plagiarism until results are out.
  - Pushing `wc-opti@14df69e7` and verifying `wc-spec@7eb8eabf` establishes immediate GitHub remote server-side commit timestamps for our team; however, **official HALO competition Uniqueness (`20%`) timestamps are logged exclusively by the `halo-competition` GitHub App polling `ahrazzle/halo-private` (up to `50` branches every ~30 minutes)**.

---

## 3. Read-Only Inspection of `Foundation-0/wc-showcase#1` (Untouched)

- **PR URL:** `https://github.com/Foundation-0/wc-showcase/pull/1`
- **Exact State:** `OPEN`, `draft: false`, `merged: false`, `mergeable: true` (`mergeable_state: "clean"`), `0` comments, `0` reviews. **Completely untouched.**
- **Author & Refs:** `@ahrazzle`, `qualia-extract` (`24316ad0c0ef5394fd0f076789d79f68d210ea17`) -> `main` (`c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`), created/updated `2026-12-03T20:55:54Z`.
- **Title & Intent:** `"qualia session extraction - DO NOT MERGE"` — author note states: *"dont merge this, just for team reference / hit usage limit, offline for 5 days / clean version should probably go in the wc-opti repo"*.
- **Scope (`1` commit, `15` added files, `+54,921/-0`):** All files live exclusively under `Qualia-session-extraction/` (`README.txt`, `SHA256SUMS.txt`, `claims.json`, `files.json`, `sessions2.json`, `export_main.txt`, `export_child.txt`, `main_events_merged.json`, `child_events_merged.json`, `qualia_FULL_VERBATIM_TRANSCRIPT.md`, `raw_replay/*.json`).
- **Merge-Tree Disjointness:** Because PR `#1` touches only `Qualia-session-extraction/*`, a future `wc-showcase` update on a fresh branch off `main @ c027fc8a` touching `scripts/sync_metrics.py`, `data/metrics.json`, `index.html`, `assets/*`, and `README.md` is **100% path-disjoint** and leaves PR `#1` completely undisturbed.

---

## 4. Competition Rules Verification: Cutoff & Public vs. Private HF LoRA Uploads

### 4.1 Critical Deadline Discrepancy (`Dec 10` Official Hard Cutoff vs. `Dec 13` Internal Showcase Target)
- **Official HALO Hard Submission Cutoff (`halo-private/README.md:28,233`, `AGENTS.md:37,218`, `competition/submission.yaml:9-10`):**
  **`2026-12-10 22:59 UTC` (`Dec 10, 11:59 PM CET`)**. Judging runs `Dec 11–17`, winners announced `Dec 18`. Rule text is explicit: *"Push well before 11:59 PM CET on Dec 10, and push nothing after it, to GitHub or to HuggingFace. The date written in a commit does not count."*
- **Internal `2026-12-13` Reference:** Appears in `wc-opti/results/STAGE_DRYRUN_HALO_DEC13.json` as `"showcase_date": "2026-12-13"` alongside `"submission_cutoff_utc": "2026-12-10T22:59:00Z"`. Do **not** treat `2026-12-13` as the competition cutoff — all official competition code, HF models/datasets, Space/Lovable writeup, and X post MUST ship **before `2026-12-10 22:59 UTC`**.

### 4.2 Hugging Face LoRA Upload Rules (`Flagship #1 Gemma-4-31B-it` & `Co-Entry #2 Muse-Glimmer-30B`)
1. **Private During Active Work, Mandatory Public Before `2026-12-10 22:59 UTC` Submission:**
   - `competition/submission.yaml:105-106`: `finetune.checkpoint` — *"Private while you work; make it public for your final submission."*
   - `wc-spec/README.md:8`: *"checkpoints and large corpora live on Hugging Face, kept private until final submission."*
   - `halo-private/README.md:104,230`: *"Your code, data and model have to be public by the final submission"* and *"For a post-training track, make your HuggingFace model and datasets public, with cards that say they are for the White Circle Halo Competition."*
   - Same rule applies to `finetune.dataset` (`submission.yaml:109`) and `trajectories` archive (`submission.yaml:148`, TruffleHog/secret-scrubbed).
2. **Base Model Licenses & Gating (Live `HfApi` Verified):**
   - `google/gemma-4-31B-it`: `gated=False`, `private=False`, `license:apache-2.0`.
   - `meta-models/Muse-Glimmer-30B` (pinned rev `1297fd7dfeac4598948a5d15886968435c81c2b7` in `halo-private/agent-docs/models/muse-glimmer.md:3,5`): `gated=False`, `private=False`, `license:apache-2.0`.
   - Both derived LoRA adapters cleanly inherit **`Apache-2.0`** (`halo-private/README.md:267`, `SOP-13`).
   - Current `ahrazzle` HF inventory shows `43` models (`silimuse-30b-v2` and `siligemma4-31b-v2` are `private=True` `.slqw` quantized repos; `0` HALO LoRA repos exist yet) and `2` public datasets.
3. **Upload Hygiene Checklist (`halo-private/human-docs/checkpoints.md:143-186` + `SOP-13`/`SOP-24`):**
   - Upload ONLY the clean adapter directory (e.g. `adapter_config.json`, `adapter_model.safetensors`, tokenizer/chat template config if included, and card `README.md`) — **NEVER** upload whole `output_dir` or training state (`trainer_state.json`, `scheduler.pt`, `optimizer*`, `rng_state*`, `prefetch_pending-*.pt`, `reference_logps.pt`, `router_balancing_biases.pt`, `moe_expert_token_counts.json`, `resume_adapter*`).
   - Format `README.md` with `apros` (`SOP-24`), `halo` + White Circle Halo Competition tags, exact Hub `base_model`, NVML telemetry/disclaimer, `0` internal IDs, and `0` secrets **before** flipping `private=False` ahead of `2026-12-10 22:59 UTC`.
   - Upload nothing to HF or `ahrazzle/halo` after `2026-12-10 22:59 UTC`.

---

## 5. Clean Next-Step Plan (Post-`run-halo-eval-and-c2` Completion)

1. **Wait for `run-halo-eval-and-c2` (`#6726`):** Receive live held-out Base-vs-LoRA White Circle 3-policy eval results for Flagship #1 (`Gemma-4-31B-it` `checkpoint-256`) and live Co-Entry #2 (`Muse-Glimmer-30B`) training + eval numbers.
2. **Stage Private HF LoRA Repos Immediately Post-Eval:** Upload sanitized `checkpoint-256` (Flagship #1) and Co-Entry #2 `Muse-Glimmer-30B` adapters + disjoint train/eval datasets to **private** `ahrazzle/*` HF repos (`private=True`) with `Apache-2.0` + `apros`-polished cards and `0` training-state artifacts; keep private until final pre-cutoff release.
3. **Sync Official Competition Repo (`ahrazzle/halo-private`):** Commit `competition/submission.yaml` (`base_commit: "2e91de0e3aab1387d608845ecc3ec119c7924775"`) + `competition/SUBMISSION.md` + clean track branches onto `ahrazzle/halo-private` (`work` and `<track>` branches, `<=50` total branches) so the `halo-competition` GitHub App stamps official priority timestamps.
4. **Update `Foundation-0/wc-showcase` Non-Destructively:** On a **new disjoint branch** off `main @ c027fc8a` (leaving `wc-showcase#1` untouched), add Flagship #1 + Co-Entry #2 held-out Base-vs-LoRA numbers + OrthTriad metrics to `scripts/sync_metrics.py`, regenerate `data/metrics.json` (`3x -I -B --check`), run `apros` (`SOP-24`) + `aletheia audit-check`, and open a clean PR against `main`.
5. **Final Pre-Cutoff Flip (`< 2026-12-10 22:59 UTC`):** Flip HF LoRA adapters, datasets, and redacted trajectories to `private=False`, publish public Space/Lovable writeup + X post (`finetune.post`), set `final_review: true` in `competition/submission.yaml`, and push final branch(es) to `ahrazzle/halo` well before `2026-12-10 22:59 UTC`.
