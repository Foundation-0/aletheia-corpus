# Blinded Adversarial RO Audit Report — `Moissanite-Labs/siliquant#175` (`VIBE-E24`)

- **Target PR:** [`Moissanite-Labs/siliquant#175`](https://github.com/Moissanite-Labs/siliquant/pull/175) (`feat/silinanbeige-4.3-3b-v2`, strictly add-only `14` files in `.github/workflows/` + `studies/silinanbeige-4.3-3b-v2/`)
- **Audited PR Commit:** `e838859ef6a834ac8c5568c9e8bb205244057b98` (`state=OPEN`, `mergeable=MERGEABLE`, `isDraft=false`, `14` added files, `0` deletions; diff `9,945` lines, strictly add-only)
- **Companion Live HF Release:** [`ahrazzle/SiliNanbeige-4.3-3B-v2`](https://huggingface.co/ahrazzle/SiliNanbeige-4.3-3B-v2) (`commit 1cd45561ba6253f949e1565aa9c7ca723fa6244e`, `private=false`, `gated=false`, `disabled=false`, `apache-2.0`, parent [`ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit`](https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit) `@71b4ecaa68c575f3c743703535d219310cadf8ef` + upstream [`Nanbeige/Nanbeige4.3-3B`](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) `@2840e39d4ab71e0b7fc34c9ee2b3acfcae134a12`, `15/15` `SHA256SUMS` files verified + `SHA256SUMS` + `.gitattributes` = `17` tree entries, member of public collection `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`, `8` items)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell/write calls, 100% blinded prompt `7,988 B` mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `125.2s`, `steps=6`, `423,325` input / `272,896` cached / `10,776` output tokens, `30` `file_system.read_file` calls inspecting all `21/21` snapshot files)
- **Snapshot Lifecycle:** Exported exact `e838859ef6a834ac8c5568c9e8bb205244057b98` PR tree (`14/14`) + `PR_175_BODY.md` + live HF `README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS`, `config.json`, `generation_config.json`, and `LICENSE` (`21` files total; overlapping `evaluation_receipt.json`, `load_and_infer.py`, `configuration_nanbeige.py`, and `modeling_nanbeige.py` confirmed byte-identical to PR) into `$HOME/.cache/aletheia-snaps/sq175_audit/` (`chmod -R a-w`); deleted (`chmod -R u+w`, `rm -rf`) and verified `sq175_audit` absent post-verdict (parent directory retained only because a concurrent audit `ti14_r3_audit` was active).
- **Live GitHub CI (`gh pr checks 175 --repo Moissanite-Labs/siliquant`):** **12/12 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `Verify SiliNanbeige-4.3-...` (`9s`), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `CI/cpu-parity-and-hygiene` (`3` jobs), `site hub check/hub-check` (`8s`), and sibling study verifiers.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`5` minors**, **`3` info**).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `2` minors, `2` info; all `21/21` snapshot files inspected via `30` `file_system.read_file` calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU + Live HF Metadata Check)

Executed on an isolated writable copy prior to `chmod -R a-w` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1` for local checks, RAM `<200 MiB`, zero multi-GB safetensors downloaded):

- **Study `SHA256SUMS` & `WEIGHTS=0` (`check.sh`):** `12/12` entries `OK` (`check.sh`, `.gitignore`, `STUDY.md`, `7` Python files, `2` receipt JSONs); `WEIGHTS=0` confirmed; `0` `__pycache__` directories created.
- **3-Mode Isolated R4 Parity (`check.sh`):** `verify_silinanbeige_v2_receipts.py` produced byte-identical stdout (`cmp -s`, `status=PASS`, `mutants_killed="9/9"`, `python_files_audited=7`, `schmitt_reference_chatter_flip_reduction_pct=93.75`, `total_billed_running_secs=4452`, `total_billed_usd=0.9893`) and `0` bytes stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` (`CHECK_SILINANBEIGE_V2=PASS`, `RC=0`).
- **Live HF Release Integrity (`1cd45561ba6253f949e1565aa9c7ca723fa6244e`, zero weight downloads):**
  - `private=false`, `gated=false`, `disabled=false`, `license: apache-2.0`, `cardData.base_model = ["ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit", "Nanbeige/Nanbeige4.3-3B"]`.
  - Confirmed live membership in public collection `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768` (`8` items, including both `v1` parent and `v2`).
  - All `15/15` entries in live `SHA256SUMS` (`1,273 B`) matched with `0` mismatches (`12` non-LFS files fetched & hashed directly + `3` LFS objects — `model.safetensors` `3,730,423,112 B` SHA `09d76f0773944f58ad15f2eb4335355a011903256398310d73d62cfffcacd7b3`, `tokenizer.json` `18,450,979 B`, `tokenizer.model` `2,782,298 B` — matched against HF API `lfs.oid`).
  - All `4/4` overlapping files between PR `#175` and live HF (`evaluation_receipt.json` `84,254 B` `c6541c77dc20...`, `load_and_infer.py` `5,153 B` `67ccc257074f...`, `configuration_nanbeige.py` `10,605 B` `caef77dc8f4e...`, `modeling_nanbeige.py` `125,849 B` `75d449f5f8f2...`) are **100% byte-identical**.
  - Parent `v1` (`ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit@71b4ecaa68c575f3c743703535d219310cadf8ef`, public, `apache-2.0`) live HF `model.safetensors` verified via API: `3,665,532,632 B`, LFS SHA-256 `1e374e3d1b4cdb92e6fd26dfab5f95429472880426b9624a3c133fdfb809003e` — exact match to `evaluation_receipt.json` and `README.md`. Delta `3,730,423,112 - 3,665,532,632 = 64,890,480 B` (`64,880,640 B` REM FP16 payload + `9,840 B` safetensors header).
  - Upstream base `Nanbeige/Nanbeige4.3-3B` (`2840e39d4ab71e0b7fc34c9ee2b3acfcae134a12`, public, `apache-2.0`) and QAT size reference `Nanbeige/Nanbeige4.3-3B-INT4` (`4,003,437,976 B` = `3.7285 GiB`) both externally confirmed live via HF API.
- **AST & Hygiene Scan (`14/14` PR files + `PR_175_BODY.md` + live HF `README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS`, `config.json`, `generation_config.json`, `evaluation_receipt.json`):**
  - `0` bare `assert` statements (`ast.Assert`) across all `7` Python files.
  - `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `#45xx`, `#7xxx`), `0` host paths (`/home/`, `/Users/`, username), `0` secrets/tokens, `0` AI-vendor/CLI/swarm names, `0` `WC_PRIV` / `HOLD_PRIVATE_TOS` leaks.
  - All `4/4` NVML telemetry blocks in `evaluation_receipt.json` carry real `10 Hz` NVIDIA L4 telemetry (`driver 620.73.04`, `nvml_available: true`, `throttle_mask: "0x4"`, `unknown_bits: "0x0"`) and the exact verbatim uncontrolled-variable / PUE disclaimer.

---

## 3. Findings & Nits (Blinded Reviewer + Independent Mechanical Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **F1** | **minor** | Blinded + Mech | `python/verify_silinanbeige_v2_receipts.py:139-151, 169-193` | **Mutation suite coverage & cold-parity overlap:** `independent_gate_eval` defines `11` individual boolean gates, while `run_kill_mutants` executes `9` mutants, leaving `schmitt_zero_drift` and `load_and_infer_smoke_pass` unmutated. In addition, `4` of the `9` mutants (`wt2_kld_over_budget`, `dream_red_below_5pct`, `adv_post_regressed`, `adv_pre_above_bf16`) corrupt only `cold_reload_verified` (not `winning_v2_in_memory_with_schmitt`) and check only `not res["gates"]["all_pass"]`, causing both the target gate and `cold_parity_pass` to fail simultaneously. Mechanical verification confirms all `9/9` intended target gates genuinely flip `False`, so zero falsification — easy follow-up hardening to assert the target gate specifically (or mutate both records) and add mutants for the remaining 2 gates. |
| **F2** | **minor** | Blinded + Mech | `python/verify_silinanbeige_v2_receipts.py:293-302` | **4th NVML block omitted from disclaimer check:** Verifier enforces the verbatim NVML disclaimer on `3/4` NVML records (`nvml_build_pipeline_telemetry`, `nvml_eval_suite_telemetry`, `decode_benchmark_triton_3x128`), omitting `decode_benchmark_pytorch_sanity_1x32.nvml_telemetry`. Mechanically verified that the 4th block DOES carry the exact verbatim disclaimer and matching numbers (`72.034 W`, `61.495805 J/tok`, `0.54663 Wh`, `unknown_bits: "0x0"`). |
| **F3** | **minor** | Blinded-lead + Mech | `hf_live/README.md:81, 201` vs `python/export_and_verify_silinanbeige_v2.py:1245` | **WT2 train calibration chunk-count label (`128 x 512` vs actual `32 x 512`):** `hf_live/README.md:81, 201` describes the locked WikiText-2 train calibration split (`c7e619174d02...`) as `128 x 512`, whereas `export_and_verify_silinanbeige_v2.py:1245` actually loads `n_chunks=32, seq_len=512` (`32 x 512 / 8 = 2,048` blocks, consistent with `README.md:94`, `STUDY.md:25`, and `schmitt_guard_config.calibration_summary.wt2_train_blocks: 2048`). Calibration/eval disjointness and SHA-256 lock are exact, and `STUDY.md` / `PR_175_BODY.md` do not contain `128 x 512`; worth correcting those two tokens in a future HF card tweak. |
| **F4** | **minor** | Mech | `hf_live/README.md:204` vs `receipts/evaluation_receipt.json` (`release_gates`) | **Release gate count wording (`14` vs `12` individual / `13` booleans):** `hf_live/README.md:204` states `"all 14 fail-closed release gates true"`, whereas `evaluation_receipt.json` `release_gates` contains `12` individual boolean gates plus `all_pass` (`13` boolean keys total, all `true`; `verify_silinanbeige_v2_receipts.py` checks `11` + `all_pass` = `12`). Minor count-label nit with zero failing gates. |
| **F5** | **minor** | Mech | `hf_live/README.md:59,61,63`, `STUDY.md:17,19,21` | **Comparator `AdvPre` 4-decimal rounding (`0.01–0.02 pp`):** Table `AdvPre (Δ vs BF16)` percentages for three comparator rows (`v1` `-43.03%`, Route B Null `-38.67%`, Route A Null `-36.43%`) were computed from 4-decimal rounded display values rather than raw 6-decimal receipt values (`-43.02%`, `-38.68%`, `-36.45%`). Headline `v2` (`-24.17%`) and Route A (`-20.45%`) match raw 6-decimal exactly. |
| **F6** | **info** | Blinded + Mech | `hf_live/generation_config.json:9` vs `hf_live/config.json:36` | `generation_config.json` records `transformers_version: "4.51.0"` while `config.json` records `"4.51.1"` (inherited verbatim from upstream). Cosmetic only. |
| **F7** | **info** | Blinded + Mech | `hf_live/README.md:29,53`, `STUDY.md:35` | Blinded reviewer noted that collection membership and upstream QAT `Nanbeige4.3-3B-INT4` (`3.73 GiB`) were not verifiable from the offline RO snapshot alone; both were confirmed live via HF API (`ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768` includes `v2`; `Nanbeige/Nanbeige4.3-3B-INT4` = `3.7285 GiB`). |
| **F8** | **info** | Mech | `hf_live/README.md:32,224`, `python/modeling_nanbeige.py` | `hf_live/README.md:32,224` links to public repository `Foundation-0/aletheia` (public open-source tooling, not an internal ID or AI-vendor leak); `modeling_nanbeige.py` retains `8` inherited upstream Hugging Face `# TODO joao:` comments (`0` project TODOs). |

---

## 4. Mutation-Test Genuineness Audit (`verify_silinanbeige_v2_receipts.py:169-193`, `9/9` Killed)

Every mutant was audited statically by the blinded reviewer and executed mechanically to record the exact subset of gates flipped in `independent_gate_eval`:

1. **`wt2_kld_over_budget` (`:176`):** `cold.wt2.kld_vs_bf16 = 0.25` -> `all_pass=False`, failed `['kld_pass', 'cold_parity_pass']` (target `kld_pass` genuinely fails; `cold_parity_pass` co-fails — see F1).
2. **`dream_red_below_5pct` (`:177`):** `cold.dream_adv.dream_amplification_norm = 0.57` -> `all_pass=False`, failed `['dream_red_ge_5pct', 'cold_parity_pass']` (target genuinely fails; `cold_parity_pass` co-fails — see F1).
3. **`null_beats_rem` (`:178`):** `route_b_null.dream_adv.dream_amplification_norm = 0.50` -> `all_pass=False`, failed `['dream_beats_null']` (strictly isolated).
4. **`adv_post_regressed` (`:179`):** `cold.dream_adv.adv_pert_l2_over_l1_postnorm = 4.10` -> `all_pass=False`, failed `['adv_post_pass', 'cold_parity_pass']` (target genuinely fails; `cold_parity_pass` co-fails — see F1).
5. **`adv_pre_above_bf16` (`:180`):** `cold.dream_adv.adv_pert_l2_over_l1_prenorm = 0.40` -> `all_pass=False`, failed `['adv_pre_below_bf16', 'cold_parity_pass']` (target genuinely fails; `cold_parity_pass` co-fails — see F1).
6. **`clean_fpr_nonzero` (`:181`):** `held_out_clean_prompts.n_latched = 1` -> `all_pass=False`, failed `['schmitt_clean_fpr_zero']` (strictly isolated).
7. **`chatter_below_50pct` (`:182`):** `chattering_stress_test.flip_reduction_pct = 25.0` -> `all_pass=False`, failed `['schmitt_chatter_pass']` (strictly isolated).
8. **`ood_latch_below_75pct` (`:183`):** `combined_ood_adv_latch.latch_rate = 0.50` -> `all_pass=False`, failed `['schmitt_ood_latch_pass']` (strictly isolated).
9. **`cold_parity_broken` (`:184`):** `cold.wt2.ppl = 31.25` -> `all_pass=False`, failed `['cold_parity_pass']` (strictly isolated).

---

## 5. Digit-by-Digit Parity (`hf_live/README.md` vs `STUDY.md` vs `PR_175_BODY.md` vs Sealed Receipts)

| Metric / Claim | `evaluation_receipt.json` / `meta` | `hf_live/README.md` | `STUDY.md` / `PR_175_BODY.md` | Status |
| :--- | :--- | :--- | :--- | :---: |
| `v1` packed backbone / `REM` buffers | `154` `SymInt4Linear` (`1,574,436,864 + 49,201,152 B`), `88` `REMInputProjector` (`64,880,640 B`) | `154`, `88`, `+64.88 MB` | `154`, `88`, `+64.88 MB` | EXACT |
| Exported `model.safetensors` | `3,730,423,112 B` (`3.7304 GB` / `3.4742 GiB`), SHA `09d76f07...d7b3` | Exact | Exact | EXACT |
| `v1` Parent `model.safetensors` | `3,665,532,632 B` (`3.6655 GB` / `3.4138 GiB`), SHA `1e374e3d...003e` | Exact | Exact | EXACT |
| WT2 PPL / KLD (`v1 -> v2` cold) | `31.8153 -> 31.1992`; `0.193105 -> 0.190704` (`-0.002401`) | Exact | Exact | EXACT |
| C4 PPL / KLD (`v1 -> v2` cold) | `48.1813 -> 49.1356`; `0.238163 -> 0.238639` (`+0.000476`) | Exact | Exact | EXACT |
| `DreamAmp` (`v2` vs `v1` / null) | `0.581505 -> 0.526112` (`-9.5258%`) vs `0.594434` (`+2.2234%`, `11.75 pp`) | `-9.53%`, `+2.22%`, `11.75 pp` | Exact | EXACT |
| `AdvPost` (`v2` vs `v1` / null) | `3.9592 -> 3.7477` (`-5.3431%`) vs `4.0314` (`+1.8238%`, `7.17 pp`) | `-5.34%`, `+1.82%`, `7.17 pp` | Exact | EXACT |
| `AdvGain` / `AdvPre` (`v2`) | `332.06 -> 275.05` (`-17.1687%`); `0.278081` (`-24.1679%` vs BF16 `0.366706`) | `-17.17%`; `-24.17%` | Exact (`F5` on 3 comparators) | EXACT |
| Route A comparator row | WT2 KLD `+0.004474`, C4 KLD `-0.003056`, DreamAmp `-7.92%`, AdvPost `-13.98%`, `7/16` | Exact | Exact | EXACT |
| `WT-NREM` exclusion | `wt_nrem_pre_quant_used: false` (`+0.1149` KLD prior falsification) | Explicitly disclosed | Explicitly disclosed | EXACT |
| `SchmittMultiBandLoopGuard` v2 | `0/76` FPR (`0/32, 0/16, 0/16, 0/12`), `0.0` drift, `16->1` (`93.75%`), `12/16` (`4/4` Gauss `-38.74%` `4.7533->2.9119`, `4/4` `eps200`, `3/4` rep, `1/4` rand), `0/12` in-manifold disclosed | Exact | Exact | EXACT |
| Cold reload / Triton / PyTorch | `max_float_abs_diff = 0.0`, `4.66 s`, `3.474 GiB`, `10.59 tok/s` vs `1.17 tok/s`, `8/16` both backends | Exact | Exact | EXACT |
| `10 Hz` NVML (`cold_triton` + all 4) | `59.380 W`, `5.598302 J/tok`, `0.178626 tok/J`, `0.59715 Wh`, `362` samples, `0x4`/`0x0`, verbatim PUE disclaimer on `4/4` blocks | Exact (`4/4` workloads + verbatim blockquote) | Archived & disclaimed | EXACT |
| HF Cloud `l4x1` job spend | `4,452 s`, `$0.9893 <= $1.20`, final job `6b1f339983f78225c4a399fd` | — | Exact (`STUDY.md:36`) | EXACT |

---

## 6. Code, Workflow & Licensing Verification

- **Custom Runtime (`modeling_nanbeige.py`, `configuration_nanbeige.py`, `load_and_infer.py`):** `SymInt4Linear` offset-binary nibble packing/dequant/Triton GEMV matches `pack_sym_int4`; `REMInputProjector` applies $x - 0.30 (xV)V^\top$ in FP16 with zero re-quantisation; `SchmittMultiBandLoopGuard` registers zero parameters and zero buffers (strictly config-only in `config.json`), preserves exact identity (`0.0` drift) when unlatched, and supports both prefill and `T=1` decode.
- **CI Workflow (`.github/workflows/verify-silinanbeige-v2.yml`):** `permissions: contents: read`, commit-SHA-pinned `actions/checkout` + `actions/setup-python`, `persist-credentials: false`, path-scoped push/PR triggers, runs `check.sh`.
- **Licensing (`LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `README.md`):** Verbatim Apache 2.0 `LICENSE` (`50cbab8a...`), explicit upstream (`Nanbeige/Nanbeige4.3-3B`) and immediate `v1` parent (`ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit`) Apache 2.0 attribution.

---

## 7. Recommendation

**Ready to merge (`Moissanite-Labs/siliquant#175` @ `e838859`) with zero blockers.** Follow-up polish (optional, non-blocking): fix the `128 x 512 -> 32 x 512` calibration chunk-count label and `14 -> 12` gate-count wording in the live HF `README.md` (F3, F4), and extend `verify_silinanbeige_v2_receipts.py` to mutate both cold and in-memory records + add mutants for `schmitt_zero_drift`/`load_and_infer_smoke_pass` + check the 4th NVML block (F1, F2).
