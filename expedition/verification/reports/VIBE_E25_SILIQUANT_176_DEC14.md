# Blinded Adversarial RO Audit Report — `Moissanite-Labs/siliquant#176` (`VIBE-E25`)

- **Target PR:** [`Moissanite-Labs/siliquant#176`](https://github.com/Moissanite-Labs/siliquant/pull/176) (`feat/siligoedel-v31-pcwsc-schmitt`, strictly add-only `12` files in `studies/siligoedel-v31-pcwsc-schmitt/`)
- **Audited PR Commit:** `76a98972497c5a267cfb8b8f271954f538102e2a` (`state=OPEN`, `mergeable=MERGEABLE`, `isDraft=false`, `12` added files, `0` deletions, strictly add-only, `WEIGHTS=0`)
- **Companion Live HF Release:** [`ahrazzle/SiliGoedel-V3.1`](https://huggingface.co/ahrazzle/SiliGoedel-V3.1) (`rev 020dcc236658bccea66688d305d66fcbd333c849`, `private=false`, `gated=false`, `disabled=false`, `config=true`, `license: apache-2.0`, `18/18` `SHA256SUMS` entries verified + `SHA256SUMS` + `.gitattributes` = `20` tree entries; confirmed member #9 of public collection `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`; bit-exact parent link to [`ahrazzle/SiliGoedel-V3`](https://huggingface.co/ahrazzle/SiliGoedel-V3) `@ef8dafdd2f8dc7b6ce12b1b98b99c26da94f708c` and live upstream [`PrincetonPLI/Goedel-Prover-V3`](https://huggingface.co/PrincetonPLI/Goedel-Prover-V3) `@a3c768ef80fa584bee63777bc68eecaf6c0858ca` + [`Qwen/Qwen3.8-27B`](https://huggingface.co/Qwen/Qwen3.8-27B) `@37561816e66b5b9153b1b64c10968c18c1e6f4a0`)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell/write calls, 100% blinded prompt `8,586 B` mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `120.1s`, `steps=22`, `2,275,676` input / `2,093,568` cached / `7,506` output tokens, `cost_usd=0.0`, `72` `file_system.read_file` calls inspecting all `22/22` snapshot files end-to-end)
- **Snapshot Lifecycle:** Exported exact `76a98972497c5a267cfb8b8f271954f538102e2a` PR tree (`12/12`) + `PR_176_BODY.md` + `9` live HF files (`README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, `LICENSE`, `SHA256SUMS`, `config.json`, `generation_config.json`, `cloud_build_telemetry.json`, `rtx3080_8gb_3pass_nvml.json`, `verify_siligoedel_v3_1.py`; overlapping `STAGE1_VERDICT.json`, `a100_head_to_head_telemetry.json`, and `lean_eval_80_report.json` confirmed 100% byte-identical between PR and live HF; `22` files / `511,063 B` total) into `$HOME/.cache/aletheia-snaps/sq176_audit/` (`chmod -R a-w`); post-verdict cleaned up via `chmod -R u+w`, `rm -rf`, and `rmdir` of empty parent `$HOME/.cache/aletheia-snaps` (`SNAP_PARENT_REMOVED_CLEAN`).
- **Live GitHub CI (`gh pr checks 176 --repo Moissanite-Labs/siliquant`):** **11/11 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `CI/cpu-parity-and-hygiene` (`3` jobs), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `site hub check/hub-check` (`10s`), and `3` sibling study verifiers.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`2` minors**, **`4` info**).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `0` minors, `4` info; all `22/22` snapshot files read in full via `72` `file_system.read_file` calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU + Live HF Metadata Check)

Executed on an isolated temporary writable copy prior to `chmod -R a-w` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1` for local checks, `<200 MiB` RAM, zero multi-GB weights downloaded):

- **Study `SHA256SUMS`, `WEIGHTS=0` & 3-Mode R4 Parity (`bash check.sh`):**
  - `11/11` `SHA256SUMS` entries `OK` (`STUDY.md`, `check.sh`, `grade_v31_receipts.py`, `4` receipt JSONs, `4` Python files); `WEIGHTS=0` confirmed (`0` binary weight files); `0` `__pycache__` directories created.
  - `verify_study_cpu.py` produced byte-identical `526 B` stdout (`overall_pass=true`, `pass_at_1="8/80"`, `pass_at_4="20/80"`, `verified_attempts="30/320"`, `tactic_loops_rejected="21 -> 15 (-28.57%)"`, `false_positive_disruptions=0`, `axiom_violations=0`, `track2_status="PARTIAL_CLOUD_OOM_PRE_EVAL"`, `track2_zeroshot_kld_factor=5.0406`, `schmitt_oracle_checks={4/4 true}`) and `0 B` stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` (`SYNTAX_AND_NO_BARE_ASSERT=PASS`, `SILIGOEDEL_V31_STUDY_CHECK=PASS`, `RC=0`).
- **Live HF `55/55` CPU Selftest (`verify_siligoedel_v3_1.py selftest`) & PR Core Selftest:**
  - `verify_siligoedel_v3_1.py selftest` passed **`55/55`** checks (`overall_pass=true`, live `Lean 4.36.0` verified) with byte-identical `2,116 B` stdout and `0 B` stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` (`RC=0`).
  - `siligoedel_v31_core.py --cpu-selftest` (under CPU-only torch venv, `CUDA_VISIBLE_DEVICES=""`) passed (`CORE_CPU_SELFTEST_OK`: `D4_PCWSC=91.364 vs RTN=204.576 [55.3% red]`, `E8_PCWSC=6.4204 vs RTN=14.1659 [54.7% red]`, `DRQ_accepted=2`, `packed_d4_diff=0.03516`, `batch_parity=EXACT`, `RC=0`).
- **Live HF Release & Parent Ancestry Integrity (`020dcc236658bccea66688d305d66fcbd333c849`, zero weight downloads):**
  - `private=false`, `gated=false`, `disabled=false`, `config=true`, `license: apache-2.0`; confirmed member #9 of `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`.
  - All **`18/18`** `SHA256SUMS` entries matched with `0` mismatches (`13` text/code/receipt files fetched + `2` tokenizer files stream-hashed + `3` LFS objects — `siligoedel_v3.slqw` `8,505,647,488 B`, `lora_k1_recovery.safetensors` `101,788,256 B`, `tokenizer.json` `12,809,320 B` — matched against HF tree API `lfs.oid`).
  - **Bit-Exact Parent Link (`ahrazzle/SiliGoedel-V3@ef8dafdd2f8dc7b6ce12b1b98b99c26da94f708c`):**
    - `siligoedel_v3.slqw`: `8,505,647,488 B`, `lfs.oid = a993366057614ce8b18f8d6e96e9f73180bbed08ee0503041b0d927b66d73830` — **IDENTICAL** across `V3`, `V3.1`, and `SHA256SUMS`.
    - `lora_k1_recovery.safetensors`: `101,788,256 B`, `lfs.oid = e70887e499b18054b92047ee6cbd2d275602e61b3a70f0a24adbf13c8e709a83` — **IDENTICAL** across `V3`, `V3.1`, and `SHA256SUMS`.
  - All `3/3` overlapping sealed JSON receipts (`STAGE1_VERDICT.json` `e7f02438...`, `a100_head_to_head_telemetry.json` `b4a7b0ee...`, `lean_eval_80_report.json` `3c299524...`) are **100% byte-identical** between PR `#176` and live HF `ahrazzle/SiliGoedel-V3.1`.
  - Live upstream repos confirmed via HF API: `PrincetonPLI/Goedel-Prover-V3@a3c768ef80fa584bee63777bc68eecaf6c0858ca` (`private=false`, `base_model=Qwen/Qwen3.8-27B`) and `Qwen/Qwen3.8-27B@37561816e66b5b9153b1b64c10968c18c1e6f4a0` (`private=false`).
- **AST & Hygiene Scan (`22/22` snapshot files):**
  - `0` bare `assert` (`ast.Assert`) across all `6` Python files (`5` in PR `#176` + `hf_live/verify_siligoedel_v3_1.py`).
  - `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `#45xx`, `#7xxx`), `0` host paths (`/home/`, `/Users/`, username), `0` secrets/tokens, `0` AI-vendor/CLI/swarm names, `0` `WC_PRIV`/`HOLD_PRIVATE_TOS` leaks, `0` `TODO`/`FIXME`/`XXX`/`HACK` markers.
  - Verbatim uncontrolled-variable / PUE energy disclaimer (`"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."`) confirmed present in `hf_live/README.md:96`, `STUDY.md:43`, `PR_176_BODY.md:18`, `STAGE1_VERDICT.json` (`3x`), `a100_head_to_head_telemetry.json` (`3x`), `cloud_build_telemetry.json` (`1x`), and `rtx3080_8gb_3pass_nvml.json` (`3x`).

---

## 3. Findings & Nits (Blinded Reviewer + Independent Mechanical Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **F1** | **minor** | Blinded + Mech | `STUDY.md:30`, `hf_live/README.md:74`, `PR_176_BODY.md:8` vs `receipts/STAGE1_VERDICT.json:131-151`, `receipts/a100_head_to_head_telemetry.json:34-52` | **Per-trajectory loop breakdown (`7/8` genuine, `6/7` broken = `85.7%`, `nat_ac_wz` `384->170/173`, `zEvalPoly_addPoly` `384->322`) is narrative-only:** Aggregate latch metrics (`candidates_intervened: 8`, `total_latches: 17`, `total_interventions: 82`), `21 -> 15` (`-28.57%`) compiler-rejected loops, `0/30` FP disruptions, and SHA-256 hashes of the raw candidate JSONLs (`37bbea3b...`, `a2f997ce...`) are sealed in JSON, but the 8-row per-trajectory summary is not serialized in the shipped JSON receipts. Disclosure is honest; worth adding a compact 8-row `latched_trajectories` summary in future releases for full offline traceability. |
| **F2** | **minor** | Mech | `studies/siligoedel-v31-pcwsc-schmitt/siligoedel_v31_core.py:317-322` vs `hf_live/verify_siligoedel_v3_1.py:889-904`, `verify_study_cpu.py:85` | **`SchmittConfig.validate()` omits `max_banned >= 1` in PR core:** The live HF runtime and `verify_study_cpu.py` enforce `require(self.max_banned >= 1, ...)`, whereas `siligoedel_v31_core.py:317-322` omits that guard. Zero runtime impact under shipped `max_banned = 4`; easy follow-up parity fix. |
| **F3** | **info** | Blinded + Mech | `studies/.../verify_study_cpu.py:103-135` vs `siligoedel_v31_core.py:356-400` | **Reference oracle simplification on non-shipped `require_full_period=False` branch:** `ExactSchmittOracle.detect_period()` uses `c.min_match` when `require_full_period=False` (production uses `min(p, c.min_match)`) and returns the first active period rather than all active periods. Under the shipped config (`require_full_period=True`, `max_banned=4`), detection and FIFO eviction (`self.banned[-max_banned:]` vs `pop(0)` both retain the newest `max_banned` items — mechanical review clarified the blinded note on eviction direction) are equivalent. |
| **F4** | **info** | Blinded + Mech | `studies/.../grade_v31_receipts.py:21-28` | **External Lean grader module path:** `grade_v31_receipts.py` imports `grade_lean_candidates` and `sgq4_lean_verifier` via `SILIGOEDEL_VERIFIER_DIR` (not bundled inside PR `#176`). All offline study checks (`check.sh`, `verify_study_cpu.py`) and the live HF verifier/auditor (`verify_siligoedel_v3_1.py`) are 100% self-contained with zero external imports. |
| **F5** | **info** | Mech | `studies/.../verify_study_cpu.py:37-45` | **Unused helper `sha256_file()`:** Defined in `verify_study_cpu.py` but never invoked (`check.sh` checks `SHA256SUMS` externally via `sha256sum -c`, and `verify_study_cpu.py` validates canonical JSON self-seals + cross-file links). Cosmetic only. |
| **F6** | **info** | Blinded + Mech | `STUDY.md:41, 54-55`, `hf_live/README.md:93` vs `receipts/STAGE1_VERDICT.json:91`, `hf_live/cloud_build_telemetry.json` | **Rounding & cross-host teacher delta display:** Schmitt mean temp `52.79 °C` rounds to `52.8 °C`; Track 2 table V3 delta-NLLs (`+0.3165`, `+0.0237`) quote V3's published `cloud_build_telemetry.json` against V3's teacher (`1.035798`) rather than Track 2's re-streamed teacher (`1.035945`, `0.000147` NLL diff). Cosmetic only. |

---

## 4. Digit-by-Digit Parity Matrix (`hf_live/README.md` vs `STUDY.md` vs `PR_176_BODY.md` vs Sealed Receipts)

| Metric / Claim | Sealed Receipts / Live HF API | `hf_live/README.md` | `STUDY.md` / `PR_176_BODY.md` | Status |
| :--- | :--- | :--- | :--- | :---: |
| Parent `siligoedel_v3.slqw` | `8,505,647,488 B` (`7.9215 GiB`), `a9933660...73830` (bit-exact `V3@ef8dafdd2f`) | Exact | Exact | EXACT |
| Parent `lora_k1_recovery.safetensors` | `101,788,256 B` (`97.07 MiB`), `e70887e4...709a83` (bit-exact `V3@ef8dafdd2f`) | Exact | Exact | EXACT |
| `Pass@1` / `Pass@4` (`test_eval_80`, `k=4`) | `8/80` (`10.00%`) -> `8/80`; `20/80` (`25.00%`) -> `20/80` (`McNemar p=1.0`) | Exact | Exact | EXACT |
| Verified attempts & axioms | `30/320` (`9.38%`) -> `30/320`; `0/30` FP disruptions; `0` axiom violations (`[]`) | Exact | Exact | EXACT |
| Per-module `Pass@1 / Pass@4` (5 modules) | `1/3`, `0/8`, `3/3`, `1/1`, `3/5` (bit-exact both arms) | Exact (`:62`) | `5` modules | EXACT |
| Compiler-rejected tactic loops | `21/320` (`6.56%`) -> `15/320` (`4.69%`), `-6` (`-28.57%` rel.) | Exact | Exact | EXACT |
| Truncated rejected / Tokens / Wall | `189 -> 185` (`-4`); `91,080 -> 90,583` (`-497`, `284.62 -> 283.07`); `805.62s -> 802.90s` (`113.06 -> 112.82 tok/s`) | Exact | Exact | EXACT |
| Canonical `p1..p6` parity | `3/6` (`p2`, `p3`, `p4`), byte-identical outputs across arms | Exact | Exact | EXACT |
| Schmitt latch totals & config | `8/320` latched, `17` latches, `82` interventions; `12`-field config exact in `config.json` & receipts | Exact (`F1` on `7/8`, `6/7`, examples) | Exact (`F1`) | EXACT (`F1`) |
| `10 Hz` A100 NVML (Baseline -> Schmitt) | `328.59W -> 319.38W`; `2.9064 -> 2.8308 J/tok`; `0.3441 -> 0.3533 tok/J`; `73.5324 -> 71.2290 Wh`; `8,039/8,014` @ `9.98 Hz`; `mask=0x4`; verbatim disclaimer | Exact (`F6` on `52.8 °C`) | Exact (`F6`) | EXACT |
| Inherited RTX 3080 3-pass receipt | `2.7805s` cold load, `7.2335 GiB` peak VRAM, `1.7420 GiB` peak RSS, `5.109–5.446 tok/s`, verbatim disclaimer (`3x`) | Exact (`:81`) | — | EXACT |
| Track 2 `PC-WSC+DRQ` + Multi-Corpus LoRA | `5.04056x` KLD drop (`0.387614 -> 0.076899`), `a=0.15`, `130` rounds, `265,764` flips, `2.5299 bpw`; post-LoRA Numina `1.007797 < 1.035945` & Pure-`Init` `0.918880 < 0.934498`; `PARTIAL_CLOUD_OOM_PRE_EVAL`, `shipped_in_v3_1: false` | Tracked honestly (`:82`) | Exact (`F6` on V3 delta ref) | EXACT |
| Track 2 OOM fix in `run_job_b...py` | `del opt, sched, params, best_state` (`:831-834`), `del teacher_top64...` + `decode_eval_bs = min(eval_bs, 16) if not keep_d4_packed` (`:1113-1129`) | — | Exact | EXACT |
| `55/55` CPU selftest & license/hygiene | `55/55` fail-closed PASS (`3`-mode parity); Apache-2.0 inherited + CC BY-SA 4.0 excluded; `0` leaks | Exact | Exact | EXACT |

---

## 5. Blinded Reviewer Raw Summary Excerpt (`vibe/mistral-large-4-0`)

> **Verdict:** `PASS_WITH_NITS` (`blockers: 0`, `majors: 0`, `minors: 0`, `info: 4`).
> **Bottom line:** All sealed numerical claims reconcile exactly across docs and receipts; the Schmitt stabilizer is implementation-identical across core/HF with an independent CPU oracle; Track 2 is honestly disclosed as unshipped with a real, verified memory fix; the `55/55` selftest is genuine and fail-closed; licensing and hygiene are clean.
