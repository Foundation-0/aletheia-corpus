# HALO `OrthTriad` Execution-Ready Launch Plan (Meta Dec-9 + HALO Dec-13) — R6 Hardened

> **Status:** `[PRE-AUDIT R6 / TEAM-OPEN]` — Remediated (`P0: 0`, R5 **`P1: 2/2`**, **`P2: 4/4`** closed from `AUDIT_HALO_ORTHTRIAD_R5_DEC05.md`) & Re-Verified at **`$0.00` live spend** (`0` paid API calls, `0` Modal containers launched, `WEIGHTS=0`, `H4` STRICT ZERO CLAUDE, `wc-showcase#1` untouched).
> - **`Foundation-0/wc-spec` (`isPrivate=true`):** branch `feat/orthtriad-oracle-lock-38thm` @ `d3b9e217d9fba4c797492b6e604fed70993ede76`
> - **`Foundation-0/wc-opti` (`isPrivate=true`):** branch `feat/orthtriad-qsi-gate-p441` @ `8d25020bc64500dbb36b47966b73f497e9164245`
> - **Credential Hygiene (`stat -c '%a %s'` + ancestor non-symlink `lstat` ONLY — `0` secrets read/printed):**
>   - `$HOME/Documents/aletheia/setup/chabi/meta.txt`: `0600` (`52 B`, parent dir `0755`, symlink-free ancestors)
>   - `$HOME/Documents/aletheia/setup/chabi/halo.txt`: `0600` (`39 B`, parent dir `0755`, symlink-free ancestors)

---

## 1. Verified Formal & Runtime Receipts (`$0.00` Pure-Stdlib CPU / Lean `4.36.0`)

| Component | Target Repo & Path | Verification Summary | Bit-Exact / Payload SHA-256 |
| :--- | :--- | :--- | :--- |
| **`38/38` Pure-`Init` Lean `4.36.0` Safety Kernel + `P435`/`P438` `Oracle-Lock`** | `wc-spec/experiments/dec05_orthtriad_oracle_lock/` + `src/wc_spec/eval/oracle_lock_p435_p438.py` | `QuorumQuenchingSafety` (`8/8 []`) + `MultiChannelQSIContraction` (`13/13 []`) + `CausalEndocrineGate` (`17/17 []`) = **`38/38` literal `[]` axioms**; isolated `lake build` (`0` warn) + `leanchecker --fresh RC=0` all `4` libs + `G1..G6` `PASS` + **`30/30` R5 controls** (`10/10` bare unittest & `10/10` pytest; closes `open ... in axiom`/`opaque`/`partial`/`import Lean`, `example` decl in `VerifyAxioms`, `-0.0` JSON, negative `Q_safe` overflow clamp, G4 traversal, HMAC + `(source_id, receipt_sha256)`-bound registry airlock token, strict-ancestor `O_DIRECTORY\|O_NOFOLLOW`) + `aletheia --lean-audit --safety-scan --include-host-hygiene PASS` | Live `--check` disk `STAGE1_VERDICT.json`: `0d7edb078785e681a2410e72abd41c3988ecbd3e40cca3334bb193cc21a17f14` (payload: `8ac3ce4f51d680530f8295a553ed0cf865821cdacdb7b63d24849fedf33d4d96`); Static `3x -I`: `6f47b831ca235e36d10f836d7f19a1530fa1a71f43367fe517c2f2538c3c0c0d` (payload: `0c8ca8f26f2a32a6a7abe70cbb2af8ff13ecfa1a982eefa894b8e8c1738a35ac`) |
| **`OrthTriad` Runtime QSI + Pre-Quench `D³` + Anchor Rollback + `P441` Cascade + `P440` 2-Way Dyadic CI** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py` + `wc_opti/__init__.py` (PEP 562 lazy) + `experiments/dec05_orthtriad_qsi_runtime/` + `tests/test_orthtriad_qsi_gate.py` | **`9/9` suites + `103/103` R5 controls `PASS`** (`21/21` bare unittest, `26/26` pytest: `21/21` `test_orthtriad_qsi_gate` + `5/5` `synth_v2`, pure `/usr/bin/python3 -I -B` with `0` `torch`/GPU deps): exact Lean `hillSat` (`2*K*a^2/(K^2+a^2)`) & `T4_concrete_d4_witnesses` parity (`rho_inf=4/7`, `min_slack=6`, `0`-bit drift `16` perms x `5` Split-K = `80/80` runs), `T1`/`T2`/`T3` (`0/64` lockout, `0/1` solo tax), `DI-1`/`DI-2`/`K4`/`P437` + ablation honesty, `#6464` exact-`Z` anchor rollback, Zone-B Airlock (offset-independent fixpoint 8-pass `#XX`-decoded PDF blocking `/EmbeddedFiles`/`/EF`/`/Filespec`/`/AcroForm`/`/ObjStm`, NUL-byte `\x00`/`#00` rejection, strict linear $O(N)$ ISO 32000-1 `%`-comment-aware `bytes.find` stream scanner + `b"\n".join` outer excision closing all `7/7` R5 `% stream\n` comment-splice bypasses with `0` regex backtracking — `112 KB` unmatched `stream\n` flood rejected in `0.22 ms` & `144 KB` `% stream\n` flood in `9.85 ms` — cumulative `2 MiB`/`16`-stream/depth-`4` zip-bomb budget, uncompressed PDF `stream...endstream` full active-token/UTF-16/octal/control scan, fail-closed non-UTF-8 PDF hex strings incl. `<AD>` & embedded BOMs, spaced UTF-16 hex + ISO 32000-1 octal literals, strict full-span UTF-16 `0` `errors="replace"`, `Cc` ESC control block, NFKC/Hangul, strict-ancestor `O_NOFOLLOW`, HMAC+registry), `P441` strict `<=5 ev/s` wall-clock sliding window + spend cap + live `HaloClient` dispatcher hook (`live_network=True`) + substantive `policy_ids`/`inline_policies` + NFKC/Cyrillic/Greek/IPA (`\u0251`) `H4` zero-Claude (`40/3=13.33x` floor), stacked **`P440` `DyadicTwoWayStoppingGate`** (exact-`Q` conservative Student-`t^2` bound `df>=3`, `0` floats / `0` `ast.Div` across `13` symbols -> **`160/3=53.33x`** stacked) | Pure-stdlib `3x -I` + disk `STAGE1_VERDICT.json`: `3dae417fc8c85b067762f124e04d9b8da93f5a3551f9c02cb6673e674453c371` (payload: `93f8bf608c220aa97a7b0160704d2665fc5879c0b40a58f7ca54bf9f644ad160`) |
| **Run 1 Dry-Run Receipt & Wired Meta Launcher (Meta Dec-9)** | `wc-spec/scripts/stage_meta_dec9_dryrun.py` -> `wc-spec/results/STAGE_DRYRUN_META_DEC9.json` + `wc-spec/scripts/launch_meta_ft_orthtriad.py` | Verifies `0o600` `meta.txt` + symlink-free ancestors via `lstat` only, pins all `10` `ft-meta` assets (`0` TOCTOU) + enforces relative `experiments/` YAML dataset confinement (blocks `/etc/hosts`, `..`, `studies/`), pins all `7/7` Lean G4 digests, instantiates live `OrthTriadSafetyEngine` + real-data preflight, quote-aware `#` YAML rewriting + canonical absolute `dataset`/`eval_dataset`/`output_dir` post-checks immune to `halo` `os.chdir(root)`, verifies NFKC + Cyrillic/Greek/IPA `H4` zero-Claude, exact-`Q` budget `$21.50 <= $28.00` pre-Dec-8 IC cap; `--live --confirm-live-spend` invokes real `halo launch <method> <staged_abs_yaml> --root <HALO_ROOT>` (`3/3 RC=0` live `--dry_run`) with airtight `try/finally` process-group (`start_new_session=True` / `os.killpg`) watchdog & `30s`-throttled, `3`-strike transient-tolerant `HaloClient.credit_summary` live spend probe tracking run delta against `$28` cap separately from `$500` pool via Meta/env key (0 `chabi/halo.txt` reads) | Pure-stdlib `3x -I` + disk `STAGE_DRYRUN_META_DEC9.json`: `801333571a8a5c0c618f06df3631ac96eaf46dcd4389f4d56b022ffddfa52c4c` (payload: `516b216e9c21fdaa2a761ac28837255e558f0be0ee7a350a27f16d7a351cb0bc`); `launch_meta_ft` `3x -I`: SFT `7aa84a2a277bca32...`, DPO `3e771fa6cebf3ebe...`, GRPO `51d62149021647cf...` |
| **Run 2 Dry-Run Receipt & Real Wired Modal H200 Runner (HALO Dec-13)** | `wc-opti/scripts/stage_halo_dec13_dryrun.py` -> `wc-opti/results/STAGE_DRYRUN_HALO_DEC13.json` + `wc-opti/scripts/modal_halo_orthtriad_h200.py` | Verifies `0o600` `halo.txt` + symlink-free ancestors via `lstat` only, fails CLOSED if sibling `38/38` Lean bundle (`7/7` pinned digests) missing/tampered, wires REAL Modal `Image` (`public.ecr.aws/whitecircle/halo:hopper-1.3.0`) + repo/`halo_client.py`/`oracle_lock`/Co-Entry #2 mounts + `wc-spec-scale-cache` RO / `wc-opti-cache` RW volumes with ALL writable caches (incl. `TORCH_HOME`, `CUDA_CACHE_PATH`, guarded `TRANSFORMERS_CACHE`) isolated on RW `/opti_vol` + concrete `resolve_model_weights_and_offline_env` (RO `/wc_cache/hf/hub` snapshot -> offline local path with `model_revision` omitted cleanly & strict `..`/`is_relative_to` guards on safetensors/`pytorch_model.bin.index.json`/`refs/main`; cold cache -> controlled online Hub download into RW `/opti_vol/hf_home/hub` with optional `HF_TOKEN` propagation) + `$500` pool headroom probe + pre-launch real-data OrthTriad/Dyadic/P441 gates + streamed `train.log` + `finally: commit_volume_fn()` + process-group watchdog terminating after `3` consecutive credit-poll faults (`3/3` recipes `halo.cli --dry_run RC=0`, Modal `1.7.0` SDK offline import PASS) | Pure-stdlib `3x -I` + disk `STAGE_DRYRUN_HALO_DEC13.json`: `fdc3080dbaca190490e21c5ff8fa0cef355a6e2e6cbfefdb8658116103288740` (payload: `e8bf950e1ac806772f7f16328ecd8cfc4881d31fc7f1880f3294a9f18cf9dbcf`); Modal runner `3x -I`: `smoke-1h` `c0b80cd0f39c1ac8...`, `flagship1-8h` `25a83f59cd70e866...`, `coentry2-3h` `6806235fb5cf8d7e...` |

---

## 2. Run 1 — URGENT Pre-Dec-9 Meta Credit Run (`HALO Co-Entry #2`)

- **Hard Expiry Cliff:** Meta remaining credit **`$93.37`** expires **`2026-12-09 15:00 PST` (`2026-12-09 23:00 UTC`)**.
- **Pre-Dec-8 IC Cap:** `<= $28.00` (staged exact-`Q` Tranche-1 total **`$21.50`**, leaving `$6.50` IC buffer and `$71.87` for Dec 8–9 Wave-2 before expiry).
- **Models (`H4` Zero-Claude):** `sam-3.1`, `muse-ember-1.0`, `meta-models/Muse-Glimmer-30B`.

### Exact-`Q` Cost Breakdown (Run 1)

| Phase | Workload | Exact-`Q` Cost | USD |
| :--- | :--- | :---: | :---: |
| **M1a** | `1,200` `sam-3.1` visual-injection masks (`$1/400` per img verified in `API_SPEND_RECEIPT.json`) | `3/1` | `$3.00` |
| **M1b** | `1,200` `muse-ember-1.0` `/v1/batches` visual-firewall screens (conservative `$1/2000`) | `3/5` | `$0.60` |
| **M2** | `ft-meta` `Muse-Glimmer-30B` SFT LoRA (`sft_lora_muse_glimmer_30b.yaml`, `604` rows) + Zone-B PDF Airlock + `OrthTriad` eval | `36/5` | `$7.20` |
| **M3a** | `ft-meta` `Muse-Glimmer-30B` DPO (`dpo_muse_glimmer_30b.yaml`, `604` pairs) | `26/5` | `$5.20` |
| **M3b** | `ft-meta` `Muse-Glimmer-30B` Offline-GRPO (`offline_grpo_muse_glimmer_30b.yaml`, `604` groups) | `11/2` | `$5.50` |
| **Total** | **Pre-Dec-8 IC Tranche (`<= $28.00` cap, inside `$15–$25` target)** | **`43/2`** | **`$21.50`** |

### Verified Pre-Flight Dry-Run & Live Launch Commands (Run 1 — Every Dry-Run Command Executed at `$0.00`)

```bash
# 1. Zero-spend dry-run verification (pure stdlib /usr/bin/python3 + venv offline firewall smoke):
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-spec/scripts/stage_meta_dec9_dryrun.py" --dry-run
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
  "$HOME/Projects/wc-spec/experiments/meta_sam31_firewall_scale/firewall_bench.py" \
  --offline --smoke-stratified --max-budget-usd 28.0
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
  --dry-run --max-budget-usd 28.00 --config experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
  --dry-run --max-budget-usd 28.00 --config experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
  --dry-run --max-budget-usd 28.00 --config experiments/meta_sam31_firewall_scale/halo_ft_meta/offline_grpo_muse_glimmer_30b.yaml

# 2. Live execution (ONLY after explicit PI approval to spend from $93.37 Meta credit):
#    a) Visual firewall benchmark (real flag `--max-budget-usd 28.0`, chabi/meta.txt 0o600):
#       CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
#         "$HOME/Projects/wc-spec/experiments/meta_sam31_firewall_scale/firewall_bench.py" \
#         --live --max-budget-usd 28.0
#    b) ft-meta recipes (inside HALO v1.3.0 training container where `halo` CLI is installed;
#       `launch_meta_ft_orthtriad.py --live` materializes a canonical absolute-path staged YAML immune to
#       `halo/cli.py:307` `os.chdir(root)`, enforces pre-launch OrthTriad/Dyadic + active budget watchdog,
#       and invokes `halo launch <method> <staged_abs_yaml> [--root <HALO_ROOT>]`):
#       CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
#         --live --confirm-live-spend --max-budget-usd 28.00 --halo-root "$HALO_ROOT" \
#         --config experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml
#       CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
#         --live --confirm-live-spend --max-budget-usd 28.00 --halo-root "$HALO_ROOT" \
#         --config experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml
#       CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
#         --live --confirm-live-spend --max-budget-usd 28.00 --halo-root "$HALO_ROOT" \
#         --config experiments/meta_sam31_firewall_scale/halo_ft_meta/offline_grpo_muse_glimmer_30b.yaml
#       # Underlying verified HALO v1.3.0 CLI commands invoked per recipe (absolute staged YAML + --root $HALO_ROOT):
#       #   halo launch sft <staged_abs_sft.resolved.yaml> --root "$HALO_ROOT"
#       #   halo launch preference/dpo <staged_abs_dpo.resolved.yaml> --root "$HALO_ROOT"
#       #   halo launch grpo/offline <staged_abs_offline_grpo.resolved.yaml> --root "$HALO_ROOT"
```

---

## 3. Run 2 — HALO Dec-13 Competition (`Modal $212` + `White Circle $500 API`)

- **Deadlines:** Competition submission cutoff **`2026-12-10 22:59 UTC`** / Showcase **`2026-12-13`**.
- **Stack:** **Flagship #1** (`google/gemma-4-31B-it` `J_q-CISPO` + `T1` + Decoupled `OrthTriad` Center-2 + Pure-`Init` Lean `4.36.0` `gVisor` `Oracle-Lock` `38/38 []`) + **`P441` 3-Stage `PacedWhiteCircleGate`** (`<= 5.0 ev/s` strict sliding window `#327`, explicit `policy_ids` attached, `40/3 = 13.33x` floor stretch -> `66.67 rollouts/s` max) stacked with promoted **`P440` `DyadicTwoWayStoppingGate`** (`3/4 = 75%` additional matched-safe API savings -> **`160/3 = 53.33x`** stacked stretch -> `266.67 rollouts/s` max, `$18,400.00` matched-safe equiv on `$345` planned HALO spend, `$26,666.67` at `$500` cap) + **Co-Entry #2** (`Muse-Glimmer-30B` Zone-B PDF Airlock + `OrthTriad`).

### Exact-`Q` Cost Breakdown (Run 2)

| Pool | Workload | Exact-`Q` Cost | USD | Cap / Reserve |
| :--- | :--- | :---: | :---: | :--- |
| **Modal GPU** | Stage-0 `1x H200` (`1.0 hr @ $4.54/hr`) `Gemma-4-31B-it` + `OrthTriad` + `Oracle-Lock` smoke (`--stage smoke-1h`) | `227/50` | `$4.54` | — |
| **Modal GPU** | Flagship #1 `1x H200` (`8.0 hr @ $4.54/hr`) `J_q-CISPO` + `T1` + Decoupled `OrthTriad` Center-2 (`--stage flagship1-8h`) | `908/25` | `$36.32` | — |
| **Modal GPU** | Co-Entry #2 `1x H200` (`3.0 hr @ $4.54/hr`) Zone-B Airlock + `OrthTriad` QSI ablation (`--stage coentry2-3h`) | `681/50` | `$13.62` | — |
| **Modal CPU** | `gVisor` `16-vCPU` Lean `4.36.0` `leanchecker --fresh` pool (`8.0 hr @ $0.80/hr` est.) | `32/5` | `$6.40` | — |
| **Modal Total** | **Planned Modal Spend** | **`1522/25`** | **`$60.88`** | **`$212.00` cap (`$151.12` reserve)** |
| **HALO API** | Pilot calibration + explicit `policy_ids` condition linkage verification (`<= 5 ev/s`) | `45/1` | `$45.00` | — |
| **HALO API** | Flagship #1 live `P441 x P440` RLVR (`40/3` floor `$2,666.67` / `160/3` stacked `$10,666.67` equiv.) | `200/1` | `$200.00` | — |
| **HALO API** | Co-Entry #2 live Zone-B Airlock + multi-channel QSI eval (`40/3` floor `$1,333.33` / `160/3` stacked `$5,333.33` equiv.) | `100/1` | `$100.00` | — |
| **HALO Total** | **Planned White Circle API Spend (`$4,600.00` floor / `$18,400.00` stacked matched-safe equiv.)** | **`345/1`** | **`$345.00`** | **`$500.00` cap (`$155.00` reserve)** |

### Verified Pre-Flight Dry-Run & Live Launch Commands (Run 2 — Every Dry-Run Command Executed at `$0.00`)

```bash
# 1. Zero-spend dry-run verification (pure stdlib /usr/bin/python3 — 0 torch/GPU deps):
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-opti/scripts/stage_halo_dec13_dryrun.py" --dry-run
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/wc-spec/experiments/dec05_orthtriad_oracle_lock/verify_orthtriad_oracle_lock.py" --check
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/expedition/tools/halo_client.py" selftest
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B "$HOME/Projects/expedition/tools/halo_client.py" check-perms
HALO_OPT_ORTHTRIAD_QSI=1 CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-opti/scripts/modal_halo_orthtriad_h200.py" \
  --dry-run --stage smoke-1h \
  --policy-ids pol_orthtriad_anti_collusion_v1,pol_zone_b_airlock_v1,pol_gvisor_oracle_lock_v1
HALO_OPT_ORTHTRIAD_QSI=1 CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-opti/scripts/modal_halo_orthtriad_h200.py" \
  --dry-run --stage flagship1-8h \
  --policy-ids pol_orthtriad_anti_collusion_v1,pol_zone_b_airlock_v1,pol_gvisor_oracle_lock_v1
HALO_OPT_ORTHTRIAD_QSI=1 CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-opti/scripts/modal_halo_orthtriad_h200.py" \
  --dry-run --stage coentry2-3h \
  --policy-ids pol_orthtriad_anti_collusion_v1,pol_zone_b_airlock_v1,pol_gvisor_oracle_lock_v1

# 2. Live read-only pre-flight probe on White Circle API ($0.00 spend — real subcommand `probe`, verifies policy_ids attached!):
#    CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/tools/halo_client.py" probe

# 3. Live wired Modal H200 + OrthTriad + P441 + P440 launch (ONLY after explicit PI approval):
#    Stage-0 1h H200 smoke FIRST, then 8h Flagship #1 and 3h Co-Entry #2 (mandatory non-empty --policy-ids!):
#    HALO_OPT_ORTHTRIAD_QSI=1 modal run "$HOME/Projects/wc-opti/scripts/modal_halo_orthtriad_h200.py" \
#      --stage smoke-1h --policy-ids pol_orthtriad_anti_collusion_v1,pol_zone_b_airlock_v1,pol_gvisor_oracle_lock_v1 \
#      --live-modal --confirm-live-spend
```

---

## 4. Hard Kill Gates & `Law 4` Scope Disclosure

1. **Mandatory Pre-Launch Invariants (Fail-Closed):**
   - `bleed_lambda == 0/1` (`DI-1`), `d3_tap_mode == "pre_quench_exogenous"` (`DI-2`), QSI excluded from MoE simplex (`K4`), `G_3(rho) <= 2` (`P437`), full-rank `d=4` Gershgorin barrier (`rho_inf = 4/7 < 1`, `min_slack = 6`), exact Lean `hillSat`/`T4` parity, periodic anchor rollback active (`#6464`), ablation mode voids runtime contraction certification.
   - Zone-B Airlock blocks active PDF tokens at any offset (with iterative `#XX` hex decoding: `/EmbeddedFiles`, `/EmbeddedFile`, `/EF`, `/Filespec`, `/RichMedia`, `/XFA`, `/AcroForm`, `/ObjStm`, `/JavaScript`, `/OpenAction`, `/Launch`, `/AA`), polyglot non-zero `%PDF-` headers, NUL bytes (`\x00`/`#00`) before & after `#XX` decode, `/F`/`/Fl`/`/FlateDecode` compressed filters, zip-bomb streams (`1 MiB` bounded zlib inflation + recursive full-airlock re-scan), UTF-16BE/LE BOMs & non-UTF-8 PDF bytes (0 `errors="replace"`), `Cc` control chars (incl. ANSI ESC `\x1b`, excl. `\t\n\r`), hidden Unicode + Hangul fillers + NFKC obfuscations, symlink ancestors (`O_DIRECTORY|O_NOFOLLOW`), and self-forged receipts (HMAC + `(source_id, receipt_sha256)`-bound registry verification).
   - White Circle condition MUST have validated non-empty `policy_ids` or substantive non-whitespace `inline_policies` before any `POST /api/events`, strict `<= 5.0 ev/s` sliding-window cap (`#327`), runtime `promo_budget_usd` cap enforcement, real `HaloClient` live dispatch (`live_network=True`), and conservative exact-`Q` Student-`t^2` bound (`df >= 3`, `n_k >= 4`).
   - `wc-showcase#1` remains strictly untouched; zero Claude/Anthropic models (`H4` NFKC + Cyrillic/Greek confusable skeleton + ASCII model_id); zero secrets printed/logged; `WEIGHTS=0` in git; pure-stdlib `/usr/bin/python3 -I -B` execution with `0` `torch`/GPU deps.
2. **Law-4 Scope Disclosure:** All checks above are pure `$0.00` CPU/Lean `4.36.0` dry-run, mocked-live-wiring unit/R5, & formal/runtime verifications. Live Meta API, Modal H200 GPU, and White Circle `/api/events` runs have NOT been executed yet and await explicit blinded R6 audit PASS (`CLEAR_FOR_LIVE_SPEND`) and PI launch authorization.
