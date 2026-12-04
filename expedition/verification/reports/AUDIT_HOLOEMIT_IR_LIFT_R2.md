# Cross-Architecture Blinded External R2 Audit Report — `EXP-HOLOEMIT-IR-LIFT` (`studies/holoemit_ir_lift/`)

- **Audit ID:** `EXP-HOLOEMIT-IR-LIFT-R2-AUDIT`
- **Date (UTC):** `2026-12-04 00:36Z`
- **Target Study:** `$HOME/Projects/expedition/studies/holoemit_ir_lift/` (`25` files, `24` entries in `SHA256SUMS` `sha256:fc6003b6b78df7db7d49aa2f61ea545fb213a47da4314a1f36a69a65ca254354`; `STAGE1_VERDICT.json` `sha256:26af95ce4f4484426a8e1095a55c11353cb35127b6dcb67ceca71bd037f505b7`, `payload_sha256:e6825d4317ba15e4828690ad2b567a4be20559c154d7ec826789a3348f5bdb3b`; `STAGE1_REPORT.md` `sha256:6063edd3631a640382a489cd35b1705945d95ca124b9927202a4557c051b7579`; `oracle.py` `sha256:a019b38fce7a383ed266ee79d17a95ba5c76f9b1f14c1c1b94bf8e823bf9ca25`; `test_holoemit_lift.py` `sha256:d5b57e4e237b274fbfd5b2ef9f03aeaf7e3ecb0de7e5e95a683c0f339bb42f4c`) + study report `$HOME/Projects/expedition/verification/reports/HOLOEMIT_IR_LIFT_REPORT.md` (`88` lines, `sha256:92a35a414416fdcaad1d1d9a8feb702fb1eafc52f0d6f43623256b6fc31f3830`).
- **Upstream Anchor (Read-Only):** `$HOME/Projects/holoemit` (`Moissanite-Labs/holoemit @ e0e843e3a118a12dcfc9562df6a7373bf1a2b591`, clean `git status --short`, `0` edits/writes/pushes under `SOP-11` / `SOP-14`).
- **Law-4 Novelty Tier:** **`N1`** (Pure-`Init` Lean `4.36.0` IR-to-PTX lift + exact-$\mathbb{Z}$/$\mathbb{Q}$ oracle + offline CPU `ptxas` assembly).
- **Execution Envelope:** CPU / Pure-`Init` Lean `4.36.0` / CPU `ptxas` (`CUDA 13.4 V13.4.92`) only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU execution, `0` multi-GB models loaded).
- **External Reviewer Provenance (`SOP-11` / `H4` ZERO Claude — Cross-Arch vs R1 `qwen`/`qwen4-max`):**
  - **Executed CLI / Model:** `hermes` / `tencent/hy4` (`Hermes Plus`, `$0` marginal credits, `0` Claude per `H4`, cross-architecture vs R1 `qwen4-max`) invoked via `HERMES_IGNORE_RULES=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --read-only --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/holoemit_lift_r2_audit/r2 --prompt $HOME/.cache/aletheia-snaps/holoemit_lift_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/holoemit_lift_r2_audit/EXT_R2.log --timeout 1200`. Per `HERMES_HY4_RECIPE.md` §2B, `ext_worker_run.py --cli hermes` invokes classic `hermes chat --query-file ... --oneshot -Q --max-turns 48 --run-budget 1200 --in ... -m tencent/hy4` (since `--safe-mode` rejects `--run-budget` under `v0.23.4` gateway dispatch and `-t ""` disables snapshot `read_file`/`search_files`); strict read-only isolation was enforced via `HERMES_IGNORE_RULES=1`, `PYTHONDONTWRITEBYTECODE=1`, prompt read-only constraints, and `chmod -R a-w` on `$HOME/.cache/aletheia-snaps/holoemit_lift_r2_audit/r2/`.
  - **External Outcome:** `rc=0`, `elapsed=747.1s`, `homing=ORBITING p_fail=0.20 score=+0.60 (0.3ms)`, `session_id=local-c0caaf666f9477b79b8742882dc53867fdc289d773c2547b98edcbb5218da85e`; `prompt_sha256: bc051cdee38e48f02fcc7e0756160d17ff3262494ee39de823c71d3250f99967` (`73` lines, `9,472` B, `CLEAN_PROMPT=1`, `audit-check` `0` findings); saved verbatim critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HOLOEMIT_IR_LIFT_R2_HERMES.md` (`66` lines, `15,083` B, `sha256:0e8a4b61235ee05276076f9890f8046a8d763b537c57953305e1322326dc3aac`, `audit-check` `0` findings).
  - **Post-Run RO Snapshot Hygiene:** `PRE_RO_SNAP_PARITY_RC=0`, `POST_RO_SNAP_PARITY_RC=0` (`diff -rq` against `$HOME/Projects/expedition/studies/holoemit_ir_lift/`), `SNAP_GONE=1`, `PYCACHE=0`.

---

## 1. Verdict

**`PASS`** (**R2 CLEAN**, ready for `Moissanite-Labs/holoemit` additive PR integration under `SOP-11` / `SOP-14`) — **`P0: 0 | P1: 0 | P2: 2`**

All **`19/19` R1 findings (`P0-1`, `P1-1..7`, `P2-1..11`)** are independently confirmed **`CLOSED`** by both the blinded external reviewer (`hermes` / `tencent/hy4`) and deterministic host replay (cold Lean `4.36.0`, `leanchecker --fresh`, `FullEnvAudit 1,497/1,497` `0`-Choice, `8/8` `holoemit-lift-dump` `cmp -s`, `8/8` offline CPU `ptxas` `sm_90`/`sm_120` `0`-spill, `3x -I -B`, `16/16` R5 controls, `aletheia mutate 180/180`, `aletheia audit-check 0`). Neither reviewer found any `[P0]` or `[P1]` regression; only `2` latent `[P2]` hardening items remain.

- **External Reviewer (`hermes` / `tencent/hy4`) Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 2`**), confirming all `19/19` R1 closures with exact `file:line` citations and flagging `2` latent `[P2]` hardening items (`N-1`, `N-2`).
- **Host Cross-Check Delta:**
  - Confirmed `N-1` live via `oracle.strip_lean_comments('def x := m!"ok {sorry} ok"')` -> `'def x := m!""'` (`_FORBIDDEN_LEAN_RE` does not match).
  - Refined `N-2`: `test_holoemit_lift.py:352-355` already tests `moreLeanArgs = []` inside `[[lean_lib]]` (partial false positive in external `N-2`), while `R5_16` (`oracle.py:1257`) tests top-level `[leanOptions]` and neither tests `[[lean_exe]]` or nested `[lean_lib.leanOptions]` sub-tables (all already rejected by `oracle.py:1024-1031`).
  - Confirmed external static notes: `P2-1` uses standalone-line `rfl` after `dsimp only [...]` (`Tier1IR.lean:1349,1356`), and `parse_ptx_module` (`oracle.py:551-564`) treats `@%pN` as optional in syntax while `simulate_wht_entry` (`PTX_OOB_MEM`) + `holoemit-lift-dump` `8/8` byte-parity (`KG5`) enforce it end-to-end.

---

## 2. Deterministic Host Parity Checks (All Executed & Verified Post-R1-Fix)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Cold Lean `4.36.0` Replay** | Clean temp copy: `lake build -R` (`24` jobs), `lake env lean -DwarningAsError=true VerifyAxioms.lean`, `lake env leanchecker --fresh HoloEmitLift` | **`PASS`** (`RC=0` all commands, `packages = []`, `0` warnings, **`107/107`** theorems: **`12` `[]` / `15` `[propext]` / `80` `[propext, Quot.sound]`**, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`) |
| **`FullEnvAudit` (`HoloEmitLift.*` + private)** | `Lean.collectAxioms` across all `HoloEmitLift` & `_private.*HoloEmitLift*` constants (incl. `HoloEmitLiftDump`) | **`PASS`** (**`1,497/1,497` (`1,375` public + `122` private), `choice=0`, `bad=0`**) |
| **Lean Emitter ↔ `.ptx` Byte Parity** | `lake exe holoemit-lift-dump` (`8/8` subcommands) `cmp -s` against `emitted_ptx/*.ptx` | **`PASS`** (**`8/8 EXACT_PTX_MATCH`**: `2116`, `2117`, `853`, `1034`, `1217`, `1400`, `1821`, `1822` B) |
| **Offline CPU `ptxas` (`0` GPU)** | `ptxas` (`CUDA 13.4 V13.4.92`): `-arch=sm_90 -v` on `6` `*_sm90.ptx` + `-arch=sm_120 -v` on all `8/8` `.ptx` files (`*_sm120.ptx` requires `-arch=sm_120`) | **`PASS`** (`RC=0`, `0` stack frame, `0` spill stores, `0` spill loads; `tier1` `8`/`8` regs, `wht_h4/h8/h32/u64` `14` regs, `wht_h16` `12` regs; `u64` `1` barrier / `256` B smem) |
| **AST Purity Scan** | Python AST walk over `oracle.py` & `test_holoemit_lift.py` | **`PASS`** (`ast.Div=[]`, `float_consts=[]`, `float_names=[]`, `bare_asserts=[]` on both files) |
| **`3x -I -B` Bit-Identical Parity (R4)** | `CUDA_VISIBLE_DEVICES=""` `-I -B`, `-I -O -B`, `-I -B -W error` on `test_holoemit_lift.py`, `oracle.py --test`, `oracle.py` | **`PASS`** (`test_holoemit_lift.py` `6/6 OK`; `--test` `16/16` R5 `e91624acf3e39e77194ac480c79db5039aba7e8523070bc526159adebb7fae08`; static `oracle.py` `f7e02ed1ac2a5cedd62ffdefd21252d97283b51f0735e25b056b6d7f3640d35f`) |
| **Live-Lean + Live-`ptxas` Disk Parity** | `CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py --live-lean --live-ptxas --check` | **`PASS`** (`RC=0`, bit-identical `26af95ce4f4484426a8e1095a55c11353cb35127b6dcb67ceca71bd037f505b7` to `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` `6063edd3...`) |
| **Mutation Testing (`aletheia mutate`)** | `mutate oracle.py --test-cmd "python3 -I -B test_holoemit_lift.py" --max-mutants 0 --workers 4` | **`PASS`** (**`180/180` (`100.0%`)** default, **`180/180` (`100.0%`)** `--guards require_ok`, **`195/195` (`100.0%`)** `--guards require_ok require_strict_int`; `survived=0`, `truncated=False`) |
| **Aletheia `audit-check`** | Study dir (`--lean-audit --allow-project-import HoloEmitLift --scripts oracle.py test_holoemit_lift.py --safety-scan --include-host-hygiene --strict-ancestors`), `HOLOEMIT_IR_LIFT_REPORT.md`, `BLIND_AUDIT_HOLOEMIT_IR_LIFT_R2_HERMES.md`, `AUDIT_HOLOEMIT_IR_LIFT_R2.md` | **`PASS`** (`0` findings across all targets; study `25` files, `py=2`, `json=2`, `r4=2/2`, `lean=8/8`, `PYCACHE=0`, `CRLF=0`, `leak_count=0`, `.lake=0`) |
| **Artifact SHAs & RO Repo** | `sha256sum -c SHA256SUMS`; `git -C $HOME/Projects/holoemit status --short` | **`PASS`** (`24/24 OK`; `holoemit @ e0e843e3a118a12dcfc9562df6a7373bf1a2b591` clean RO, `0` writes/pushes) |

---

## 3. R1 Closure Verification Matrix (`19/19 CLOSED`)

| R1 ID | R2 Status | Verified Evidence (`file:line`) |
|---|---|---|
| **P0-1** | **`CLOSED`** | `WarpPTX.lean:44` (`shflSyncBflyB32` `membermask : UInt32`), `:73-81` (`shflMembermaskValid`), `:287,294,301,307` (4 `membermask` theorems), `:317-325` (`unguarded_H4_H8_H16_memFault`), `:725-769` (`execWHTKernel_guarded_sound`); all `8` `.ptx` files emit exact `.reqntid` (`1,1,1` Tier-1; `32,1,1` `H_4..H_32`; `64,1,1` `U_64`), uniform `0xffffffff` `membermask`, and `setp.lt.u32 %p1, %r5, N` + `@%p1 ld.global.u32` / `@%p1 st.global.u32` (`wht_h4_sm90.ptx:6,14,15,18,32`, `wht_u64_sm90.ptx:6,15,16,19,66`) so all 32 warp lanes execute `shfl.sync` cleanly while lanes `N..31` skip global memory; `oracle.py:474-478,778,784,786-800,1308-1315` (`R5_13`, `R5_14`). |
| **P1-1** | **`CLOSED`** | `Int32Semantics.lean:65-93,113-114,128-185` (`shiftAmt32`, `shrS32`, `shrU32`, `shlB32`, `quantScaleShiftInt`, `shiftAmt32_*`, `*clamp_ge_32`); `Tier1IR.lean:399-400,414,1366`; `oracle.py:279-295`; `test_holoemit_lift.py:82-93`. (`shlB32Reg` intentionally masks `& 31` via `and.b32 %r31, %r, 31` at `EmitPTX.lean:132`; 0 `shl.b32` in emitted PTX.) |
| **P1-2** | **`CLOSED`** | `oracle.py:722-723` (`simulate_tier1_entry`), `:834-835` (`simulate_wht_entry`) raise `LiftError("PTX_SIM_UNHANDLED", ...)` on unhandled ops; `:1316-1319` (`R5_15`), `test_holoemit_lift.py:227-228`. |
| **P1-3** | **`CLOSED`** | `oracle.py:77-109` (`_PTX_ARITY` covers all `21` Tier-1 + Tier-2 forms), `:420-426,497-505` (`.reg` budget validation), `:451-836` (`parse_ptx_module` + simulators), `test_holoemit_lift.py:230-266` (`all21_ptx`). |
| **P1-4** | **`CLOSED`** | `oracle.py:1161-1197,1467` (`verify_emitter_ptx_parity` over all `8/8` `holoemit-lift-dump` subcommands gated in `KG5`); `HoloEmitLiftDump.lean:7-36`; `Tier1IR.lean:1518-1599` (`tier1_wrapper_sound_quantScaleShift`, `tier1_wrapper_sound_a16FoldedParity`); `WarpPTX.lean:725-769`. |
| **P1-5** | **`CLOSED`** | `WarpPTX.lean:86-92` (`CTAState` `(smemPending, smemVisible, smemDirty)`), `:102-114` (`applySharedStoresAux` `tidReg`-indexed with OOB `memFault`), `:117-124` (`checkLdSharedOob`), `:147-150` (`.barSync0` flush), `:278-282`, `:476-483` (`barSync0_necessary_for_U64`: `syncFault = true` ∧ `32 ≠ 64`). |
| **P1-6** | **`CLOSED`** | `Tier1IR.lean:1295-1305` (`a16FoldedParityPhys`), `:1388-1423` (`evalLop3_0x96_eq_xor3`), `:1431-1435` (`a16FoldedParity_applyAlloc`), `:1439-1454` (`a16FoldedParity_PTX_exact`); `VerifyAxioms.lean:53-56`. |
| **P1-7** | **`CLOSED`** | `oracle.py:1005-1033` (`parse_and_validate_lakefile_toml` dict/keyset whitelist), `:1050-1057` (`lean/lakefile.toml` audited & hashed in `lean_static.file_shas`), `:1320-1323` (`R5_16`), `test_holoemit_lift.py:330-359`. |
| **P2-1** | **`CLOSED`** | `Tier1IR.lean:1345-1356`: `quantScaleShift_applyAlloc` (`:1349`) and `eval_quantScaleShiftIR_eq_hw` (`:1356`) end with explicit `rfl` after `dsimp only [...]`. |
| **P2-2** | **`CLOSED`** | `WarpPTX.lean:885-910`: `wht_int8_int16_overflow_free_bounds` proves all `20` single-pass & two-pass INT8/INT16 bounds (`H_4..U_64`). |
| **P2-3** | **`CLOSED`** | `oracle.py:409`: unconditional `Fraction(norm_y, n) == Fraction(norm_x, 1)`; `test_holoemit_lift.py:152,289`. |
| **P2-4** | **`CLOSED`** | `oracle.py:116-122`: `_FORBIDDEN_LEAN_RE` bans `set_option`, `ofReduceBool`, `reduceBool`, `Lean\.ofReduceBool`, `sorryAx`, `run_cmd`, `elab`, `syntax`; `test_holoemit_lift.py:312-314`. |
| **P2-5** | **`CLOSED`** | `oracle.py:886-1002` (`strip_lean_comments`: char literals, raw `r#"..."#`, code-preserving `s!"...{...}..."`), `test_holoemit_lift.py:296-328`. |
| **P2-6** | **`CLOSED`** | `oracle.py:158-178,1094-1106`: `read_bytes_checked`, `read_text_checked`, `write_bytes_checked`, `_run_checked_cmd` wrap `OSError`/`UnicodeDecodeError`/`subprocess.SubprocessError` into `LiftError`. |
| **P2-7** | **`CLOSED`** | `oracle.py:39-66,1350-1365`: `check_ptx_meta` validates exact `expected_entries` (`PTX_ENTRY_NAME_MISMATCH`); `test_holoemit_lift.py:285`. |
| **P2-8** | **`CLOSED`** | `WarpPTX.lean:35,56-66,329-338`: `compileWHT_PTX_scratch_disjoint` proves `%r0..%r5` disjointness from `%r6` (`k <= 6`). |
| **P2-9** | **`CLOSED`** | `oracle.py:1471-1472`: separates `static_pass` (`KG1..KG4`) from `overall_pass` (`static_pass ∧ KG5 ∧ KG6`); `test_holoemit_lift.py:449-455`. |
| **P2-10** | **`CLOSED`** | `.joinpath(...)` throughout `oracle.py` and `test_holoemit_lift.py`; AST walk confirms `ast.Div = []` on both files. |
| **P2-11** | **`CLOSED`** | `EmitPTX.lean:26-39`: inductive `PTXTarget` enum eliminates `BEq String`; `FullEnvAudit` confirms `1,497/1,497` (`0` `Classical.choice`). |

---

## 4. R2 Findings (`P0: 0 | P1: 0 | P2: 2`)

1. **`P2-1` (`oracle.py:886-900,965-968` — Ext `N-1`, confirmed live):** `strip_lean_comments` enters its interpolation-preserving state only for literal `s!"..."` (`ch == "s" and nxt == "!"`). Custom interpolator prefixes (e.g., `m!"ok {sorry} ok"`, verified live to return `'def x := m!""'` with `_FORBIDDEN_LEAN_RE` miss) fall through to the plain-string branch and discard `{...}` contents. **Impact:** Latent only; `0` non-`s!` interpolators exist across all `.lean` files in the study. **Fix:** Generalize prefix detection to arbitrary `ident!"..."` and add a `test_05` fixture.
2. **`P2-2` (`oracle.py:1257,1320-1323`; `test_holoemit_lift.py:352-359` — Ext `N-2`, refined by host check):** `parse_and_validate_lakefile_toml` (`oracle.py:1024-1031`) enforces strict `set(keys())` equality on both `[[lean_lib]]` and `[[lean_exe]]` (rejecting all nested keys/sub-tables), and `test_holoemit_lift.py:354` already tests `moreLeanArgs = []` inside `[[lean_lib]]`; however, neither `R5_16` (`[leanOptions]` at top level) nor `test_05` explicitly exercises a forbidden key inside `[[lean_exe]]` or a `[lean_lib.leanOptions]` sub-table. **Impact:** Test-coverage gap only; zero validator bypass.

---

## 5. Sign-Off

- **R2 Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 2`**).
- **Upstream PR Readiness:** Cleared under `SOP-11` / `SOP-14` for clean additive integration into `Moissanite-Labs/holoemit` (with `$HOME/Projects/holoemit` verified untouched at `e0e843e3a118a12dcfc9562df6a7373bf1a2b591`).
