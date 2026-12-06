# EXP-PC-WSC-V2-CLOUD Pre-Spend Staging Receipt (`$0.00` Live Spend)

- **Study ID:** `EXP-PC-WSC-V2-CLOUD`
- **Study Workspace:** `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/`
- **Timestamp (UTC):** `2026-12-06T10:58:00Z`
- **Staging Status:** **`STAGED_PRE_SPEND_READY`** (ready for blinded H4 pre-spend audit -> `CLEAR_FOR_LIVE_SPEND 0|0`)
- **Live Cloud Spend & Deployments:** `$0.00` USD, `0` Modal deployments (`modal --profile ahraz-arifuddin app list` verified empty)

## 1. Preregistration Lock & Core Digests

| Artifact | SHA-256 |
|---|---|
| `prereg_pcwsc_v2_cloud.json` | `c0624c0f31e389b8ea5f9e06aedd80bc7c3a255ba0759a17f84b46e3c6cbcdea` |
| `PREREG_PCWSC_V2_CLOUD.md` | `067cb7c00cb9db3991c01cc885b1fd09b0ba88ee5f18d8c6d6252011d05cd863` |
| `STAGE1_VERDICT.json` (`payload_sha256: 41a267c91d07c078...`) | `25c0540d5d3cd14a95e0ea46e529d3a8f0beb4b000f8a7deae43e320c9b90f66` |
| `STAGE1_REPORT.md` | `b9a04f1519dd1a4a5fc511666c6a03bfbeba1e1843aa7dbc157ac2f8148c12d1` |
| `modal_pcwsc_v2_cloud.py` | `72bd47b0df41e869d583c81a68804c2cfebe98edd99aa8f951ece0ff491b6136` |
| `verify_pcwsc_v2_cloud.py` | `d005f32f11a83e34aa03633a31f21287144025612dfdd936fd0c01eba641fda1` |
| `test_pcwsc_v2_cloud.py` | `f7a90520b0ac06b8caeccedb2f8f5ac6566c6e00185ef80dba0eaa069112b928` |
| `SHA256SUMS` (`29/29 OK`) | `008514fa0168cd8599ffdc5c293589ba1fc6b817f629932745adf8b170cbc241` |

## 2. Standalone `pcwsc` CLI Package (Zero Internal IDs, Ready for `Moissanite-Labs/pc-wsc`)

- Files: `pcwsc/{__init__.py,__main__.py,cli.py,oracle.py,compiler.py,cert_emitter.py,verifier.py,README.md}`.
- Commands: `pcwsc compile --model <id> --bits 2|3 --cal-tokens <N> --shrinkage 0.15 --mode dual-seq --out <dir>` and `pcwsc verify <dir> [--live-lean] [--require-accepted] [--json]`.
- Emits `weights_pack.json`, exact-$\mathbb{Q}$ `cal`-only `certificate.json` (`allow_nan=False`, `payload_sha256`, `0` `X_eval` peeking), and Pure-`Init` Lean `4.36.0` `CompiledModelCert.lean` (`0` Mathlib, `20/20` literal `[]` axioms).
- Hygiene scan: `0` internal expedition IDs, `0` unix home-path literals, `oracle.py` (`3,268` AST nodes) & `cert_emitter.py` (`2,510` AST nodes) pure-$\mathbb{Q}$ AST audits PASS.

## 3. Verification Gates Passed (`$0.00` Live Spend)

- **Modal Profile & Budget Safety:** Pinned fail-closed to `--profile ahraz-arifuddin` (`RC=2` verified on `--profile mlabs` and `MODAL_PROFILE=mlabs`), hard budget cap `<= $12.00` (rejects `>$12.00`, worst-case single H200 pass `$2.50`), `modal --profile ahraz-arifuddin app list` = `0` active apps, `--run-live-h200` requires 64-hex H4 clearance SHA-256.
- **`--cpu-selftest` (`synthetic-4l`, 4 layers `d=64, K=128`, exact-$\mathbb{Q}$ + live Lean):**
  - `N_cal=64 < K=128` (`dual-seq`, `alpha=0.15`): `overfit_obstruction=True`, `apriori_accepted=False` (rejected a priori, `0` `X_eval` peeking), live `lake build 0w` + `20/20 []` axioms + `leanchecker --fresh RC=0` (`81329fc5e08da2d0`).
  - `N_cal=256 >= K=128` (`dual-seq`, `alpha=0.15`, `3-bit`, `effective_bpw=19/6`): `apriori_accepted=True`, live `lake build 0w` + `20/20 []` axioms + `leanchecker --fresh RC=0` (`05a964f664802df6`), AND `C3` beats `C2`, `C1`, and `C4_null` on benign PPL (`4.4838 < 4.5069 < 4.5274 < 4.5416`), target retention (`0.999987 > 0.999847 > 0.999631 > 0.999600`), and 8-dir safety-cone drift (`0.005594 < 0.015533 < 0.051170 < 0.060994`).
- **`--torch-selftest` (via `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 180`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):**
  - `torch 2.15.0+cu132`, `strict=True` state_dict reload exact, `N_cal=64` overfit rejected (`af199e427cf01736`) & `N_cal=256` accepted (`c374c41ec6af876a`), both live `leanchecker --fresh RC=0` (`20/20 []` axioms), non-simulated CPU NVML check verified (`telemetry_complete=False`, verbatim disclaimer present).
- **`3x -I` Parity & R5 Negative Controls:**
  - `pcwsc/oracle.py --selftest`: `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-exact (`b71ef5d974fb2320`, `0 B` stderr).
  - `test_pcwsc_v2_cloud.py`: `10/10 x 3` (`-I -B`, `-I -O -B`, `-I -B -W error`), covering all `11` preregistered R5 negative controls (`mlabs` CLI/env `RC=2`, budget cap, tampered `payload_sha256`/`weights_sha256`/Lean cert, `X_eval` peeking injection, `N_cal < K` overfit rejection, JSON strictness, pure-$\mathbb{Q}$ AST escapes, Lean static escapes, CLI internal-ID scan).
  - `verify_pcwsc_v2_cloud.py --check`: `parity_exact=True` (`41a267c91d07c078`, `4/4` staged bundles live `leanchecker --fresh RC=0`), `--static-lean --check` returns `RC=1`.
- **Hygiene & Audit:** `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`, `BARE_ASSERT=0`, `0` unix home-path literals, `SHA256SUMS` `29/29 OK`, `aletheia audit-check --lean-audit --safety-scan --strict-ancestors PASS` (`30` files, `4` Lean files, `1/1` R4 script, `0` findings).
- **Scope Disclosure:** Live H200 gates (`KG-CLOUD-4`, `KG-CLOUD-5`) remain `PENDING_LIVE_H200` (`$0.00` spent) pending blinded H4 pre-spend clearance.
