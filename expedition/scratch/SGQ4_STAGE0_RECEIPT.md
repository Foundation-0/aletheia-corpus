# `EXP-SGQ4-V1` Stage-0 Receipt (`SiliGoedel-Qwen4` — `$0.00` Live Spend, `0` Modal Deployments)

- **Study ID:** `EXP-SGQ4-V1` (`SiliGoedel-Qwen4`)
- **Workspace:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/`
- **Timestamp (UTC):** `2026-12-06T11:24:00Z`
- **Status:** `STAGED_ZERO_SPEND_READY_FOR_BLINDED_H4_PRESPEND_AUDIT` (`$0.00` live spend, `0` active Modal deployments verified via `modal --profile ahraz-arifuddin app list --json`)
- **Modal Profile Invariant:** Strictly pinned to `--profile ahraz-arifuddin` fail-closed (`sys.exit(2)` on `mlabs`, empty, or any non-`ahraz-arifuddin` CLI/env profile; `0` reads of `chabi/*` or `credentials.toml`).

## 1. Immutable Preregistration (`SOP-12`)
- `PREREG_SGQ4_V1.md`: `sha256:a022a5a4a20c46cd3fdfd00665d55cfd334fc396ec8a0482c9a49d9fcd25a376`
- `prereg_sgq4_v1.json`: `sha256:a1fd84f3a878629a12bc88875c5aadb6205d6ff42b9d614a97fa2034b6293e96`
- Defines the 4-stage ladder (`Stage 0` `<= $4.00`, `Stage 1` `<= $18.00`, `Stage 2` `<= $65.00` strictly gated on Stage-1 Pass@8 lift `>= +10.0 pp`, `Stage 3` `<= $20.00` or Brev `$10.00`; total ceiling `$107.00 / $212.00`), 5-technique research braid, matched arms (`A0..A5`), falsifiable hypotheses (`H-SGQ4-1..4`), kill gates (`KG-SGQ4-0..6`), and `15` required R5 negative controls.

## 2. Clean Apache-2.0/MIT Pure-`Init` Lean `4.36.0` Corpus & Split Builder (`sgq4_dataset.py`)
- `sgq4_dataset.py`: `sha256:92a6f6b0d779ea52dec37fc4a94414b303b9e3b53a08c85c3ca56df82eced623`
- `sgq4_common.py`: `sha256:cd9cfa5d3147fa91e60ac5afb6fc1d3d5955a4b5cb9b6842d4dc803a098f2f20`
- **Quarantine & Provenance:** `0` Meta / `HOLD_PRIVATE_TOS` / `staged_phase2*` / `0600` private-permission / `CC BY-SA` / `license:other` / `license:None` contamination admitted (`373` `.lean` files scanned across `incentre-lattices`, `bayt-al-hikma`, `ground0`, `math0`, `pc-wsc-seq`, `pc-wsc-v1`, `ground0-para-polytr`; `39` unique standalone Lean `4.36.0` Pure-`Init` files admitted; `3` exact cross-repo mirrors deduplicated; `293` non-Pure-`Init`, `30` `VerifyAxioms*.lean`, and `8` unversioned files excluded).
- **Extracted & Deduplicated Theorems:** **`4,444` unique public/protected theorems** (`4,677` raw, `233` normalized-statement duplicates removed; `4,215` Apache-2.0 + `229` MIT; `0` Mathlib).
- **Strict Module-Family Disjoint Splits (seed `20261206`):**
  - `train.jsonl` (`sha256:9a1c6233...`): `3,000` theorems (`26` modules, `16` families)
  - `val.jsonl` (`sha256:f2a49da9...`): `518` theorems (`8` modules, `2` families)
  - `test_pure_init.jsonl` (`sha256:e472b318...`): `926` theorems (`5` modules, `3` families)
  - `module_sources.json` (`sha256:13e5d33f...`): `39` exact module sources (`context_prefix_sha256` verified on materialization)
  - `dataset_summary.json` (`file:526c1745...`, `payload_sha256:9fff31dbdb0b8ac86845bac4f95902d8b68762b7064042b857c97d94e3152fb2`)
  - **Cross-Split Overlaps:** `0` module, `0` family, `0` normalized-statement SHA-256, `0` exact-header SHA-256.

## 3. Hardened Anti-Reward-Hack Lean `4.36.0` Verifier & GRPO Reward Engine (`sgq4_lean_verifier.py`)
- `sgq4_lean_verifier.py`: `sha256:80ee1dd3e4a7ffcc86971b040a8a0e30589e4db38ed121f1b650054b561e974c`
- Identical engine for Stage-0/1/2/3 evaluation and TRL `AsyncGRPOTrainer` (`SGQ4GRPORewardEngine`, `make_trl_reward_func()`, loopback-only `127.0.0.1` HTTP `/verify` server).
- Enforces statement-header immutability SHA-256 (always compiles against trusted `expected_statement_signature`), character-by-character nested-comment + string + raw-string + `ident!"{...}"` `interp_stack` + char-literal + guillemet-unwrapped static anti-hack filter, isolated sandbox `lean -j 2 -M 2048` (`RLIMIT_CPU`/`RLIMIT_FSIZE`/`os.killpg` timeout kill), live `#print axioms` allowlist (`pure_init_strict`, `pure_init`, `mathlib`), live `$HOME/.local/bin/leanchecker --fresh RC=0`, and exact integer basis points (`0..10000`, `reward_rational = bp/10000`).

## 4. Modal H200 Stage-0/1 Runner (`modal_sgq4_stage01.py`, `$0.00` Live Spend)
- `modal_sgq4_stage01.py`: `sha256:189b8552841a89f2aef1c91d249f3700e5ec7b5e48d9eacae61887fd749635b2`
- Fail-closed `--profile ahraz-arifuddin` + `MODAL_PROFILE` + `modal profile current` guard (`RC=2` on `mlabs`/other), hard stage budget/timeout guards, `Qwen/Qwen4-35B-A3B` CPU-PLE + `1x H200` (`141 GiB`) config, `<=6/8` adaptive difficulty filter, multi-turn compiler-feedback repair loop, and thread-safe `NvmlEnergyMonitor` (`threading.Lock`, `not thread.is_alive()` pre-`nvmlShutdown()`, zero simulation).
- `--check-profile-guard`: `active_apps=0`, `total_listed_apps=0`, `zero_deployments_verified=true`.
- `--cpu-selftest` (`artifacts/stage0_runner_selftest.json`, `file:633669da...`, `payload:ee022cc6...`): Turn 1 `ERR_LEAN_TYPECHECK` (`210 B` live feedback) -> Turn 2 `OK` (`axioms=[]`, `leanchecker --fresh RC=0`, `reward_bp=10000`).

## 5. Verification, `3x -I` Parity, `15/15` R5 Controls, `SHA256SUMS`, & `audit-check`
- **`3x -I` Bit-Exact Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr across all `9/9` runs):**
  - `sgq4_dataset.py --dry-run`: `sha256:3b49259019e24e005634b9fec2ddb4e59ea0ebdf21792e227e904b37f321a68c`
  - `modal_sgq4_stage01.py --profile ahraz-arifuddin --dry-run`: `sha256:137a039c59224170699d3720ef66d014c718a113e972ef1f7ce1c9a00adaff53`
  - `test_sgq4_stage0.py` (`321c5331...`, `artifacts/stage0_test_report.json` `file:8b20e655...`, `payload:41d97f20...`): `sha256:8b20e65543d9634bbedab81efbadb5e1a3a5d1577b71173c6bb566f74af3d4ae`
- **Live `lean` + `$HOME/.local/bin/leanchecker --fresh RC=0` on Real Corpus Theorems (`3/3` splits x `3` `-I` runs + `1` `--cpu-selftest` = `10/10`):**
  - `train`: `AlKashiIterativeCert.shiftNN` (`[]`, `10000/10000`)
  - `val`: `ClassicalHeritageAtlas.kn_silo_cut_edges_exact` (`[Quot.sound, propext]`, `10000/10000`)
  - `test_pure_init`: `F4OctonionCert.subNatNat_succ_succ` (`[]`, `10000/10000`)
- **R5 Anti-Reward-Hack / Quarantine / Profile Controls:** **`15/15` PASS** (`sorry`/`«sorry»`, `admit`, `axiom`/`sorryAx` + live `Classical.choice` in `pure_init`, `native_decide`/`ofReduceBool`/`decide (config := ...)`, statement tamper `P -> True`/hyp/rename/secondary decl, comment/string-wrapped `sorry` vs real `sorry`/`s!"{sorry}"`/unclosed/Unicode `Cf`, `set_option`, `unsafe`/`implemented_by`/`extern`/`@[...]`, `macro`/`elab`/`#eval`, live `1.0s` wall-clock timeout via `sgq4Burn 24 0`, `mlabs` CLI `RC=2`, Meta `staged_phase2`/`0600`/`HOLD_PRIVATE_TOS`/`CC-BY-SA`/symlink injection, cross-split statement & module leak injection, `opaque`/`partial`, budget overflow/ungated Stage-2/`MODAL_PROFILE=mlabs`/strict JSON/non-loopback bind).
- **Hygiene & Audit:** `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` bare `assert`s, `0` CRLF, `0` unix home-path literals, `SHA256SUMS` (`sha256:eafa36f5bc6b7e0f34db9efc3b6179d161e082e9a7da91a97ecf683cfba75322`, `14/14 OK`), `$HOME/.local/bin/aletheia audit-check $HOME/Projects/expedition/studies/siligoedel-qwen4 --safety-scan --safety-max-file-bytes 8388608 --include-host-hygiene --strict-ancestors --strict-unseeded PASS` (`15/15` files, `0` findings; `--safety-max-file-bytes 8388608` covers `train.jsonl` `4.1 MiB` & `module_sources.json` `3.4 MiB`).
- **Scope Disclosure (Law 4):** Stage-0 staging only (`$0.00` live spend, `0` GPU runs, `0` Modal deployments). Live Stage-0 baseline (`<= $4.00`) remains locked pending blinded H4 pre-spend clearance (`CLEAR_FOR_LIVE_SPEND 0|0`).
