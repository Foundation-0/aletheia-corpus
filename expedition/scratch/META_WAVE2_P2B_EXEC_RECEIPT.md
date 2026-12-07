# Meta Wave-2 Phase-2b Final Execution Receipt (`100% muse-ember-1.0`, `24/24` Shards / `17,280` Rows, `$31.905875 <= $33.50` Cap, `28,142` Verified Pure-`Init` Lean `4.36.0` Theorems)

- **Date (UTC):** `2026-12-07T05:26Z`
- **Worker / Directive:** `meta-p2b-final-exec` (`#7159`, `$HOME/Projects/expedition/scratch/BRIEF_META_P2B_FINAL_EXEC.md`; Path B coordinator approval `#7212`)
- **Strict Security, Privacy (`HOLD_PRIVATE_TOS`), & H4 Compliance (`ZERO EXCEPTIONS`):**
  - **Zero Key Prints / Leaks:** Never printed, echoed, or logged `$HOME/Documents/aletheia/setup/chabi/meta.txt` or any API token/header.
  - **Strict `HOLD_PRIVATE_TOS` (`0700` dirs / `0600` files):** `NON600=0`, `NON700=0`, `SYMLINKS=0` across BOTH `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2b/` and `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2b_w2/`. **`0` raw Meta API outputs** committed to git, uploaded to Hugging Face, or staged into `Foundation-0/ground0` or `aletheia-corpus`.
  - **Strict `H4` (Zero Claude) & Erlang `K-06`:** `0` Claude invocations; serialized 1-proc Lean `4.36.0` + `leanchecker --fresh` under `host_resource_guard.py --pool lean` + `taskset -c 0-3`; `ORPHAN_LEAN=0`, `PYCACHE=0`.
  - **Option A1 & Phase-1 Baselines Untouched:** `run_meta_wave2.py` (`sha256:89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0`), `test_meta_wave2.py` (`sha256:c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d`), `staged/SHA256SUMS` (`14/14 OK`), `staged_phase2/SHA256SUMS` (`17/17 OK`), `staged_phase2b/SHA256SUMS` (`25/25 OK`, `22b08521...`), `staged_phase2b_w2/SHA256SUMS` (`25/25 OK`, `22b08521...`).

---

## 1. Phase 1 (`$0.00` Fix) & Phase 2 (`$0.00` H4 RO Diff Gate) Clearance

| Gate | Scope / Model | Verdict & Exact Digests |
| :--- | :--- | :--- |
| **Phase 1 Surgical Fix (`P1-1R5`, `P2-1R5..3R5`)** | `run_meta_wave2_p2b.py` (`sha256:a6450ca9ddfee8f0b58e41c6d73e5e261adf8e171cd0ff80b92395da7853c7e8`) + `test_meta_wave2_p2b.py` (`sha256:83308d2f4f9bff7183d57a9b8ed35df77153b734ba744d638db7bacf59c4f8d1`) | **CLOSED (`$0.00`, `0` key reads):** Hoisted `_require_phase2a1_verified_outputs_dir` pre-key-read (`main`), pre-HTTP (`run_phase2b_chat_live_or_offline`), and pre-stage (`run_phase2b_dry_run`) with symlink/empty checks (`P1-1R5`, `P2-3R5`); required receipt-validated `phase2b_canary_gate` before `overall_pass=True` / `canary_passed` (`P2-1R5`); failed closed on malformed state/shard entries in `_classify_verification_failed_shards` (`P2-2R5`); added `0`-HTTP + `0o000` pre-key regressions. |
| **Phase 1 Host Verification (`$0.00`, K-06 1-Proc)** | `11/11` live `leanchecker --fresh` (`340s`), `3x -I --skip-leanchecker` (`729s`), `3x -I --dry-run`, `0/14,404` overlap, `25/25 SHA256SUMS`, `audit-check` | **100% PASS (`0 B` stderr):** live `11/11` `sha256:f1fd1e80bf6005367dc651ef53dcf001f48f03319342cbd90fccc9644fa66222`; `3x -I` skip bit-exact `sha256:715449d63a6ca996f36ad7f9bf101d2992395fde353fe7580c981db06cf07e75`; `3x -I` dry-run bit-exact `sha256:d9996ccc5f637e68d29acd2203446b5c64b373a44dd4be5579f03a9125c01aca` (matches staged `chat_dryrun_manifest.json` `7e2840bd...`); `0/14,404` overlap; `NON600=0`, `PYCACHE=0`, `audit-check PASS`. |
| **Phase 2 Independent RO Diff Gate (H4 0-Claude)** | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --scope pure-lean` (`347.0s`, `rc=0`) on `0500/0400` snapshot (0 keys, 0 raw outputs) | **`VERDICT: CLEAR_FOR_LIVE_SPEND` (`P0: 0 \| P1: 0 \| P2: 4`)**, **`SNAP_GONE=1`**. |

---

## 2. Phase 3 Live Spend & Remaining Meta Credit Ledger (`Exact Fraction`)

| Ledger Line Item | Shards / Rows | Exact Rational USD (`Fraction`) | Decimal USD | Notes |
| :--- | :---: | :--- | ---: | :--- |
| Pre-Phase-2b Remaining Meta Credit Balance | — | `35009188/1000000` | `$35.009188` | Expires `2026-12-09 15:00 PST` (`23:00Z`) |
| Wave 1 (`staged_phase2b/`, incl. Canary #1 `$0.008287`) | `14` / `10,080` | `193387937/10000000` | `$19.338794` | `12/14` `verified_lean_kernel`, `2/14` honest `<25%` floor (`lc_rc=0`), `0` amb |
| Wave 2 Path B (`staged_phase2b_w2/`, incl. Canary #2 `$0.010831`) | `10` / `7,200` | `31417703/2500000` | `$12.567081` | `10/10` (`100%`) `verified_lean_kernel` (`lc_rc=0`), `0` amb (`<= $14.16` cap) |
| Track A & Excluded Models (`wonder-1.0`, `spark-1.3`) | `0` / `0` | `0/1` | `$0.000000` | Strictly `100% muse-ember-1.0` (`low @ 6144`) |
| **Total Phase-2b Reconciled Live Spend** | **`24` / `17,280`** | **`319058749/10000000`** | **`$31.905875`** | **`$1.594125` under `$33.50` hard cap (`0` overrun; `11,778,824` in / `61,455,985` out tok)** |
| **Post-Phase-2b Remaining Meta Credit Balance** | — | **`31033131/10000000`** | **`$3.103313`** | `$35.009188 - $31.905875 = $3.103313` remaining before `2026-12-09 15:00 PST` |

- **Spend State Digests (Mode `0600`, `HOLD_PRIVATE_TOS`):**
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2b/state.json`: `sha256:fd7e139010ad3789f2721772b0b377d720b9e6e631bfab451387a4b0c22f9db8`
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2b_w2/state.json`: `sha256:ba1f3ffff4b99932cf3d41dd4f082754031c281722d12c54e15fd8f90b4db3db`

---

## 3. Honest Law-4 Verification & Theorem Yield (`24/24` Shards `leanchecker --fresh RC=0`)

- **Saved Verified Corpus (`22/24` Passing Shards, `0600`):** **`8,345`** globally unique verified Pure-`Init` Lean `4.36.0` files (`4,486` W1 + `3,859` W2; `48.29%` of all `17,280` rows / `52.68%` across `22` passing shards) containing **`28,142` unique verified theorems** (`8,345` `_main` + `19,451` `_aux` + `346` other; `0` `sorryAx`, `0` custom axioms, `0` disallowed axioms; **`261.55` files/USD**, **`882.03` theorems/USD**, `$0.001134`/theorem).
- **Honest Floor-Failed Shards (`2/24`, `REPRO2` Preserved Untouched):** `track_b_p2b_ember_ineq_banach_contr` (`174/720 = 24.17%`, `lc_rc=0`, `-6` under `180/720` floor) and `track_b_p2b_ember_matrix_gram_psd` (`171/720 = 23.75%`, `lc_rc=0`, `-9` under `180/720` floor); `345` `lc_rc=0` files honestly excluded by the strict `25%` shard floor (`8,690/17,280 = 50.29%` raw `lc_rc=0` file pass rate across all `24` domains).
- **Zero-Overlap Cross-Dedup Proof:** `0` hash duplicates and `0` `record_id` duplicates vs Phase-1 (`staged/`) + Phase-2 A1 (`staged_phase2/`) AND `0` hash / `0` `record_id` duplicates between `staged_phase2b/` (W1) and `staged_phase2b_w2/` (W2).
- **Rejection Breakdown (`17,280` rows; `15,902` valid JSON, `1,319` `finish_reason=length`, `435` empty):** `ERR_LEAN_COMPILE_FAIL=7,191`, `ERR_JSON_PARSE=883`, `ERR_EMPTY_CONTENT=435`, `ERR_TRACK_B_TARGET_THM_MISMATCH=20`, `ERR_LEAN_TIMEOUT=15`, `ERR_LEAN_NO_THEOREM=14`, `ERR_LEAN_VACUOUS_TRUE=14`, `ERR_LEAN_FORBIDDEN_TOKEN:sorry=8`, `ERR_LEAN_MISSING_AXIOM_LINE=5`, `ERR_LEAN_MISSING_THEOREM_BODY=4`, `ERR_LEAN_VACUOUS_TRUE_META=1`.

| Wave | Shard (`track_b_p2b_ember_*`) | Status | Comp / Amb | Valid JSON | Verified Files (`%`) | Verified Thms | `lc_rc` | Actual USD | Verified SHA-256 (`12c`) |
| :---: | :--- | :--- | :---: | ---: | ---: | ---: | :---: | ---: | :--- |
| W1 | `discrete_group_ring` | `verified_lean_kernel` | `720 / 0` | `715` | `482` (`66.9%`) | `1,518` | `0` | `$0.979249` | `0f20e9b29b1f` |
| W1 | `nt_bezout_gcd` | `verified_lean_kernel` | `720 / 0` | `696` | `439` (`61.0%`) | `1,377` | `0` | `$1.150389` | `6850f20fd37c` |
| W1 | `coding_const_weight` | `verified_lean_kernel` | `720 / 0` | `678` | `333` (`46.3%`) | `1,033` | `0` | `$1.353724` | `4b25a96fbe7f` |
| W1 | `ineq_cauchy_amgm` | `verified_lean_kernel` | `720 / 0` | `645` | `440` (`61.1%`) | `1,339` | `0` | `$1.331141` | `256e1999acce` |
| W1 | `matrix_trace_transp` | `verified_lean_kernel` | `720 / 0` | `689` | `431` (`59.9%`) | `1,487` | `0` | `$1.308672` | `0e3d3cc7c1ae` |
| W1 | `spectral_walsh_hadamard` | `verified_lean_kernel` | `720 / 0` | `642` | `395` (`54.9%`) | `1,579` | `0` | `$1.565065` | `0c8d0273995b` |
| W1 | `conc_dag_toposort` | `verified_lean_kernel` | `720 / 0` | `691` | `275` (`38.2%`) | `1,102` | `0` | `$1.387371` | `f90130f16c0d` |
| W1 | `comb_catalan_dyck` | `verified_lean_kernel` | `720 / 0` | `619` | `309` (`42.9%`) | `1,099` | `0` | `$1.560664` | `d9d4570fc9d0` |
| W1 | `discrete_poset_galois` | `verified_lean_kernel` | `720 / 0` | `704` | `352` (`48.9%`) | `1,075` | `0` | `$1.038065` | `d615be8578b9` |
| W1 | `nt_crt_inverses` | `verified_lean_kernel` | `720 / 0` | `713` | `481` (`66.8%`) | `1,677` | `0` | `$1.063588` | `e48d4580002c` |
| W1 | `coding_syndrome_gf` | `verified_lean_kernel` | `720 / 0` | `571` | `293` (`40.7%`) | `1,010` | `0` | `$1.579415` | `b291ccd8c409` |
| W1 | `ineq_banach_contr` | `verification_failed` (`<25%`) | `720 / 0` | `588` | `174*` (`24.2%`) | `0*` | `0` | `$1.618929` | `20ba04e94935` |
| W1 | `matrix_gram_psd` | `verification_failed` (`<25%`) | `720 / 0` | `489` | `171*` (`23.8%`) | `0*` | `0` | `$1.820697` | `84b008f87bfa` |
| W1 | `spectral_feistel_arx` | `verified_lean_kernel` | `720 / 0` | `630` | `256` (`35.6%`) | `851` | `0` | `$1.581825` | `7dc780b1ffe3` |
| W2 | `conc_cas_epoch` | `verified_lean_kernel` | `720 / 0` | `718` | `428` (`59.4%`) | `1,478` | `0` | `$0.991429` | `38c30bb762b7` |
| W2 | `comb_stirling_derang` | `verified_lean_kernel` | `720 / 0` | `634` | `400` (`55.6%`) | `1,283` | `0` | `$1.465923` | `cc195d950174` |
| W2 | `discrete_poly_horner` | `verified_lean_kernel` | `720 / 0` | `651` | `356` (`49.4%`) | `1,163` | `0` | `$1.504234` | `99c7b0893892` |
| W2 | `nt_totient_padic` | `verified_lean_kernel` | `720 / 0` | `711` | `482` (`66.9%`) | `1,518` | `0` | `$1.097363` | `cf6836786bda` |
| W2 | `coding_gray_cyclic` | `verified_lean_kernel` | `720 / 0` | `677` | `321` (`44.6%`) | `1,153` | `0` | `$1.481250` | `d2ffd3aea525` |
| W2 | `ineq_interval_mono` | `verified_lean_kernel` | `720 / 0` | `704` | `316` (`43.9%`) | `1,173` | `0` | `$1.184898` | `49d4bbab252e` |
| W2 | `matrix_nullspace_schur` | `verified_lean_kernel` | `720 / 0` | `622` | `332` (`46.1%`) | `1,190` | `0` | `$1.478955` | `8ef14c2d91ae` |
| W2 | `spectral_bitpack_morton` | `verified_lean_kernel` | `720 / 0` | `701` | `443` (`61.5%`) | `1,463` | `0` | `$1.104359` | `9e10d945a4db` |
| W2 | `conc_merkle_mvcc` | `verified_lean_kernel` | `720 / 0` | `703` | `311` (`43.2%`) | `1,189` | `0` | `$1.238411` | `bb19d730c11f` |
| W2 | `comb_hall_matching` | `verified_lean_kernel` | `720 / 0` | `711` | `470` (`65.3%`) | `1,385` | `0` | `$1.020259` | `715982083c5b` |
| **ALL** | **`24` Shards (`22` Saved + `2` Floor)** | **`22` PASS / `2` `<25%`** | **`17,280 / 0`** | **`15,902`** | **`8,345` (+`345*`)** | **`28,142`** | **`24/24=0`** | **`$31.905875`** | **`NON600=0`** |

*\*`ineq_banach_contr` (`174`) and `matrix_gram_psd` (`171`) passed `leanchecker --fresh RC=0` (`345` files) but were honestly excluded from `verified_outputs/` by the `25%` (`180/720`) Phase-2 shard acceptance floor (`REPRO2`).*

---

## 4. Operational Hardening Note (`K-06` Orphan Reaper)
- During `spectral_bitpack_morton` bisection, `run_meta_wave2.py:5416` (`subprocess.run([lake_bin, "build", ...], timeout=...)` without `start_new_session=True` + `os.killpg`) orphaned hanging `BitVec` `decide` child `lean` procs (`PPID=1203`, caught in `#7224`). Immediate orphan reaping + a scoped self-terminating reaper kept host `MemAvailable` healthy through completion (`ORPHAN_LEAN=0`). Recommended future `run_meta_wave2.py` hardening: `start_new_session=True` + `os.killpg` on `TimeoutExpired`.
