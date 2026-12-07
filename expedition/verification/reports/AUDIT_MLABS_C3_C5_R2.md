# Blinded External Audit Report — `EXP-MLABS-C3-C5-EXACT-BRIDGE` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/mlabs_c3_c5_exact_bridge/` (`14` files, `7,143` lines, `356,440` B: `280/280` Pure-`Init` Lean `4.36.0` public theorems [`185+47+48`] + `34` private helpers in `MLabsC3C5Bridge` + `VerifyAxioms.lean`, exact-$\mathbb{Q}$ oracle `oracle.py`, unit/tamper/R5 suite `test_oracle.py`, signed `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `README.md`, `SHA256SUMS`) + companion parity dossier `$HOME/Projects/expedition/verification/reports/MLABS_C3_C5_PARITY_REPORT.md` (`127` lines, `22,117` B, `sha256:aacd83fe8f61e23957daa408ead6d90f18986955245bc2f9d99632422101d9f4`, cross-checked against `18` live local repository checkouts, `5` staging checkouts, `2` file anchors, and live `holoemit@e0e843e3a118`).
- **Audit Round:** `R2` (Cross-Architecture Zero-Trust Blinded External Closure & Regression Audit vs R1 `qwen`/`qwen4-max`, `SOP-11` / `H4` strictly non-Claude domain, CPU-only / `0` GPU / `0` edits to target study or source repos).
- **Timestamp (UTC):** `2026-12-03T23:45Z`
- **External Auditor Harness / Model Provenance:**
  - **`hermes` / `tencent/hy4`** (Nous Portal `Hermes Plus` subscription, `$0` credits, `0` Claude per `H4`) invoked via `HERMES_IGNORE_RULES=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --read-only --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/mlabs_c3c5_r2_audit/r2 --prompt $HOME/.cache/aletheia-snaps/mlabs_c3c5_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/mlabs_c3c5_r2_audit/EXT_R2.log --timeout 1200`. Per `HERMES_HY4_RECIPE.md` §2B, `ext_worker_run.py --cli hermes` dispatches classic `hermes chat --query-file ... --oneshot -Q --max-turns 48 --run-budget 1200 --in ... -m tencent/hy4` (`--safe-mode` rejects `--run-budget` under `v0.23.4` gateway dispatch, and `-t ""` disables snapshot file inspection tools); strict read-only isolation was enforced via `HERMES_IGNORE_RULES=1`, `PYTHONDONTWRITEBYTECODE=1`, prompt read-only constraints, and `chmod -R a-w` on `$HOME/.cache/aletheia-snaps/mlabs_c3c5_r2_audit/r2/`.
  - **External Outcome:** `ext_worker_run` **`rc=0`**, `elapsed=682.6s`, `homing=UNCERTAIN p_fail=0.58 score=-0.17 (0.2ms)`, `session_id=local-4656b89543441368e198d0343b670d74b8e414674a70dbbf71e65a22fd6299e1`; strictly blinded prompt (`83` lines, `11,365` B, `sha256:4b8fa2b4d682ef5840c1e73b45e76da36da16a6d235320c8779ed5ba8af9eb8a`, `0` model/vendor/tier/CLI/internal-worker names or host paths, `PROMPT_CLEAN=1`, `aletheia audit-check --safety-scan --include-host-hygiene` `0` findings); verbatim raw critique archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_MLABS_C3_C5_R2_HERMES.md` (`85` lines, `19,992` B, `sha256:28fd0875c7c8a879e68c7518fad38a1c3b525cbb0b55efe9ee0df506fd08bc2`, `audit-check` `0` findings).
  - **Snapshot Parity & Cleanup:** `PRE_RO_SNAP_PARITY_RC=0`, `POST_RO_SNAP_PARITY_RC=0` (`26` files: `14` study + `11` `holoemit_lean` + `1` parity report; `0` `.lake`, `0` `__pycache__`), snapshot + empty parent dir deleted via `rmdir` -> **`SNAP_GONE=1`**, `PYCACHE=0`.
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 0`** — **ALL `14/14` R1 findings CLOSED (`4/4 P1` + `10/10 P2`)**)
  - Blinded `hermes` / `tencent/hy4` returned **`VERDICT: PASS`** (**`COUNTS: P0=0 | P1=0 | P2=0`**), independently confirming **all `4/4 P1` and `10/10 P2` closures** across all `26` snapshot files with `0` newly introduced P0/P1/P2 defects and recording `2` non-blocking advisory notes (both explicitly verified as non-defects by live host checks).
  - Independent router deterministic verification reproduced cold Lean `4.36.0` `lake build -R` (`RC=0`), `-DwarningAsError=true` (`RC=0`, `5/5` files), `VerifyAxioms.lean` (`280/280` literal `[]` exact ordered match), `leanchecker --fresh MLabsC3C5Bridge` (`RC=0`), `FullEnvAudit.lean` (`883` constants, `NON_INJEQ_BAD=0`, `FORBIDDEN_ANYWHERE=0`), live `holoemit@e0e843e3a118` `leanchecker --fresh` (`RC=0`), `3x -I -B` bit-identical parity (`6/6` tests, `16/16` R5), `--live-lean --check` exact `STAGE1_VERDICT.json` match, `aletheia mutate` **`142/142 (100.0%)`** on both default and `--guards require_ok`, `aletheia audit-check` **`0` findings**, `sha256sum -c SHA256SUMS` **`13/13 OK`**, and `25/25` live repository/file commit pins.

---

## 1. Audited Target SHA-256 Manifest (`14` Study Files + Parity Report)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `mlabs_c3_c5_exact_bridge/README.md` | 62 | 8,530 | `f4b89bc31e30a40a8d2a1c8a5625d0fe3a86a3ea687ea558dd25235ff3f8a8e7` |
| `mlabs_c3_c5_exact_bridge/SHA256SUMS` | 13 | 1,169 | `4a96e1cf110caf3a5c32dea955a94ed5cc14765ea3a4d052c973a5b769b6b34f` |
| `mlabs_c3_c5_exact_bridge/STAGE1_REPORT.md` | 44 | 3,729 | `50f8444493f66e21d86e619f5ece107b8cc537c6aec08625776022ffbc858629` |
| `mlabs_c3_c5_exact_bridge/STAGE1_VERDICT.json` | 1 | 6,711 | `57176424fc46a8df3333e19c88bac613f4ac5e641179f000936b0271a73414d1` |
| `mlabs_c3_c5_exact_bridge/lean/MLabsC3C5Bridge.lean` | 9 | 295 | `18ced11ab711241f9a98c012b35735a14cec145673ae8a79c0003e6020c5a7b3` |
| `mlabs_c3_c5_exact_bridge/lean/MLabsC3C5Bridge/C3ObstructionGame.lean` | 1,703 | 91,685 | `620b75f23b7b436a63b1c24e91711bb063ab722100e0633b1adc00a18917f8e6` |
| `mlabs_c3_c5_exact_bridge/lean/MLabsC3C5Bridge/C5MantissaCliffs.lean` | 1,204 | 56,732 | `fcd2b4314cd7d0260e8fc8d0fe3aa9c24a345894c2f9451f38fd544e4c700cea` |
| `mlabs_c3_c5_exact_bridge/lean/MLabsC3C5Bridge/ZeroAxiomRing.lean` | 1,284 | 60,428 | `add828f4bc1d310d88c0c3db0faf27576a3ee5f7307527d4c3f39c920b5aa375` |
| `mlabs_c3_c5_exact_bridge/lean/VerifyAxioms.lean` | 292 | 13,603 | `164f0291a8e9df23e7a89ec1ebc27b6c6c3130b3f0f55a2bc2345779e4bbdd73` |
| `mlabs_c3_c5_exact_bridge/lean/lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `mlabs_c3_c5_exact_bridge/lean/lakefile.toml` | 6 | 119 | `e8b9781d1aa37a1790ef45aa10402efff61599dba6bcf262991ebe129d9d7c45` |
| `mlabs_c3_c5_exact_bridge/lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `mlabs_c3_c5_exact_bridge/oracle.py` | 2,059 | 82,449 | `776c62177d12d46fcbeaf3687953bf8bc58db54bd7778f3c774a4643eb03aeb0` |
| `mlabs_c3_c5_exact_bridge/test_oracle.py` | 461 | 30,872 | `87e99252f12a49d2fc07e5000c37788e419e8f9b3ec41bdaffa843591234c60f` |
| `verification/reports/MLABS_C3_C5_PARITY_REPORT.md` | 127 | 22,117 | `aacd83fe8f61e23957daa408ead6d90f18986955245bc2f9d99632422101d9f4` |
| **Total (`15` audited + `11` `holoemit_lean` in RO snap)** | **7,270** | **378,557** | `POST_RO_SNAP_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`, `SNAP_GONE=1`) |

---

## 2. Independent Deterministic Host Verification Receipts (CPU-Only)

- **Isolated Lean `4.36.0` Kernel, Checker, & Full-Environment Audit (temp copy cleaned):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`; `lake-manifest.json` `"packages": []`.
  - Cold `lake build -R MLabsC3C5Bridge`: **PASS (`RC=0`, `10` jobs)**.
  - `lake env lean -DwarningAsError=true` across all `5` files (`MLabsC3C5Bridge.lean`, `ZeroAxiomRing.lean`, `C5MantissaCliffs.lean`, `C3ObstructionGame.lean`, `VerifyAxioms.lean`): **PASS (`RC=0`, `0` warnings/errors)**.
  - `lake env lean -DwarningAsError=true VerifyAxioms.lean`: **PASS (`RC=0`, `280` lines)** — all `280/280` literally print `does not depend on any axioms` (`0` non-empty axiom lines), with `exact_ordered_match=True` against all public `theorem` declarations (`185` `ZeroAxiomRing` + `47` `C5MantissaCliffs` + `48` `C3ObstructionGame`, plus `34` `private theorem` helpers = `314` total theorem declarations).
  - `lake env leanchecker --fresh MLabsC3C5Bridge`: **PASS (`LEANCHECKER_RC=0`)**.
  - `FullEnvAudit.lean` (`Lean.collectAxioms` over `env.constants.toList` for all `MLabsC3C5Bridge.*` & `_private.MLabsC3C5Bridge.*` constants): **`FULL_ENV_TOTAL=883`** (`399` theorem constants, `72` private constants incl. all `34` private helpers), **`INJEQ_PROPEXT=22`** (exclusively Lean-elaborated `*.injEq` constructor equality lemmas), **`NON_INJEQ_BAD=0`**, **`FORBIDDEN_ANYWHERE=0`** (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`).
  - Quote/banned-decl check across study `.lean` files: `0` quote characters, `0` `protected`/`lemma`/indented-`theorem`/`axiom`/`sorry`/`admit`/`native_decide`/`set_option`/`implemented_by`/`extern`/`partial` in executable Lean code.
- **Live `holoemit @ e0e843e3a118` Kernel Verification (isolated temp copy cleaned):**
  - `lake build HoloEmit`: **PASS (`RC=0`, `14` jobs)**; `lake-manifest.json` `"packages": []`.
  - `lake env lean AxiomAudit.lean`: **PASS (`RC=0`, `24/24` lines)** — `20/24` `[propext, Quot.sound]`, `4/24` `[propext]`, `0` `Classical.choice`, `0` `sorryAx`.
  - `lake env leanchecker --fresh HoloEmit`: **PASS (`HOLOEMIT_LEANCHECKER_RC=0`)**.
- **Zero-Env `3x -I -B` Python Parity & Live-Lean Check (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
  - `test_oracle.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`)**, `6/6` tests OK.
  - `oracle.py --test` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`)**, BIT-IDENTICAL, `sha256:79a7d1b1303a760e216c2c65255fd9d6a1c8c1730873fd93e6f7adfe90463c40` (`16/16` R5 controls caught).
  - `oracle.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`)**, BIT-IDENTICAL, `sha256:d0523c95bdd61e47149ac3eac4204805115bfba22ba9ef638baf34224025f644`.
  - `oracle.py --live-lean --check`: **PASS (`RC=0`)**, `stdout` `sha256:57176424fc46a8df3333e19c88bac613f4ac5e641179f000936b0271a73414d1` (exact match to `STAGE1_VERDICT.json`, `payload_sha256=441ac4da0e8a9432a4ba0479e2d35586738201eb7e0a4dda5015f52c50ee0ba7`).
  - Independent AST scan of `oracle.py` and `test_oracle.py`: `0` float literals, `0` bare `assert`s, `0` `float`/`round`/`eval`/`exec`/`__truediv__` calls, all `ast.Div` nodes are `pathlib.Path` `/` joins.
  - `sha256sum -c SHA256SUMS`: **PASS (`RC=0`, `13/13 OK`)**.
- **Mutation Testing (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate .../oracle.py --work-root .../mlabs_c3_c5_exact_bridge --test-cmd "python3 -I -B test_oracle.py" --workers 4 --max-mutants 0`):**
  - **Default auto-detected (`local_wrappers_detected=["require_ok"]`):** **PASS (`142/142` killed, `100.0%`)**, `0` survived, `truncated=false`, `null_mutant="passed"`.
  - **Explicit `--guards require_ok`:** **PASS (`142/142` killed, `100.0%`)**, `0` survived, `truncated=false`, `null_mutant="passed"`.
- **Aletheia Static & Host-Hygiene Audit (`aletheia audit-check`):**
  - Study directory (`--lean-audit --allow-project-import MLabsC3C5Bridge --scripts .../oracle.py .../test_oracle.py --safety-scan --include-host-hygiene`): **PASS (`status=PASS`, `0` findings)**: `files_scanned=14`, `py_files_scanned=2`, `json_files_scanned=2`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `lean_files_checked=5`, `lean_findings_count=0`, `safety_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `symlink_count=0`, `path_findings_count=0`.
  - Companion report `MLABS_C3_C5_PARITY_REPORT.md` (`--safety-scan --include-host-hygiene`): **PASS (`status=PASS`, `0` findings)**.
- **Live Parity Commit & Anchor Verification (`25/25` Exact Match):**
  - Checked all `18` repository `HEAD`s + `5` `publish/` staging `HEAD`s + `2` SHA-256 file pins in `MLABS_C3_C5_PARITY_REPORT.md` §1 (`11-40`): **`25/25` match disk `HEAD`/SHA-256 verbatim** (incl. `wc-spec` at `0ce4143fbb05` with original `a2156748076b` annotation).

---

## 3. Round-1 Finding Closure Matrix (`4/4 P1` + `10/10 P2` = `14/14 CLOSED`)

| R1 ID | Status | Verified Closure Evidence (`file:lines`) |
|---|---|---|
| **`P1-1`** | **`CLOSED`** | `C5MantissaCliffs.lean:190-247, 546-777, 863-867`: `subUnityRneCarry` uses genuine `divModFuel num (f+3) 4` + `rneMod4Step`, `subUnityMulRne` uses `2 * rneDivGridFuel (f+2) (h*g) (2^(f+3))`, and `bf16CarryIter g (t+1)` recurses on `subUnityMulRne 7 (bf16CarryIter g t) g`; proves `subUnityRneCarry_spec`, `subUnityMulRne_unity_spec`, `carry_scan_freeze_universal`, `bf16_carry_511_512_freezes_forever`, and `bf16_carry_tie_even_and_decay` (`509 -> 508`, `g=510: 512 -> 510 -> 508`). `oracle.py:341-394, 689-696, 1814-1816` & `test_oracle.py:114-140` enforce simulation, `R5_15`, and tie/decay unit tests. |
| **`P1-2`** | **`CLOSED`** | `ZeroAxiomRing.lean:747-1282`: proves commutative `GZ` ring laws, conjugation homomorphisms, and `gzNormSq_mul`, plus `Q` equivalence/congruence/ring laws, order compatibility (`qLe_trans`, `qLe_add`, `qMul_le_mul_of_nonneg_left`), and constructive `qInv_exists_of_ne_zero` (`185` public theorems total). `VerifyAxioms.lean:9-292` matches `185+47+48 = 280` public theorems 1:1 with literal `[]`; `README.md:5-6, 34` and `MLABS_C3_C5_PARITY_REPORT.md:102-106` align. |
| **`P1-3`** | **`CLOSED`** | `C3ObstructionGame.lean:1150-1703`: formalizes faithful `W32`, all `12` `HoloInsn` constructors matching `holoemit/lean/HoloEmit/IR.lean:70-83`, and exact `evalHoloRhs` matching `IR.lean:127-140` (`&&& 31` shift masks, `lop3Bit` minterm index `4a+2b+c`, `popc`, `cmpEq`, `selp`); proves non-vacuous `holoemit_single_insn_cannot_add32`, `holoemit_bitwise_prog_cannot_add32`, `holoemit_warp_shuffle_unreachable`, and `holoemit_ir_arithmetic_gap_obstruction`. |
| **`P1-4`** | **`CLOSED`** | `C3ObstructionGame.lean:977-1146`: proves universal `herm2_schur_congruence_exact`, `herm2_psd_of_det_nonneg`, and `hermitian_3x3_schur_psd_witness` (`det(S) = 76`). `oracle.py:878-931, 980-1070, 1378-1390, 1817-1819, 1859-1886` & `test_oracle.py:222-266`: genuine `check_hermitian_3x3_schur_psd` (`6x6` real lift inertia `[6,0,0]`, `R5_16`) and exact RREF/nullspace `compute_g5_07_cross_polytope_rank` (`diag(3,2)`: `0!=1`; `3I`: `1!=2`; `n=3 diag(3,2,2)`: `1==1`) cleanly drive `STAGE1_VERDICT.json` & `KG2`. |
| **`P2-1`** | **`CLOSED`** | `README.md:8-27` separates Lean-proved vs oracle-verified items; `oracle.py:440-488` (`compute_int8_hadamard_peaks`) constructs explicit `Block-H2`, `WHT_8`, `H_4` matrices deriving `78`/`156`/`28`; `C5MantissaCliffs.lean:916-978` proves universal signed-`Z` `blockH4_vnni_exact_bound`. |
| **`P2-2`** | **`CLOSED`** | `C5MantissaCliffs.lean:321-322, 366-428` enforces `v < 2^(p+1)` in `RneBinadeSpec`, `rneBinade_total`, `rneBinade_unique`, and proves universal `rneBinadeEval_spec`; `test_oracle.py:102-112` tests exact binade boundary rejection. |
| **`P2-3`** | **`CLOSED`** | `C5MantissaCliffs.lean:860-867`, `README.md:12`, and `oracle.py:692-696` accurately state `g = 511/512` itself is exact in FP32 (`511*2^15 <= 2^24`), while multi-step products exceed 24 bits (`511^3 > 2^24`). |
| **`P2-4`** | **`CLOSED`** | `oracle.py:176-198` runs `_validate_exact_json_value` inside `canonical_json_bytes` (rejecting `float`, non-`str` keys, unsupported types, depth `> 64`, ints `> 3321` bits); tested in `test_oracle.py:49-62`. |
| **`P2-5`** | **`CLOSED`** | `oracle.py:229-255, 294, 1624-1733`: `atomic_write_bytes` uses `O_CREAT\|O_EXCL\|O_NOFOLLOW\|O_CLOEXEC` + `fsync` + `os.replace`; `RecursionError`/`SubprocessError`/`OSError` wrapped in `BridgeError`; `validate_live_lean_results` enforces `-DwarningAsError=true` (`0` stderr) and exact `280`-theorem name set equality (`test_oracle.py:416-439` rejects `T0..T279` & `[propext]`). |
| **`P2-6`** | **`CLOSED`** | `oracle.py:1434-1551` (`strip_lean_comments_and_strings`) handles nested `/- ... -/`, line `--`, char literals, `r#"..."#`, and `s!"..."`/`ident!"..."` `{...}` brace stacks; tested in `test_oracle.py:318-332, 360-364`. |
| **`P2-7`** | **`CLOSED`** | `oracle.py:128-130, 154-173, 803-813, 1073-1092, 1122-1146, 1263-1289` enforces `_SCHUR_INDEFINITE_CODES` whitelist (`test_oracle.py:233-236`) and shape/symmetry/nonempty/`type(x)` guards across C3 & exact-`Q` paths. |
| **`P2-8`** | **`CLOSED`** | `oracle.py:548-586, 703-723, 1306-1313, 1780-1782`: `R5_04` gates `lsb_caught == 48` (0/48 caught -> `C5_UPPER_PARITY_BLIND`), key renamed `per_epoch_bitplane_partition`, exhaustive `2048`-codeword SECDED (`2048/32768/245760`), non-trivial `G_B != G_A` positive (`[8,0,0]`) and singular (`[1,1,0]`) `Q_stack`. |
| **`P2-9`** | **`CLOSED`** | `README.md:61` includes `--scripts oracle.py test_oracle.py`; `MLABS_C3_C5_PARITY_REPORT.md:11-40, 62-74` lists all `25` repo/file pins cleanly, harmonizes §2.2 TCB wording, and pins `IR.lean:166-284`, `EmitPTX.lean:82-85, 118-137`, `Proofs.lean:698-703`. |
| **`P2-10`** | **`CLOSED`** | `C3ObstructionGame.lean:248-261, 703-770`: dead `h2b_sq` removed, `schur2_not_psd_of_neg_pivot`, `kreinInner_eigen_pairing_zero`, `krein_neg_subspace_blocks_psd_congruence`, and non-vacuous $m=2, n=1$ Farkas in `c3_obstruction_game_master`; `README.md:22` distinguishes soundness vs weak duality; `C5:494-497` explains `wmax65WitnessUnits`. |

---

## 4. New Findings (`P0: 0 | P1: 0 | P2: 0`) & Non-Blocking Advisory Notes

Zero new `[P0]`, `[P1]`, or `[P2]` defects were identified across any of the `26` audited files. External `hermes` / `tencent/hy4` recorded two non-blocking advisory notes (both explicitly verified as `0`-defect observations):

1. **Advisory Note A (`holoemit_ir_arithmetic_gap_obstruction` scope vs unrolled ripple-carry):** `C3ObstructionGame.lean:1687-1701` rules out single-instruction 32-bit add (`12/12` constructors), arbitrary-length bit-local 6-op programs (`isBitLocalInsn`), and arbitrary-length all-12-op cross-lane shuffles/butterflies; it does not forbid a multi-instruction unrolled ripple-carry loop using `shlImm`. Shipped prose (`STAGE1_REPORT.md:29`: `"0 native add/carry/shuffle"`; `MLABS_C3_C5_PARITY_REPORT.md:68-72`: `"0 arith/FP/mem"`) already states this accurately — zero overclaim.
2. **Advisory Note B (`verify_lean_static` column-0 `^theorem` scope):** `oracle.py:1576-1602` scans column-0 `^theorem` declarations (`280` public theorems) and `FORBIDDEN_LEAN_TOKENS` omits `propext`/`Quot.sound`/`Classical.choice`. Live kernel gating (`VerifyAxioms.lean` `280/280` literal `[]`) already catches any axiom transitively reachable from any public theorem, and our independent `FullEnvAudit.lean` verified all `883/883` environment constants (`34/34` private helpers included) have **`NON_INJEQ_BAD=0`** and **`FORBIDDEN_ANYWHERE=0`**.
