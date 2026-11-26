# Foundation-0/aletheia Tracks S119–S120 External Pre-PR Sign-Off Audit (`AUDIT-217-S119-S120-EXT`)

- **Date:** `2026-11-26`
- **Target Repository:** `Foundation-0/aletheia` (`isPrivate == false` verified; staged clone read-only, `0` pushes)
- **Branch / Commit:** `d30e484d8a8d46fc13557de1d576852abc42e0bc` (`+1` DCO commit off `origin/main @ 00e83534d0f9`, `Signed-off-by: shahid arifuddin <shahid@askaconsult.com>`, `git merge-tree --write-tree origin/main HEAD == RC=0`, `20` additive files `+6563/-0`, mode `100644`, `20/20 PRE == POST SHA-256`, `DIRTY=0`)
- **Router Protocol:** `SOP-11` (`ZERO` model, vendor, tier, or CLI harness identity in delegated prompts; provenance recorded strictly in this persisted report & `verification/AUDIT_LOG.md`)
- **Final Verdict:** **`PASS`** (Ready for Ready PR! Verified across **3 distinct non-Gemini external CLI families** + full local `aletheia` CI/`audit-check`/`mutate` suite: **`0` blockers / `0` mathematical or Lean gaps**; `aletheia-ci.yml` `evidence/*/test_*.py` loop **`165/165 RC=0` ×3 `-I` modes** (`55` test files incl. all `4` S119/S120 scripts), `tests/run_all.py` **`188/188 OK` + `13/13 = 100.0%`**, `S119` `mutate` **`61/61 = 100.0%`**, `S120` `mutate` **`27/27 = 100.0%`**, `aletheia audit-check --lean-audit PASS` on BOTH `track-s119` and `track-s120`, `env -i HOME=/nonexistent` elan-proxy live Lean `4.36.0` **`#46–#50` `RC=0`**, absent-Lean **`OK (skipped=2)`** on both tracks, and `4` non-blocking `LOW`/`INFO` hardening notes documented below.)

---

## 1. Provenance & 3-Family External Verification Cohort

| Slot | Model / CLI Harness | Mode / Constraints | Raw Result | Verdict |
|---|---|---|---|---|
| External Verifier 1 (Git, Manifest, Lean Spec, 3-Mode JSON Parity) | `claude 2.1.332` | Read-only `--tools Read,Grep,Glob,Bash` (session `5a200249-4bf8-4573-aea0-431709fff1ea` recovered via `--resume --tools "" --max-turns 1`, `SOP-11`) | `6,894 B`, `RC=0` | **`PASS`** (Steps 1–3 `PASS`; Step 4 Lean/env covered locally & by cohort below; leftover `/tmp/grk_audit*` verified absent `NO_GRK_TMP`) |
| External Verifier 2 (Independent Exact Arithmetic & Live Lean Replay) | `grok 1.0.92` (`-m grok-4.7`) | Read-only `--reasoning-effort high --always-approve --no-memory` (`01a21663-34cc-7803-af55-6b5c2cb186b1`) | `2,055 B`, `RC=0` | **`PASS`** (`None`) |
| External Verifier 3 (Red-Team Edge Inputs, R13b/R12 Security & AST Hygiene) | `vibe 3.1.4` (`--model zai-glm-5-3-flash`) | Read-only `--enabled-tools bash` (session `b5f90e4c-90d3-f62a-68c5-78ccf766dad0` resumed, `52` edge probes + `58` R13b/R12 + `8/8` AST/`py_compile`) | `5,074 B`, `RC=0` | **`PASS`** (`3` `LOW` + `1` `INFO` non-blocking hardening notes) |
| Local `aletheia` CI, `audit-check` & `mutate` Suite | `/usr/bin/python3` `-I -B`/`-I -O -B`/`-I -B -W error`, `aletheia` CLI | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`, `DEVOPENS=0` spy | All gates `RC=0` (`165/165` CI + `188/188` + `61/61` + `27/27`) | **`PASS`** |

---

## 2. Shipped File Checksums (`20/20 PRE == POST SHA-256 OK`, `DIRTY=0`)

| Track | File | Verified SHA-256 |
|---|---|---|
| `track-s119-barrington-su2-dag-compiler` | `README.md` | `49a9ea6aef404c5079178c9507c9c1a5a6711ba1778c442d671312ac30c3a878` |
| `track-s119-barrington-su2-dag-compiler` | `REPORT_S119_SPINOR_BARRINGTON_DAG.md` | `7f74293da77e44a380432399e2bddc54bf3b272bd91b155021f2d6a03d533155` |
| `track-s119-barrington-su2-dag-compiler` | `barrington_su2_dag_compiler.py` | `0b89e57a63502f4a2026ab9d871d2fbf30e1cefe04f72c0fcfc60f04694f6916` |
| `track-s119-barrington-su2-dag-compiler` | `test_s119_barrington_r5.py` | `33c6911d99816e8d9cfa65b3703cd0862b510b011b74dc4f25c093134cc54c31` |
| `track-s119-barrington-su2-dag-compiler` | `test_s119_lean_r5.py` | `2fc1750eece37eb7cde06d9982342cd89a7eef64e3a1b4ca878f8c6f1f5a401b` |
| `track-s119-barrington-su2-dag-compiler` | `lean/HoloSphereSpinorBarrington.lean` | `972c14c36e991ab4b4c6a342bb24c499e8d7deb68749ba175d8af6893500e37e` |
| `track-s119-barrington-su2-dag-compiler` | `lean/README.md` | `365564c2828c567e1f5a322fabf56257732b433c5b5f4291eccca45526f8926d` |
| `track-s119-barrington-su2-dag-compiler` | `lean/lakefile.toml` | `0412f32d9a089cc57e422ed1bd04cc57ad4b4069f55c338a1b0fd496268e2501` |
| `track-s119-barrington-su2-dag-compiler` | `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `track-s119-barrington-su2-dag-compiler` | `lean/verify_s119_lean_r5.py` | `3c17ad490705a0b0da2051912077e01bf2370d77ff110327e1f018d772ca653e` |
| `track-s120-cross-spine-bridge11-12` | `README.md` | `3d486617750ff85da22e92dc5b6d77967249a96d71bb21c148ce20ca7ea714e8` |
| `track-s120-cross-spine-bridge11-12` | `REPORT_S120_BRIDGE11_12.md` | `c1fde0c28b05852afd47a78346101d84218164a2bcaade41ddb2fdd593abce10` |
| `track-s120-cross-spine-bridge11-12` | `s120_bridge11_12_certifier.py` | `e70a3d072856ecf1afdcbd97632e1e519bd3e33ffd6698f7078ea75c2c7d9461` |
| `track-s120-cross-spine-bridge11-12` | `test_s120_bridge11_12_r5.py` | `2e59eb5e964732c3f52fc0be8c13ed3cf79859b02a32b933477b8a4ae8648970` |
| `track-s120-cross-spine-bridge11-12` | `test_s120_lean_r5.py` | `701b69e88b86a77a3cdaeaa5b80ed2fb6ed7d24a266211c4b11a60ef899a77b5` |
| `track-s120-cross-spine-bridge11-12` | `lean/HoloSphereCrossSpineBridges.lean` | `2381dd26ca5c8411e5e8b427a820a50e277938b5c3e93f59d9e8143a8ab5b040` |
| `track-s120-cross-spine-bridge11-12` | `lean/README.md` | `8d30b71cfe34ab9b197a91a0270fbdf5a3827ad4a5af17e8c34c0431dba799a1` |
| `track-s120-cross-spine-bridge11-12` | `lean/lakefile.toml` | `e94f3d563e2499bd324e63468b8d22b74e04cc957bde665f41c35bd9cdbce1b2` |
| `track-s120-cross-spine-bridge11-12` | `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `track-s120-cross-spine-bridge11-12` | `lean/verify_s120_lean_r5.py` | `0f2edeb37200372cc326899cb321b1fab288176517898c06b0372618fe63bb44` |

---

## 3. Verification Results & Non-Blocking Hardening Notes

### Core Verification & Mathematical / Lean Consensus (`100% PASS`)
- **Git, DCO & Manifest:** `d30e484d8a8d46fc13557de1d576852abc42e0bc` is `1` DCO-signed commit ahead of `origin/main` (`00e83534`), `git merge-tree --write-tree origin/main HEAD == RC=0`, `20` files mode `100644`, `18/18` README manifest & REPORT SHA/byte/line rows match (`README.md` excluded self-listing by design).
- **Lean `4.36.0` Fidelity & Live Axioms (`#46–#50`):** Import-free pure `Init` headers (`0` `axiom`, `sorry`, `native_decide`, `opaque`, `unsafe`, `implemented_by`, `extern`; `Classical` only in comments; `33` & `29` private helpers). Live `#print axioms` & theorem replay (`env -i` scrubbed + standalone):
  - `S119` (`3` theorems): `S119_LEAN_OK theorems=3 sha256=972c14c3… c10_hits=10 ord5_hits=0`; live axioms: `#46` `[]`, `#47` `["propext", "Quot.sound"]`, `#48` `["propext", "Quot.sound"]`.
  - `S120` (`2` theorems): `S120_LEAN_OK theorems=2 sha256=2381dd26… u4_comm=1024 2i_split=2/118`; live axioms: `#49` `["propext"]`, `#50` `["propext", "Quot.sound"]`. (`#50` scope info: universal `QuatZ` `qzNormSq=1` covers the `8` integer axis units; full `120`-element `2I` covered by `Fin 10 × Fin 12` enumeration.)
- **Independent Exact Arithmetic Replay (External Verifier 2):** From-scratch Python `-I -B` without repo imports verified `|2I|=120`, projective quotient `60`, `9` conjugacy classes `(1,1,20,30,12,12,20,12,12)`, commutator identity `Re([a,b]) = 1 - 2||a×b||^2` (`0/14400` mismatches), `[2I,2I]=2I`, Boolean `{+I,+tau0}` AND/NOT/NAND/fanout/OR/XOR/MAJ3 truth tables, `BRIDGE_11` `1024/1024` unipotent commutators `M(0, B(x,y))`, and `BRIDGE_12` `2/0/118` trichotomy with minimum `(3-sqrt(5))/2`.
- **3-Mode `-I` Parity, Hostile `env -i`, & Absent-Lean:**
  - `barrington_su2_dag_compiler.py --check` (`payload_sha256=009dd43173448ca38adeea9240365f3e3532d98eb622d50a56ee2ae35f097f97`), `--json` (`d34b4a32…` ×3), `s120_bridge11_12_certifier.py --check` (`payload_sha256=ad8f57e0d5aeae5fbaf7a5703f63954a66ae10ef5d019e62fc2ff6aa7ab9e0c0`), `--json` (`e5a13ae2…` ×3) bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`.
  - Under `env -i PATH="$HOME/.elan/bin:/usr/bin:/bin" HOME=/nonexistent LEAN_PATH=/tmp/poison ELAN_TOOLCHAIN=poison`: both `--verify-lean` CLIs exit `RC=0` and `test_s119_lean_r5.py` / `test_s120_lean_r5.py` pass `6/6 OK ×3` (`DEVOPENS=0`).
  - Absent Lean (`env -i PATH=/usr/bin:/bin HOME=/nonexistent`): both `test_s119_lean_r5.py` (`0.150s`) and `test_s120_lean_r5.py` (`0.241s`) exit cleanly with `Ran 6 tests ... OK (skipped=2)`.
- **Red-Team Edge Inputs, R13b/R12 & AST Hygiene (External Verifier 3):**
  - `52` hostile edge probes (`NaN`/`Inf`/`1e999`/negatives/bad shapes -> typed `ValueError`/`OverflowError`; `10**400` exact in `Q(sqrt(5))` & fails closed on `.to_float()`).
  - `46/46` R13b static pre-filter rejects + `6/6` negative-control passes (`0` fail-open); `16/16` `parse_and_audit_lean_axioms` rejects; `10/10` R12 hostile env checks (`LEAN_PATH`/`ELAN_TOOLCHAIN`/`LD_PRELOAD` scrubbed, missing `ALETHEIA_LEAN_BIN -> LEAN_EXEC_ERROR`); `0` bare asserts, `0` unseeded RNG, `0` GPU/device tokens, `8/8 py_compile PASS`.
- **Full Repo CI, `aletheia audit-check`, & `aletheia mutate`:**
  - `tests/run_all.py`: `Ran 188 tests ... OK`, `mutation_self_check_r5: 13/13 = 100.0%`, `self_audit_r1_r4: true` (`0` bare asserts, `RUN_ALL_RC=0`).
  - Exact `aletheia-ci.yml:159-166` loop (`evidence/*/test_*.py` across `-I -B`, `-I -O -B`, `-I -B -W error`): **`165 / 165` runs `RC=0`** (`NON_ZERO=0`), incl. `test_s119_barrington_r5.py` (`7/8/9s`), `test_s119_lean_r5.py` (`7/7/7s`), `test_s120_bridge11_12_r5.py` (`1/1/1s`), and `test_s120_lean_r5.py` (`40/38/38s`).
  - `aletheia audit-check` (`--lean-audit --strict-ancestors --safety-scan --strict-unseeded --json`): **`track-s119` `PASS`** (`10` files, `4/4` R4, `1` Lean, `leak=0, finding=0`) & **`track-s120` `PASS`** (`10` files, `4/4` R4, `1` Lean, `leak=0, finding=0`, uncontended default `120s` timeout: `33.2–35.6s/mode`; note under heavy concurrent CPU load `test_s120_lean_r5.py` exceeded `120s` inside an earlier overloaded batch before passing cleanly at `33–40s` uncontended).
  - `aletheia mutate --guards require_ok --max-mutants 0 --workers 8`: **`barrington_su2_dag_compiler.py` `61/61 = 100.0%`** (`survived=0, truncated=false`) & **`s120_bridge11_12_certifier.py` `27/27 = 100.0%`** (`survived=0, truncated=false`).

### Non-Blocking Hardening Advisory Notes (`LOW` / `INFO` — `0` Correctness Defects)
1. **`LOW` (`barrington_su2_dag_compiler.py:590` / `s120_bridge11_12_certifier.py`):** `eval_boolean`, `run_q5_program`, `bent4_quad`, and `hadamard16` accept `bool`/`float` via Python `int` subclass coercion (no wrong outputs on valid bit values, future `isinstance(..., bool)` strictness candidate).
2. **`LOW` (`barrington_su2_dag_compiler.py:509`):** Manual `BooleanDAG` construction bypassing `DAGBuilder` accepts `Gate("NOT", -1)` via Python negative indexing or raises unguarded `IndexError` on out-of-range wire indices (unreachable through public CLI/`DAGBuilder`).
3. **`LOW` (`s120_bridge11_12_certifier.py:219,245`):** Malformed non-3×3 matrices in `mat3_det` / `mat3_mul` raise unguarded `IndexError` (fails closed without wrong outputs) rather than typed `require_ok`.
4. **`INFO` (`verify_s119_lean_r5.py:275-277`, `verify_s120_lean_r5.py:270`):** `ALETHEIA_LEAN_BIN` override / caller `PATH` trust boundary is intentional for local Lean binary resolution (poisoned `LEAN_PATH`/`ELAN_TOOLCHAIN` correctly scrubbed).
