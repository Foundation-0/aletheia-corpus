# Clean-Room Verification Report — `AUDIT-154` (`Track S54`)

- **Audit ID:** `AUDIT-154` (Independent Clean-Room Verification, Zero Shared Code)
- **Target:** `Track S54` (`track-s54-silq-cs21-boundary-compiler/`, frozen at `#1857`, `6` files)
- **Overall Verdict:** **`PARTIAL/FRAGILE`**
  - **Mathematics, Compiler Oracle & Live `Lean 4.36.0` Kernel Proof (`SilqCS21Boundary.lean`, `silq_cs21_compiler_oracle.py`, `silq_cs21_compiler_certificate.json`):** **`100.0% VERIFIED`** (zero-shared-code exact $\mathbb{Z}/\mathbb{Q}$ replay across all 4 pillars + live `Lean 4.36.0` `7/7` kernel theorems with `0` imports / `0` `sorry` / `0` `native_decide` / standard axioms only).
  - **Secondary Auditor & Report (`silq_cs21_compiler_audit.py`, `SILQ_CS21_COMPILER_REPORT.md`):** **`2` HIGH + `1` LOW** concrete defects (`S54-VER-01..03`) — a ~10-line R2 patch in `audit.py` + `test_r5.py` + `REPORT.md` closes all 3 with **zero** churn to `SilqCS21Boundary.lean`, `silq_cs21_compiler_oracle.py`, or the `0o600` certificate (`94b9c34f...`).
- **Isolation & Hygiene:** Executed strictly inside ephemeral `0o700` snapshot (deleted upon completion); source directory verified untouched (`6/6` SHAs unchanged, `PYC=0`, `0` GitHub pushes).

---

## 1. Frozen 6-File Source Manifest (Verified Unchanged Pre/Post Audit)

| File | Lines | Bytes | Mode | SHA-256 |
| :--- | ---: | ---: | :---: | :--- |
| `silq_cs21_compiler_oracle.py` | `957` | `41915` | `0644` | `6b0ccc2578c1c672517e3e952ba0d5a8ca260805d2fe9518d3798c34483b7a94` |
| `silq_cs21_compiler_audit.py` | `890` | `35475` | `0644` | `a0ba80431b87f4a80af925eebdfdc2e3166084b167937d65e897992a0e2a7d16` |
| `test_silq_cs21_compiler_r5.py` | `767` | `49359` | `0644` | `94922a59e8c46988da919618d8b5b19ea59c81cfc1d3e7128a909c19e294d05b` |
| `SilqCS21Boundary.lean` | `264` | `11742` | `0644` | `0eadcefe247c0ef526b9814b62541641508515a488826a4bf86e6b7b527b0554` |
| `silq_cs21_compiler_certificate.json` | `1` | `12813` | `0600` | `94b9c34f196afc031e6169032eb42d2fe2ddd120d2dc137bc52c0ee2bebf3850` |
| `SILQ_CS21_COMPILER_REPORT.md` | `90` | `13471` | `0644` | `ab5e8088027a30687a10a182b58421b4716118ffd177a86bcd358283340ff7d8` |

---

## 2. Independent Verification Receipts (What Passed `100.0%`)

### 2.1 Live `Lean 4.36.0` Kernel Check (`~/.local/bin/lean SilqCS21Boundary.lean`)
- **Compiler:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` — **`rc = 0`**, `0` imports, `0` `sorry`, `0` `native_decide`, `0` custom axioms.
- **Exact `#print axioms` Output Across All `7/7` Theorems:**
  - `SilqCS21Boundary.silq_effect_boundary_sound`: `[propext]`
  - `SilqCS21Boundary.cs21_parametric_net_regression`: `[propext, Quot.sound]`
  - `SilqCS21Boundary.cs21_4x_mirage_600_over_401`: `[propext, Classical.choice, Quot.sound]`
  - `SilqCS21Boundary.landauer_and_bracket_and_toffoli_zero`: `[propext, Classical.choice, Quot.sound]`
  - `SilqCS21Boundary.noncommutativity_qfree_vs_measure_16and`: `[propext, Classical.choice, Quot.sound]`
  - `SilqCS21Boundary.pareto_cut_52_global_optimality`: `[propext]`
  - `SilqCS21Boundary.branch_and_bound_lower_bound_sound`: `[propext, Quot.sound]`

### 2.2 Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Mathematical Verification
- **Pillar 1 (Typed Silq × `CS-21` IR):** Independently confirmed `5/5` valid typed programs accepted and `8/8` must-fail boundary programs rejected with exact expected codes (`QUANTUM_CLONING_FORBIDDEN`, `UNCONSUMED_QUANTUM_DROP`, `NON_QFREE_OP_IN_QFREE`, `MEASURE_IN_MFREE_OR_QFREE`, `OFFLOAD_IN_MFREE_OR_QFREE`, `UNCOMPUTATION_FAILED`, `CONST_MODIFICATION_FORBIDDEN`, `LIFTED_REQUIRES_CONST_QPARAMS`).
- **Pillar 2 (Non-Commutativity & `CS-21`):** Zero-shared-code `Fraction` recomputation verified `Circuit A = 401`, `Circuit B = 600` (`5/6` hidden, ratio `600/401`), `Circuit C = 102`; Landauer exact integer powers `2^19 < 27^4` and `27^5 < 2^24` (`19/16 < H_AND < 6/5`); and `16`-AND non-commutativity `Order 1 = 225` vs `Order 2 in [547/2, 1368/5]` (`547/2 > 225`).
- **Pillar 3 (6-Stage Pareto Optimizer):** Zero-shared-code exhaustive `64`-mask enumeration independently confirmed `16` legal cuts, global optimum `mask = 52` (`QQCQCC`, `[1729/4, 2162/5]`) under both `cost_lo` and `cost_hi`, all-quantum baseline `mask = 32` (`4891/10`), naive min-`T` trap `mask = 62` (`2816/5`), and exact `4`-point Pareto frontier `[(62, 20, '2816/5'), (54, 120, '2646/5'), (60, 140, '2452/5'), (52, 240, '2162/5')]`.

### 2.3 Parity, Mutation, `BoolOp`, `S19c`, & `audit-check`
- **5-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B`):** `--standalone --json` bit-identical to on-disk `94b9c34f...` ×5, `--check` `valid=true` ×5, `test_silq_cs21_compiler_r5.py` `OK` ×5.
- **Live `aletheia v2.0.0 mutate --guards require_ok --max-mutants 0 --work-root . --add-cwd`:** `silq_cs21_compiler_oracle.py` **`35/35`** + `silq_cs21_compiler_audit.py` **`72/72`** = **`107/107` (`100.0%`, `survived=0`, `truncated=False`, `PASS`)**.
- **Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** `oracle.py` **`92/92`** + `audit.py` **`24/24`** = **`116/116` (`100.0%`, `survived=[]`)**.
- **4-Surface Zone-B Fuzzer (`zone_b_fuzzer.py`):** **`77/77 PASS`** (`23/23` CLI + `18/18` `full_replay=True` + `18/18` `full_replay=False` + `18/18` direct `secondary_audit_payload`, `bypasses=0, crashes=0`).
- **`aletheia v2.0.0 audit-check . --lean-audit --strict-ancestors --safety-scan --scripts silq_cs21_compiler_audit.py test_silq_cs21_compiler_r5.py`:** **`PASS`** (`6` files, `2/2` R4, `1/1` Lean clean `0` findings / `0` notices, `0` safety/ancestor/leak/CRLF/bare-assert findings, `PYC=0`).
- **Static Python Hygiene:** `0` bare `assert`s, `0` AST float literals, `0` `.isdigit()`, `0` `os.path.islink()`, `0` `secret*` vars, `0` non-scratch device writes, `0` CRLF, `0` local-path leaks.

---

## 3. Concrete Defects Found (`S54-VER-01..03`)

### `S54-VER-01` [HIGH] — Unpinned `cost_model_weights.landauer_and_bracket_q` Accepts Re-Signed Forgery Under `verify_certificate_dict(full_replay=False)` & `secondary_audit_payload` (`silq_cs21_compiler_audit.py:590,707-709`)
- **Root Cause:** `secondary_audit_payload` checks key existence via `_req_dict(pl["cost_model_weights"], "weights", _WEIGHT_KEYS)` and validates `w_t_q`, `w_ctrl_q`, and `w_landauer_q`, but **never validates or pins `wt["landauer_and_bracket_q"]`**.
- **Live Reproducers:**
  1. Exhaustive leaf tamper walk (`431` leaves, `45` dicts): replacing `payload["cost_model_weights"]["landauer_and_bracket_q"][0]` or `[1]` with `"1/0"` (zero-denominator string) and re-signing `payload_sha256` & `certificate_sha256` is **ACCEPTED (`valid=True`, `secondary_audit_passed=True`)** by both `verify_certificate_dict(forged, full_replay=False)` and `secondary_audit_payload(forged["payload"])` (`2/431` leaves unpinned).
  2. Replacing `payload["cost_model_weights"]["landauer_and_bracket_q"]` with `{"forged": "completely_arbitrary"}` and re-signing is likewise **ACCEPTED (`valid=True`, `secondary_audit_passed=True`)** under `verify_certificate_dict(forged, full_replay=False)`!
- **Required Fix (zero cert/oracle/Lean churn):** Validate `br = _req_list(wt["landauer_and_bracket_q"], "wt.bracket", 2)` and pin `parse_exact_rational(br[0], ...) == oracle.LANDAUER_AND_LO` and `parse_exact_rational(br[1], ...) == oracle.LANDAUER_AND_HI`.

### `S54-VER-02` [HIGH] — Missing `_validate_json_tree` at Entry of Direct `secondary_audit_payload` Accepts Runtime IEEE-754 `float`s & Python Subclasses (`silq_cs21_compiler_audit.py:587-721`)
- **Root Cause:** `secondary_audit_payload(payload)` does not call `_validate_json_tree(payload, "payload")` and compares nested structures via Python `==` (`p1 == ref_p1`, `p2 == ref_p2`, `p3 == ref_p3`, `p4 == ref_p4`, `track_id`, `prior_literature_n0`), where `4010.0 == 4010`, `_IntSub(4010) == 4010`, `_StrSub(...) == ...`, and `_ListSub([...]) == [...]` all evaluate `True`.
- **Live Reproducer:** Direct `audit.secondary_audit_payload(payload)` **ACCEPTED (`secondary_audit_passed=True`)** all `5/5` direct runtime-float & subclass injections:
  - `payload["pillar4_lean4_kernel_contract"]["pinned_integer_identities"]["cs21_circuit_a_hi10"] = 4010.0` (runtime IEEE-754 `float`)
  - `payload["cost_model_weights"]["landauer_and_bracket_q"] = [1.5, 1.5]` (runtime IEEE-754 `float`s)
  - `_StrSub(track_id)`, `_ListSub(prior_literature_n0)`, and `_IntSub(4010)`!
- **Required Fix (1 line, zero cert/oracle/Lean churn):** Call `_validate_json_tree(payload, "payload")` as the first statement of `secondary_audit_payload`.

### `S54-VER-03` [LOW] — Off-PR Internal Tags in `SILQ_CS21_COMPILER_REPORT.md` & Unmatched-Inode `$PWD` Handling (`silq_cs21_compiler_audit.py:216`)
- `SILQ_CS21_COMPILER_REPORT.md` includes internal expedition/audit identifiers (`Portal 54`, `Track S38`, `Track S44`, `5-Mode`, `S19c`, `SWAP + SUBCOND_DEL`) and omits a frozen file SHA-256 manifest table.
- `_check_pwd_no_symlinks` walks `$PWD` even when `$PWD` points to a stale/different directory (not matching `os.stat(".")`'s `(st_dev, st_ino)`), rejecting a valid relative `--check` with `CWD_UNAVAILABLE` if `$PWD` is stale.

---

## 4. R2 Sign-Off Path
Keep `SilqCS21Boundary.lean` (`0eadcefe...`), `silq_cs21_compiler_oracle.py` (`6b0ccc25...`), and `silq_cs21_compiler_certificate.json` (`94b9c34f...`, `0o600`) strictly frozen; apply the ~10-line R2 patch to `silq_cs21_compiler_audit.py` + `test_silq_cs21_compiler_r5.py` + `SILQ_CS21_COMPILER_REPORT.md` closing `S54-VER-01..03`, re-run the 5-mode / mutate / `BoolOp` / tamper-walk / `audit-check --lean-audit` gates, and `Track S54` clears `VERIFIED` immediately for public PR staging.
