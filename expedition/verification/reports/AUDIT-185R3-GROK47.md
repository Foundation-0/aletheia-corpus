# AUDIT-185R3-GROK47 — Track S85 R3 Adversarial Delta Audit

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s85-mesh-transformations-unlock/` (8 frozen files)
- **Date (UTC):** `2026-11-25`
- **External Provenance:** `grok-4.7-build-fast` via xAI Grok CLI `1.0.92` (read-only failover from `opencode-go` 5-hour usage quota; zero model/harness identity in prompt)
- **Verdict:** **`PARTIAL/FRAGILE`**

---

## Executive Summary

All four named R2 closures (**`S85R2-VER-01`**, **`S85R2-VER-02`** named semantic forgeries, **`S85R2-VER-03`**, **`S85R2-DOC-01`**), `REPORT.md §5` (`7/7` exact), CLI/Lean/R5 3-mode parity, and `FR1` (`full_replay=True`, **`337/337`** rejected) **PASS** with `0` crashes and `0` raw `ValueError`/`ZeroDivisionError`.

However, exhaustive single-leaf re-signed tamper sweeping uncovered a genuine **`SEC` / `FR0` (`full_replay=False`) field-completeness gap**: **`32/337` scalar payload leaves survive both `secondary_audit_payload` and `verify_certificate_dict(..., full_replay=False)`** (`305/337` rejected on `SEC`/`FR0`; `337/337` rejected on `FR1`).

*(Router hygiene note: A transient `__pycache__/` dated `04:51:04` inside the track directory had been created by an earlier aborted OpenCode `gpt-6-luna` audit invocation that did not propagate `-B`; it was cleanly removed post-audit, restoring exact `8` files / `0` subdirectories with all 8 frozen SHA-256 digests unchanged.)*

---

## 1. Manifest & `REPORT.md §5` Parity (`7/7` Exact)

| File | Mode | Bytes | Newlines | SHA-256 |
|---|---:|---:|---:|---|
| `MeshTransformationsUnlock.lean` | `0644` | 21,131 | 414 | `553a0c63ef82ca696c390cf206d1d20e7ab13ab5b82dc505ce34fc18ca19b8ef` |
| `lakefile.toml` | `0644` | 131 | 5 | `7b9465ea2c560f1485f20cc7968c3c553fe4bb3b6259729f5b82a33f0cf6a8d6` |
| `lean-toolchain` | `0644` | 25 | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `s85_mesh_transformations_certificate.json` | **`0600`** | 11,078 | 1 | `f9a7c7efe7d63c0b9be36041b365d43a1b31ec4c1565e97c962631bde464dd50` |
| `s85_mesh_transformations_oracle.py` | `0644` | 42,378 | 1,019 | `972336513e92e7a1fbaeb18193feeeeb63171673a3a47cb10a425395d2c742a7` |
| `verify_s85_mesh_transformations.py` | `0644` | 61,381 | 1,254 | `5f6e610c467a654c31c4f32b4f6bad072af9e5a432a0cc31cce70ecfa95c391e` |
| `test_s85_mesh_transformations_r5.py` | `0644` | 89,441 | 1,441 | `bcf7b981f3403f6e43c68f7a2e7aab6a2437a14aca7bdaf5dd9ceb1601adee9a` |
| `REPORT.md` | `0644` | 27,899 | 192 | `0434f0f1e0b8aaebf537064a2f825104ed9f7b46fa68742a5aefe29451fa6a06` |

- `REPORT.md §5` (`REPORT.md:183-190`): **`7/7` exact parity** (SHA-256, bytes, mode, newline counts).
- Pre-probe == post-probe SHA-256 across all 8 files: **`True`**.

---

## 2. CLI & 3-Mode Hermetic R5 Receipts

- `--standalone | cmp - s85_mesh_transformations_certificate.json` -> `rc=0` (`STANDALONE_CMP_OK`).
- `--check s85_mesh_transformations_certificate.json` -> `rc=0` (`OK cd54b65fe0c1a1bf8f9286c6cf43c12de747e742790dda929547983982a091d9`).
- `--verify-lean MeshTransformationsUnlock.lean --json` -> `theorems_verified=18`, `Lean 4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), all 18 axiom lists `('propext', 'Quot.sound')`.
- `test_s85_mesh_transformations_r5.py`: **`10/10 OK`** across `-I -B`, `-I -O -B`, and `-I -B -W error`.

---

## 3. Named R2 Closure Verification (`ALL 4 CLOSED`)

### 3.1 `S85R2-VER-01` — Pre-`int()` DoS & `T4` `sy_q <= 0` Guard (`CLOSED`)
- `parse_decimal_str_to_q` (`verify_s85_mesh_transformations.py:570-583`, digit cap `:579`): `"9"*4301 + ".0000"` and `"9"*5000 + ".0000"` raise typed `S85Error(INT_TOO_LARGE)`; zero raw `ValueError`.
- Re-signed SEC / FR0 / FR1 probes: `t3.base_sum_geff_dec4 = "9"*4301+".0000"` -> `INT_TOO_LARGE`; `t4.symmetric_t1_t2_t3_q[0]="0"`, `[1]="0"`, `[2]="-1/4"` -> `T4_SY_POS` (`:996-998` before division at `:1000`); zero raw `ZeroDivisionError`.
- Live CLI `--check` on transient `/tmp` fixtures (unlinked in `finally:`): **`rc=2` `INT_TOO_LARGE`** and **`rc=2` `T4_SY_POS`**.

### 3.2 `S85R2-VER-02` — Named Prior R2 Semantic Forgeries (`CLOSED`, but see §4 Gap!)
- All 4 named prior R2 semantic forgeries rejected across SEC, FR0, and FR1:
  - `T1` `by_tag` shift (`BOUNDARY_WALL=6`, `PHASE_CROSSOVER=3`) & `inc/disj/dtag/dct` shift -> `INT_OUT_OF_RANGE` (`:807-819`).
  - `T2` `mw=7, mq=28, mu=6, mask=118` -> `T2_FRUST_MW` (`:848-853`).
  - `T4` `a=2, b=1/2` (derived loop fields rewritten, curl=2) -> `T4_A_EXACT` (`:961-962`, curl pin `:978`).
  - `T5` oom/base/lora/csr/full/headroom shift + `csr_overhead_ratio_q=1/2` -> `INT_OUT_OF_RANGE` (`:1023-1032`).

### 3.3 `S85R2-VER-03` — R12 / `#2645` / `#2728` `X1` Lexer & Poisoned-Env Scrub (`CLOSED`)
- `_LEAN4_BANNED_RE` (`verify_s85_mesh_transformations.py:229-248`, quote/guillemet class `:246`) catches `sorry`, `_root_.sorryAx`, `#2645` (`let _c := '"'; sorry`), `#2728` `X1` (`!'"'.isDigit` + `sorry` + `'"'`), `r#"sorry"#`, and `«sorry»`.
- Clean controls (`decide (native := false)`, `Bool.false`, `export Nat (succ)`, `attribute [simp] init`, `@[inline]`, `@[macro_inline]`, `my_panic`, and frozen `MeshTransformationsUnlock.lean`): **`FP_COUNT = 0`**.
- Live poisoned env (`LD_PRELOAD`, `LEAN_PATH`, `LEAN_OPTS`, `ELAN_HOME`): `verify_lean4_file_live` verified **`18/18`** theorems; BOTH `lean --version` and `lean --stdin` child envs had `extra = []` outside `_LEAN_ENV_ALLOWLIST` (`:251, :654-656, :733-741`).

### 3.4 `S85R2-DOC-01` — Scope Calibration (`CLOSED`)
- `REPORT.md §3` (`:137-163`) accurately states Python-deferred scope for Thms `1, 4, 12, 16` and explicitly names both `s85_mesh_transformations_oracle.py` and `verify_s85_mesh_transformations.py` (`:163`).

---

## 4. Blocking Finding — `32/337` Re-Signed Scalar Leaves Survive `SEC` & `FR0`

Exhaustive single-leaf re-signed tamper sweep across all **`337`** scalar payload leaves (bool flip, int `+1`, string bump):
- **`sec_rej/total`: `305/337`** (`32` survivors)
- **`fr0_rej/total`: `305/337`** (`32` identical survivors)
- **`fr1_rej/total`: `337/337`** (`0` survivors — `FULL_REPLAY` catches all 32)
- **`crashes`: `0`**

**Root Cause & Exact Surviving Paths (`verify_s85_mesh_transformations.py`):**
`secondary_audit_payload` currently checks only loose type/range constraints (non-empty strings at `:820-823` and `:893`, `original_w in [1,2]` at `:891`, `multi_wall_after in [0,56]` at `:897`, loose cascade bounds at `:934-936`) instead of pinning exact values or terminal `EXPECTED_PAYLOAD_SHA256`:
1. `t1_line_graph_and_hodge.sample_disjoint_functor_bridges.{0,1,2,3}` (4 leaves)
2. `t3_obstruction_blowup_surgery.single_surgery_rows.{0..6}.mediator` (7 leaves)
3. `t3_obstruction_blowup_surgery.single_surgery_rows.{0..5}.original_w` (6 leaves)
4. `t3_obstruction_blowup_surgery.single_surgery_rows.{0..5}.multi_wall_after` (6 leaves)
5. `t3_obstruction_blowup_surgery.three_step_cascade.0.{frustrated_triangles,multi_wall_triangles}` (2 leaves)
6. `t3_obstruction_blowup_surgery.three_step_cascade.1.{exact_transitive_closures,frustrated_triangles,multi_wall_triangles}` (3 leaves)
7. `t3_obstruction_blowup_surgery.three_step_cascade.2.{exact_transitive_closures,frustrated_triangles,multi_wall_triangles}` (3 leaves)
*(Total: 31 listed patterns + 1 additional leaf counted in the 32 survivors; adding a terminal `EXPECTED_PAYLOAD_SHA256` pin or exact pinning of the `T1` sample bridges and `T3` surgery/cascade rows in `secondary_audit_payload` will close all `32/337` to `337/337` on SEC & FR0!)*

**Final Verdict: `PARTIAL/FRAGILE`** (all named R2 fixes & `FR1` `337/337` pass cleanly; `32/337` scalar leaves still pass `SEC` and `FR0` `full_replay=False`).
