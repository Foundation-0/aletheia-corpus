# AUDIT-191R4-GLM53 — Clean-Room R4 Adversarial Delta Re-Audit of Frozen Track S91 R4

- **Audit ID:** `AUDIT-191R4-GLM53`
- **Timestamp:** `2026-11-25T10:47Z`
- **Auditor Provenance:** Zhipu **GLM 5.3** (`zai-glm-5-3` via Mistral Vibe CLI `vibe 3.1.4`, `--trust --auto-approve --disabled-tools edit --disabled-tools write_file`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Target Track:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s91-transhistorical-k26-convergence/` (10 frozen files: 7 untouched R3 + 3 updated R4: `verify_s91_transhistorical_k26.py`, `test_s91_transhistorical_k26_r5.py`, `REPORT.md`)
- **Post-Audit Track Hygiene:** Verified exact 10 untouched files (`0` subdirectories, `0` `__pycache__`, `0` changed SHAs, `0` `/tmp` leftovers, both `.json` files mode `0600`)
- **Verdict:** **`VERIFIED`** — Exhaustive **`492/492` single-leaf re-signed tamper sweep rejected on BOTH `SEC` and `FR0` (`984/984`, `0` bypasses, `0` no-op mutations)**, proving the terminal constant-time `EXPECTED_PAYLOAD_SHA256` pin (`verify_s91_transhistorical_k26.py:87,999-1003`) catches all 5 prior range-only scalars (`init_err_q`, `live_cpu/gpu_rosen_discriminant_q`, `raw_rho_q`, `zero_deadband_chatter_switches: 9->10`) plus trailing-zero decimal strings (`53` pin-caught on both surfaces). Pre-`int()` 4,301-digit DoS rejected in `0.122 ms` (`INT_TOO_LARGE`); `#2645` Char-quote+`sorry` blocked (`LEAN4_TRUST_ESCAPE`, `0` FP on clean controls & frozen `.lean`); live 7-var poisoned-env `--check` passes `rc=0`; `9/9` `REPORT.md` §7 manifest exact; `--standalone | cmp` exact; `12/12 ×3 -I` bare `OK`.

---

## Independent Verbatim Auditor Output

# AUDIT-191R4 — Clean-Room R4 Adversarial Delta Re-Audit (Read-Only) — FINAL

**Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s91-transhistorical-k26-convergence/` (10 frozen files; R4 deltas: `verify_s91_transhistorical_k26.py`, `test_s91_transhistorical_k26_r5.py`, `REPORT.md`)
**Method:** `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `python3 -I -B` throughout, zero track writes. Receipts below are quoted verbatim from live session stdout.

---

## 1. Manifest, Permission, SHA-256 Parity — LIVE (call 1)

```
entries=10 subdirs=0 pycache_pyc=0 hidden=0
```

| File | Lines | Bytes | SHA-256 (live, matches REPORT §7) | Parity |
| :--- | ---: | ---: | :--- | :---: |
| `TranshistoricalK26AndTusiCure.lean` | 399 | 22571 | `81922b3cf483fc42a51e37e3403448db5bbf51987e0158d82ddaee6ed12a1d29` | OK |
| `lakefile.toml` | 6 | 161 | `bf19267efb49a34c164dcb6e3d08794276fb955f662f6532e6ab058b3353735c` | OK |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | OK |
| `s91_live_tusi_anchor_capture.py` | 357 | 15267 | `a9e9de8dfb05aa07b2a74cb425b6c73e059b0ee30cd964bc0c412e30d617d9b6` | OK |
| `s91_transhistorical_k26_certificate.json` | 1 | 21635 | `6cfd1175e82b926b95adc48cbc64f7a92a490ea40972a75ac88ffbb56feba35f` | OK |
| `s91_transhistorical_k26_oracle.py` | 1117 | 55473 | `00065b5fba0d706452e93bf7896806b9cfa1518db84b57a6e0888f3fc50e5119` | OK |
| `s91_tusi_circularep_live_anchor.json` | 1 | 3079 | `8e09f6f981941f77a5e9778d92336f225fad1f31d8cffa5a4c51f152757acd0d` | OK |
| `test_s91_transhistorical_k26_r5.py` | 1120 | 86650 | `deeb974b2defde03b699f9bb2368e77afe56c835e987f86f7c43d436a2fdaf75` | OK |
| `verify_s91_transhistorical_k26.py` | 1208 | 66671 | `3db63b7981dbc3185a86aa1c8b1d7833adf718194a8a516fae84e5db1c06a335` | OK |
| `REPORT.md` | 154 | 26884 | `354675ca48af8fc95399ba367b42915b5a28f587a9c84bc9ce9c481cd662363c` | *(self)* OK |

**REPORT.md §7 manifest parity: 9/9 companion rows exact (lines + bytes + SHA-256).** Permissions: `perm 600` on both `.json` files, live-observed twice. Lean binary: `[REDACTED_SECRET:unix_home_path]/.local/bin/lean` → `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117..., Release)`.

## 2. CLI Face & 3-Mode Test Parity — LIVE (call 1)

```
STANDALONE_CMP_OK                      # --standalone | cmp - s91_transhistorical_k26_certificate.json: bit-identical
OK 7c30bcfd41f136dd1bef4c121214243c8f16798f51a462c39acb6fd8e45f07a8   CHECK_rc=0
M1_amtplain_rc=0   M2_optimize_rc=0   M3_werror_rc=0     # -I -B / -I -O -B / -I -B -W error, each tail "OK"
```
`--check` matched the REPORT's pinned `certificate_sha256` exactly. Call 2 captured the explicit count line: `Ran 12 tests in 6.989s | OK` (rc=0) — **12/12, bare `OK` (zero skips)**.

## 3. R4 Delta: SEC Pin Citation & Pristine Passes — LIVE (call 2)

- `verify_s91_transhistorical_k26.py:683` — `def secondary_audit_payload(payload)`
- `verify_s91_transhistorical_k26.py:87` — `EXPECTED_PAYLOAD_SHA256 = "27cf2e39de0384167ff2d98b1a2c1de7e69e6c3d3c6be7d8155a934c21c0cc3b"`
- `verify_s91_transhistorical_k26.py:999-1003` — terminal constant-time pin (`hmac.compare_digest(..., EXPECTED_PAYLOAD_SHA256)`, `"PAYLOAD_CANONICAL_PIN_MISMATCH"`)
- Supporting: `:45` `_SAFE_LEAN_ENV_KEYS`; `:418`/`:426` `_parse_bounded_int` / `val = int(s)`; `:160` `_LEAN4_BANNED_RE`

```
PASS pristine payload digest == EXPECTED_PAYLOAD_SHA256 (compare_digest)
PASS pristine SEC passes
PASS pristine FR0 (full_replay=False) passes
```

## 4. Exhaustive 492-Leaf Re-Signed Tamper Sweep (SEC + FR0) — LIVE (call 2)

```
LEAVES total=492 census={'str': 337, 'bool': 19, 'int': 136}
SWEEP sec_rej=492/492 sec_byp=0 fr0_rej=492/492 fr0_byp=0 pin_caught_both=53 nomut=0 secs=2.8
```

- **API-level SEC (`secondary_audit_payload`): 492/492 rejected, 0 bypasses.**
- **CLI-path FR0 (`verify_certificate_dict`, `full_replay=False`, fully re-signed): 492/492 rejected, 0 bypasses** — **984/984 total, 0 bypasses**.
- Code distributions identical on both surfaces (`INVALID_NODE_PIN=130`, `INT_OUT_OF_RANGE=85`, `PAYLOAD_CANONICAL_PIN_MISMATCH=53`, `PILLAR4_T3_SUM=24`, `THEOREM_LIST_MISMATCH=18`, etc.) — 439 caught by semantic/algebraic checks and **53 caught specifically by the terminal constant-time pin**.

**All 5 prior range-only scalars — pin-only rejections, both surfaces (in-range, semantic-preserving mutations):**
```
NAMED init_err_q: '1/20' -> '90952526043/2000000000000' SEC=PAYLOAD_CANONICAL_PIN_MISMATCH FR0=PAYLOAD_CANONICAL_PIN_MISMATCH
NAMED live_cpu_rosen_discriminant_q: '-7/85' -> '-1/4'    SEC=PAYLOAD_CANONICAL_PIN_MISMATCH FR0=PAYLOAD_CANONICAL_PIN_MISMATCH
NAMED live_gpu_rosen_discriminant_q: '23/78' -> '1/4'      SEC=PAYLOAD_CANONICAL_PIN_MISMATCH FR0=PAYLOAD_CANONICAL_PIN_MISMATCH
NAMED raw_rho_q: '1/2' -> '1/4'                            SEC=PAYLOAD_CANONICAL_PIN_MISMATCH FR0=PAYLOAD_CANONICAL_PIN_MISMATCH
NAMED zero_deadband_chatter_switches: 9 -> 10              SEC=PAYLOAD_CANONICAL_PIN_MISMATCH FR0=PAYLOAD_CANONICAL_PIN_MISMATCH
```

## 5. Spot-Checks — LIVE (call 2)

- **Pre-`int()` 4,301-digit DoS:** `PASS pre-int() DoS ('1'*4301) rejected: code=INT_TOO_LARGE in 0.122ms (cap=2467 pre-int at verify_l426); control 123456 parses ok=123456`
- **#2645 Char-quote + `sorry` Lean lexer immunity:** frozen `.lean` passes static gate (0 FP); `Char := '"'` & string-smuggled `sorry` blocked (`LEAN4_TRUST_ESCAPE`); comment-hidden `sorry`/quote ignored; clean controls (`decide (native := false)`, `decide (native := Bool.false)`, `export Nat (succ)`, `attribute [simp] init`) 0 FP; positive controls (`sorry`, `Lean.Elab.junk`) match.
- **7-var poisoned-env live `--check`:** `POISONED_CHECK rc=0 stdout=OK 7c30bcfd41f136dd1bef4c121214243c8f16798f51a462c39acb6fd8e45f07a8` (full live Lean 4.36.0 FR1 replay passed under poisoned `LD_PRELOAD`/`LD_LIBRARY_PATH`/`DYLD_INSERT_LIBRARIES`/`LEAN_PATH`/`LEAN_OPTS`/`ELAN_TOOLCHAIN`/`ELAN_HOME`).

## 6. Read-Only End-State — LIVE (call 2)

```
FINAL_STATE files=10 sha_changed=none extra=none missing=none pycache=False perms600=True
AUDIT_RESULT ALL_GREEN
PROBE_EXIT=0
```

---

## 7. Verdict: **VERIFIED**
