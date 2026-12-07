# AUDIT-190R3-GLM53 — Track S90 R3 Adversarial Delta Audit (Dual-Family Closure)

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s90-heritage-exact-operators-lean4/` (8 frozen files)
- **Date (UTC):** `2026-11-25`
- **External Provenance:**
  - **Primary (Call 1 — Manifest, CLI, 3-Mode R5, Raw `lean --stdin` Axiom Census, & Full-Source Proof Audit of All 6 Strengthened Lean Theorems `S90-R2-01`):** `zai-glm-5-3` via Mistral Vibe CLI `3.1.4` (read-only, zero model/harness identity in prompt)
  - **Complementary Closure (Call 1+2 + Delta — Direct `7/7` §10 SHA-256 Parity incl. `lakefile.toml`, Exhaustive `533/533` SEC + `533/533` FR0 Re-Signed Sweep, Live 7-Var Poisoned-Env `--check`, `4301`-Digit DoS, All 4 Zero-Division Boundary Guards, & R12/`#2645`/`#2728` `X1` Lexer Probes):** `grok-4.7-build-fast` via xAI Grok CLI `1.0.92` (read-only, zero model/harness identity in prompt)
- **Verdict:** **`VERIFIED`**

---

## Executive Summary

All three prior R2 audit items (**`S90-R2-01`**, **`S90-R2-02`**, **`S90-R2-03`**) and all manifest, CLI, 3-mode hermetic parity, and Lean 4.36.0 kernel receipts are independently **VERIFIED** across two distinct external model families with zero bypasses, zero crashes, zero raw `ValueError`/`ZeroDivisionError` escapes, zero false positives on clean Lean controls, and exact 8/8 untouched file hashes pre- vs post-probe.

---

## 1. Frozen 8-File Manifest, Permissions, & `REPORT.md §10` Parity (`7/7` Exact)

Exact inventory (`8` files, `0` subdirectories, `0` `__pycache__`, `0` `*.pyc`; `pre == post` SHA-256 verified identical across both external passes):

| File | Mode | Lines | Bytes | SHA-256 | §10 Parity |
|---|---:|---:|---:|---|---|
| `HeritageExactOperators.lean` | `0644` | 951 | 56,249 | `1afb85c230b01fe9821a8d7d31cfc1342786ec66a0f4d4508a7a28d973027501` | Exact match |
| `lakefile.toml` | `0644` | 6 | 140 | `70df68cd815c757ccb7461560b9765c2f206313449a0cbe3759ab5a42501dac9` | Exact match |
| `lean-toolchain` | `0644` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | Exact match |
| `s90_heritage_operators_certificate.json` | **`0600`** | 1 | 17,382 | `9d9acb3eecabd1750684a3dd041a09b2bc7313fa7858204ee40e5d77154cfab6` | Exact match |
| `s90_heritage_operators_oracle.py` | `0644` | 736 | 30,764 | `408a19869566ec6b25254d41c5cc5072d92f3d55ee1de8dadee31437483b7ef0` | Exact match |
| `verify_s90_heritage_operators.py` | `0644` | 1,161 | 57,148 | `9f3a13cd2b3940bd3f72e40a58c5de739d7a9a9a161a13f8c83598ea3eff30c6` | Exact match |
| `test_s90_heritage_operators_r5.py` | `0644` | 1,220 | 85,891 | `ed5eea09523bd753772c97923bc2800800c3d65bc8347fcfc8b74588032ad0c5` | Exact match |
| `REPORT.md` | `0644` | 245 | 29,121 | `3cdf6f6f070a66810aac3d7581dc8c89d95c226857f77c7cade3bd491571f36c` | Companion report |

---

## 2. CLI, 3-Mode Hermetic Parity, & Live Lean 4.36.0 Kernel Census

- `--standalone | cmp - s90_heritage_operators_certificate.json` -> `rc=0` (`STANDALONE_CMP_OK`, byte-identical `17,382` B rebuild).
- `--check --json` (missing path) -> `rc=2`, `INVALID_PATH_ARG` (fail-closed).
- `--check s90_heritage_operators_certificate.json --json` -> `rc=0`, `valid=true`, `full_replay=true`, `secondary_audit_passed=true`, `theorems_verified=20`, `Lean 4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), `payload_sha256=483a05e8c3e8e4640daf9d67e3e2d31151d0e658379a0e6e9cb486150dcc0800`, `certificate_sha256=a1cb2b7a2e871866ef2429d2a116e05e2b7191abd154aa505aa75c35a7309e09`.
- Raw `lean --stdin < HeritageExactOperators.lean` -> `rc=0`, `stderr=0 B`, exact census **`1 [] + 19 [propext, Quot.sound]`** (`0` `sorryAx`, `0` `Classical.choice`, `0` `ofReduceBool`, `0` `trustCompiler`).
- `test_s90_heritage_operators_r5.py` (`15` tests, `0` skips): **`OK` (`rc=0`) across all 3 hermetic modes** (`-I -B`, `-I -O -B`, `-I -B -W error`).

---

## 3. `S90-R2-01` — Strengthened Lean Theorems (`1, 2, 8, 15, 19, 20`) (`VERIFIED`)

Full-source audit by `zai-glm-5-3` confirmed all six R2-strengthened theorems are genuinely derived without tautological hypothesis-echoing, and scope boundaries are documented honestly in `REPORT.md §8`:
1. **Thm 1 `tusi_planar_curl_annihilation`** (`HeritageExactOperators.lean:~L49-101`): Zero hypotheses; derives Pythagorean core `c² + s² = D²`, curl cancellation `R·s + R·(-s) = 0`, and norm collapse directly.
2. **Thm 2 `tusi_matrix_curl_annihilation`** (`~L105-160`): Universal `∀ a b x y`, proves full `(a²+b²)(x²+y²)` norm expansion via explicit algebraic identities + `omega`.
3. **Thm 8 `kashi_cancellation_bit_loss_wall`** (`~L260-313`): Derives strict `4·B²·(2D - s) < 2D` from `s² + c² = 4D²` and `c·B ≤ D` via a nontrivial positivity chain; wall bounds `53 < 54`, `64 ≤ 64` checked by `decide`.
4. **Thm 15 `farisi_rainbow_caustic_order_strict`** (`~L434-468`): Universal strict separation and exact `(2k+3)` gap derived via difference-of-squares expansion.
5. **Thm 19 `khazini_hydrostatic_alloy_inverse_exact`** (`~L749-775`): Exact inverse/perturbation identities and strict blow-up `dV·gNarrow < dV·(s1 - s2)` derived; unused hypotheses explicitly inerted (`have _ := hgPos`).
6. **Thm 20 `nafis_septal_wall_rerouting_firewall`** (`~L777-830`): Universal Schur complement identity, `det0 = w1·w2`, and two strict cross-multiplied fraction inequalities derived nontrivially.

---

## 4. `S90-R2-02` — R12 / `#2645` / `#2728` `X1` Scanner & 7-Key `lean_env` (`VERIFIED`)

- **Scanner (`verify_s90_heritage_operators.py:41-63, 369-374`):** Live probe verified `LEAN4_TRUST_ESCAPE` rejection on:
  - R12 (`set_option`, `#eval`, `dbg_trace`, `+native`),
  - `#2645` (`def c : Char := '"' / theorem t : True := by sorry / def d : Char := '"'` -> banned `"`),
  - `#2728` `X1` (`def b : Bool := !'"'.isDigit / theorem t : (1:Nat)=2 := by sorry / def z : Char := '"'` -> banned `"`),
  - Raw strings `r#"..."#` -> banned `"`,
  - Guillemet identifiers `«...»` -> caught (`«`/`»` in banned class `:43`).
- **False-Positive Check:** Frozen `HeritageExactOperators.lean` and clean controls (`decide (native := false)`, `Bool.false`, `config {native:=false}`, `export Nat (succ)`, `attribute [simp]`) -> **`FP = 0`**.
- **Live 7-Key Poisoned-Env `--check`:** Under `LD_PRELOAD=/nonexistent.so`, `LD_LIBRARY_PATH=/nonexistent`, `LEAN_PATH=/nonexistent`, `LEAN_OPTS=-DwarningAsError=true`, `ELAN_HOME=/nonexistent`, `ELAN_TOOLCHAIN=bad`, `LEAN_CC=/nonexistent`, live `--check s90_heritage_operators_certificate.json --json` passed **`rc=0`** (`valid=true`, `theorems_verified=20`), matching R5 unit tests verifying 7-key allowlist scrubbing on both `lean --version` and `lean --stdin`.

---

## 5. `S90-R2-03` — Exhaustive `533`-Leaf Re-Signed Sweep, DoS, & Zero-Division Guards (`VERIFIED`)

- **Exhaustive Re-Signed Single-Leaf Tamper Sweep (`533` scalar leaves: `31` bool, `366` str, `136` int):**
  - **`sec_rej/total`: `533/533` (`0` bypasses)**
  - **`fr0_rej/total`: `533/533` (`0` bypasses)**
  - **`crashes`: `0`, `skipped`: `0`**
  - **Caller Immutability:** `CALLER_MUTATED_BASE=False`, `CALLER_MUTATED_FINAL=False`.
- **Pre-`int()` `>4300`-Digit DoS:** `parse_canonical_rational_str("9"*4301, "dos")` raises typed `S90Error` (`RATIONAL_TOO_LARGE: dos exceeds 162 chars`), `DOS_RAW_VALUEERROR=False`.
- **All 4 Zero-Division Boundary Guards (Re-Signed on BOTH `secondary_audit_payload` AND `verify_certificate_dict(..., full_replay=False)`):**
  - `s_q = "0"` -> `S90Error` (`E2_CHORD_MATH`), `0` raw `ZeroDivisionError`.
  - Khazini `s1 == s2` -> `S90Error` (`E5_KHAZINI_MATH`), `0` raw `ZeroDivisionError`, caller unmutated (`verify_s90_heritage_operators.py:863-868`).
  - Biruni `t = "0/1"` and `t = "1/1"` -> `S90Error` (`NON_CANONICAL_RATIONAL`), `0` raw `ValueError`/`ZeroDivisionError`, caller unmutated (`:281-294, :791`).
  - Nafis `gt = "0"` -> `S90Error` (`E5_NAFIS_MATH`), `0` raw `ZeroDivisionError`, caller unmutated (`:891-893, :902, :991`).

---

## 6. Post-Probe Hygiene

Exact `8/8` files byte-identical (`pre == post` SHA-256), `0` subdirs, `0` `__pycache__`, `0` `/tmp` files created by probes (`s90_heritage_operators_certificate.json` preserved at `0600`).

**Final Verdict: `VERIFIED`.**
