# AUDIT-205-GROK47 — Track S105 Adversarial Security, MRD-Duality, & Sturm Audit

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s105-dual-chow-matroid-tomography/` (8 frozen files)
- **Date (UTC):** `2026-11-25`
- **External Provenance:** `grok-4.7-build-fast` via xAI Grok CLI `1.0.92` (read-only failover from `opencode-go` 5-hour usage quota; zero model/harness identity in prompt)
- **Verdict:** **`VERIFIED`**

---

## Executive Summary

Independent read-only audit of all eight frozen files in `track-s105-dual-chow-matroid-tomography/`: manifest/permissions/`REPORT.md` (`7/7` sibling rows), CLI/3-mode hermetic R5 parity, R12..R18 + `#2645`/`#2728` Lean-4 trust-boundary scanner + live poisoned-env `24/24` Lean 4.36.0 execution, exhaustive **`746/746`** re-signed single-leaf tamper sweep across `SEC`, `FR0`, and `FR1`, `>4300`-digit DoS/type-confusion resilience, and independent from-scratch Gabidulin MRD-duality (`F_2`, `F_3`) + exact rational Sturm root-count verification all **PASS** with zero bypasses, zero crashes, zero false positives, and zero track mutations.

---

## 1. Frozen 8-File Manifest, CLI, & 3-Mode R5 Parity

- **Inventory:** Exact `8` files, `0` subdirectories, `0` `__pycache__`; `s105_dual_chow_matroid_certificate.json` is mode **`0600`**, `18,608` bytes, 1 line, file SHA-256 `906cd228010c16093644a4fc13650367648c9333dd027a183112573a6a315c26`.
- **`REPORT.md` (`L116-122`) Parity:** All `7/7` sibling rows match live SHA-256, line count, and byte count.
- **CLI Receipts:**
  - `--standalone | cmp - s105_dual_chow_matroid_certificate.json` -> `rc=0` (byte-identical `18,608` B).
  - `--check s105_dual_chow_matroid_certificate.json` -> `rc=0`, `cert_sha256=27a7bdd1022f308d83692d45ebb43bc6bb2f9ed6b6f5f3467d39c6db0959f419`.
  - `--verify-pins` (missing path) -> `rc=2`, `MISSING_PATH_ARG` (`verify_s105_dual_chow_matroid.py:569`, fail-closed).
- **3-Mode Hermetic R5 (`test_s105_dual_chow_matroid_r5.py`):** **`16/16 OK`** across `-I -B`, `-I -O -B`, and `-I -B -W error`.

---

## 2. Lean-4 Scanner (`R12..R18`, `#2645`/`#2728`) & Live Poisoned-Env Kernel

- Frozen `DualChowMatroidTomography.lean`: `lean4_rule_hits = []`, `static_gate_lean4_source` passes (`verify_s105_dual_chow_matroid.py:41-68, 274-293`).
- Adversarial evasion probes (all rejected with `LEAN4_TRUST_ESCAPE`):
  - `R12` `set_option` -> `R12_SET_OPTION`
  - `R13-R18` (`debug.*`, `dbg_trace`, `#eval`, `+native`, `native :=`, multiline `decide`) -> matching rule
  - `#2645` class raw `r#"sorry"#` -> `R01_STRING_OR_GUILLEMET`, `R02_SORRY_ADMIT_AXIOM`
  - `#2728` class `«shadow»` -> `R01`, `R02`
  - `private theorem ...` -> `R03_UNSAFE_PARTIAL_OPAQUE_VIS`
- Nine clean controls (commented `sorry`/`#eval`, `partially_ordered_ok`, `native_ok`, `decide +revert`, `initializer_count`, `tactic_free_simp_lemma`, `my_panic_free`, etc.): **`clean_fp = []` (`0` FP)**.
- **Poisoned-Env Live Lean:** With `LD_PRELOAD`, `LEAN_PATH`, `LEAN_OPTS`, and `ELAN_HOME` poisoned, `scrubbed_lean_env` (`:38, :307-309`) leaked zero variables and `verify_lean4_file_live` verified **`theorems_verified=24`** on Lean `4.36.0` (`611c117bfaf7`), source SHA `71f98cb5...f2b4`.

---

## 3. Exhaustive `746`-Leaf Re-Signed Sweep & DoS/Type-Confusion

- Every scalar payload leaf (`746` leaves) mutated (`bool` flip, `int + 1`, `str + "x"`) and re-signed with oracle canonical SHA:
  - **`sec_rej/total`: `746/746` (`0` bypasses)**
  - **`fr0_rej/total`: `746/746` (`0` bypasses)**
  - **`fr1_rej/total`: `746/746` (`0` bypasses)**
  - **`crashes`: `0`**, **`caller_immutable = True`** (`secondary_audit_payload` runs at `:521` before `full_replay` at `:529-530`).
- **DoS & Type Confusion:** `4,500`-digit values rejected cleanly in capped parsers (`:34-36, :409-427`) with `INVALID_INT_STR`, `INVALID_DEC_STR`, `INVALID_RATIONAL_STR` (including re-signed cert path); structural attacks return `SEC_SHAPE_MISMATCH`, `SEC_PAYLOAD_PIN_MISMATCH`, or `INVALID_CERT_TYPE`; `dos_type_bad = []`; zero raw `ValueError`/`TypeError`/`ZeroDivisionError`.

---

## 4. Independent Gabidulin MRD-Duality & Exact Rational Sturm Verification

- **From-Scratch Gabidulin Rank-Metric Code in $M_4(\mathbb{F}_p)$** (`12` generators $c \cdot b_j^{p^d}$, $d \in \{0,1,2\}$, dot-product dual, exhaustive nonzero dual enumeration):
  - $\mathbb{F}_2$ (irreducible `[1,0,0,1,1]`): `dim C = 12`, **`dim C⊥ = 4`**, **`min rank = 4`**, **`dim(C ∩ {M_e=0}) = 11`** across all `16` coordinates.
  - $\mathbb{F}_3$ (irreducible `[2,0,0,1,1]`): `dim C = 12`, **`dim C⊥ = 4`**, **`min rank = 4`**, **`dim(C ∩ {M_e=0}) = 11`** across all `16` coordinates.
- **Independent Exact Rational Sturm Root Counts on Stored $\gamma$-Quadratics:**
  - $H^*$ $\gamma$-poly of $M_{17}$: **`0` real roots** (`disc < 0`)
  - $H^*$ $\gamma$-poly of $A_{5,17}$: **`0` real roots**
  - $F^*$ $\gamma$-poly of $A_{5,17}$: **`0` real roots**
  - $H^*$ $\gamma$-poly of $M_{16}$: **`2` real roots** (`disc_Hstar_576(16)/576 = 1132186692940934511130625696284414973539498044948480 > 0`, confirming exact $q=16 \to q=17$ phase transition).

---

## 5. Post-Probe Hygiene

`n_files=8`, `n_subdirs=0`, `n_pycache=0`, cert mode `0600`, all `8/8` SHA-256 digests unchanged, `0` `/tmp` scratch left behind.

**Final Verdict: `VERIFIED`.** *(Note: Companion first-principles $A_{r,q}$ / 24-theorem Lean mathematical proof leg `AUDIT-205-ML4` runs separately.)*
