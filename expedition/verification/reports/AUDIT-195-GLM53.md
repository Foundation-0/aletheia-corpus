# AUDIT-195-GLM53 — Track S95 Aletheia Specialist Foundry Adversarial Audit

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s95-aletheia-specialist-foundry/` (12 frozen files)
- **Date (UTC):** `2026-11-25`
- **External Provenance:** `zai-glm-5-3` via Mistral Vibe CLI `3.1.4` (read-only, CPU-only, zero model/harness identity in prompt)
- **External Verbatim Verdict:** **`VERIFIED`** *(with explicit scope caveat: `FR1` rejects **`476/476` = 100%**, while `SEC` & `FR0` `full_replay=False` reject **`362/476`** and allow **`114/476`** unpinned informational/metadata leaves!)*

---

## Executive Summary

All 5 audit pillars passed live clean-room verification (manifest/permissions/`WEIGHTS=0`, `16/16` live `Lean 4.36.0` kernel theorems with exact `1 [] + 3 [propext] + 12 [propext, Quot.sound]` census, R12+/`#2645`/`#2728 X1` lexer battery with `0` FP, live 5-key poisoned-env `_scrubbed_lean_env()` verification, `476/476` `FR1` re-signed sweep with `0` crashes, `4,500`-digit DoS rejection, cross-process deterministic router `c625360f6a70...` + Law-3 `⫩` `138/157` check, empirical receipt cross-checks, and bit-identical `12/12` untouched files).

**Important `SEC`/`FR0` Scope Caveat for Coordinator Gate:** On the exhaustive `476`-leaf re-signed tamper sweep, **`FR1` (`full_replay=True`, the CLI `--check` default) kills `476/476` (100.0%, `0` bypasses)**, while **`SEC` (`secondary_audit_payload`) and `FR0` (`full_replay=False`) kill `362/476` and leave `114/476` informational/free-string fields unpinned** (e.g., `pillar1_hardware_and_datasets/base_model_id`, `base_model_license`).

---

## 1. Pillar 1 — Manifest, Permissions, `WEIGHTS=0`, CLI, & 3-Mode R5 (`PASS`)

- **Inventory:** Exact `12` files, `0` subdirs, `0` `__pycache__`/`.pyc`, `0` model weights (`*.pt`/`*.safetensors`/`*.bin`/`*.gguf`); `0600` on all 3 JSON receipts/certs (`s95_specialist_foundry_certificate.json`, `rtx3080_s95_foundry_results.json`, `mlos_zone_b_receipt.json`), `0644` on the other 9.
- **`REPORT.md` Manifest Parity:** **`11/11`** listed sibling files exact on SHA-256, lines, bytes, and mode (`SpecialistFoundryCerts.lean` `9f502c55...`, cert file `b6cee303...`, envelope `43ac437b...`, payload `18fce09c...`).
- **CLI Gates:**
  - `--standalone --json | cmp - s95_specialist_foundry_certificate.json` -> `rc=0` (byte-identical).
  - `--check s95_specialist_foundry_certificate.json --json` -> `status=PASS`, `certificate_sha256=43ac437b...`.
  - `--verify-lean SpecialistFoundryCerts.lean` -> `r12_findings=0`, `theorems_verified=16`, `allowed_axioms=[Quot.sound, propext]`.
  - `--verify-artifacts .` -> `artifacts_verified=5`, `mlos_inner_sha256=095b08fa...` reproduced.
- **3-Mode Hermetic R5 (`test_s95_specialist_foundry_r5.py`):** **`13/13 OK`** across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Empirical Receipt Cross-Checks:** `results_file_sha256` & `mlos_receipt_file_sha256` match live disk SHA-256; `8/8` shared Pillar-1 keys identical between certificate payload and `rtx3080_s95_foundry_results.json`; `mlos_inner_sha256=095b08fa...` matches across cert and `mlos_zone_b_receipt.json`.

---

## 2. Pillar 2 — Lean 4.36.0 16-Theorem Proof Soundness & Axiom Census (`PASS`)

- Raw `lean --stdin < SpecialistFoundryCerts.lean`: **`rc=0`, `stderr=0 B`**, `16` `#print axioms` lines.
- Exact Axiom Census: **`1 []` (`nullspace_projection_zero_base_forgetting`) + `3 [propext]` + `12 [propext, Quot.sound]`** (`0` `sorryAx`, `0` `Classical.choice`, `0` `ofReduceBool`, `0` `trustCompiler`).
- All 16 theorems (`SpecialistFoundryCerts.lean:44-267`) use universally quantified `Int` binders with non-vacuous hypotheses and `omega`-based integer proofs (`0` `sorry`, `0` `h : False`); `16/16` names and census match `pillar5` and `REPORT.md §5.1`.

---

## 3. Pillar 3 — R12+ Lexer Battery & Poisoned-Env Scrubbing (`PASS`)

- `audit_lean4_source_r12` (`verify_s95_specialist_foundry.py:856`):
  - Correctly flagged (`1` finding each): `set_option`, `#eval`, `dbg_trace`, `decide +native`, `#2645` (`def c : Char := '"' / by sorry / def d : Char := '"'`), and `#2728` `X1` (`!'"'.isDigit / by sorry / def z : Char := '"'`).
  - Zero false positives (`0` findings): `r#"a#b"#`, `«n»`, clean control, and frozen `SpecialistFoundryCerts.lean`.
- Live 5-key poisoned env (`LD_PRELOAD`/`LEAN_PATH`/`LEAN_OPTS`/`ELAN_HOME`/`LEAN_CC`): `_scrubbed_lean_env()` (`:907`) leaked **`0/5`** keys, and `verify_lean_file` (`:953`) verified **`16/16`** theorems on Lean `4.36.0` (`r12=0`, pinned SHA `9f502c55...`).

---

## 4. Pillar 4 — Exhaustive `476`-Leaf Re-Signed Sweep, DoS, & Router (`PASS` w/ `SEC`/`FR0` Caveat)

- **Exhaustive Single-Leaf Re-Signed Sweep (`476` scalar leaves: `204` str, `255` int, `17` bool):**
  - **`FR1` (`full_replay=True`):** **`476/476` rejected (`100.0%`, `0` bypasses, `0` crashes)**
  - **`SEC` (`secondary_audit_payload`):** **`362/476` rejected (`114` informational/free-string leaves survive)**
  - **`FR0` (`full_replay=False`):** **`362/476` rejected (`114` same informational leaves survive)**
  - **`caller_immutable = True`**, zero raw `ValueError`/`ZeroDivisionError` anywhere (every rejection is typed `S95Error`).
- **DoS:** `4,500`-digit strings rejected in `0.000 s` with typed `S95Error` in `_parse_bounded_int` (`:544`), `parse_canonical_rational` (`:364`), and `'1/0'`; oversized-leaf re-signed cert rejected in `0.003 s`.
- **Router & Law-3 `⫩`:** Two isolated `-I -B` runs produced identical determinism digest `c625360f6a70...`; `138/157` (`48 + 60 + 5 + 25 = 138`) is enforced via `_req_q_dec4`/`P3_RATES_MISMATCH` rather than hardcoded in router source.

---

## 5. Pillar 5 — End-State Hygiene (`PASS`)

Pre == post SHA-256 across all `12/12` files (`0` subdirs, `0` `__pycache__`/`.pyc`, `0` `/tmp` scratch created/leftover).

**External Verbatim Verdict: `VERIFIED`** *(note `114/476` `SEC`/`FR0` unpinned informational leaves if strict `FR0` field-completeness is required before staging, mirroring `Track S85` R4).*
