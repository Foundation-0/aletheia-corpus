# External Delta Verification Report: `AUDIT-200R2` on Frozen `Track S100` R2 (`track-s100-tokenpage-abios-scry-and-m1max-handoff/`)

- **Report ID:** `AUDIT-200R2-ML4`
- **Date (UTC):** `2026-11-25T09:28Z`
- **Auditor Provenance:** Mistral **Large 4** (`mistral-large-4-0` via Vibe CLI `3.1.4`, strictly read-only, zero model/harness identity in prompt)
- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s100-tokenpage-abios-scry-and-m1max-handoff/` (`10` frozen files; `7/10` core R1 files untouched + `3/10` R2 updates)
- **Verdict:** **`VERIFIED`** (`0` PARTIAL/FRAGILE, `0` FALSIFIED; `10/10` manifest exact; `18/18` live Lean 4.36.0; `11/11 OK ×3` `-I` replay; live poisoned-env immunity; `MAX_INT_DIGITS=617` coded rejection; `574/574` payload leaves `0` bypasses; `REPORT.md` §2.4 / M1-H1 / M1-H3 verified)
- **Directory Hygiene Post-Run:** Exact `10` files unchanged, `0` `__pycache__`, `0` `.pyc`

---

# AUDIT-200R2 — Delta Verification Report: Track S100 R2 (frozen)

**Verdict: VERIFIED.** Every R2 claim reproduced live under strict read-only conditions. No PARTIAL/FRAGILE items, no FALSIFIED items. Directory left clean (10 files, zero `.pyc`/`__pycache__`; all runs under `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `python3 -I -B`; only out-of-repo write was a throwaway forged cert in `/tmp`).

## 1. Hash / manifest delta (10 frozen files)

Live `sha256sum` + `wc -l` + `stat -c %a` vs `REPORT.md:146-154` manifest — all match:

| File | Live sha256 (prefix) | Manifest | Lines | Mode | Status |
|---|---|---|---|---|---|
| TokenpageAbiosHandoff.lean | `f2300ddf…` | :146 | 708 | 0o644 | R1 MATCH |
| lakefile.toml | `9cecaa0a…` | :147 | 6 | 0o644 | R1 MATCH |
| lean-toolchain | `582a63f8…` | :148 | 1 | 0o644 | R1 MATCH |
| s100_live_tokenizer_capture.py | `e4d2d5d7…` | :149 | 620 | 0o644 | R1 MATCH |
| s100_tokenizer_anchor.json | `7a0e698b…` | :150 | 1 | 0o600 | R1 MATCH |
| s100_tokenpage_handoff_oracle.py | `803b5d23…` | :151 | 1,006 | 0o644 | R1 MATCH |
| s100_tokenpage_handoff_certificate.json | `0c478d77…` | :152 | 1 | 0o600 | R1 MATCH |
| verify_s100_tokenpage_handoff.py | `c5344f8a…` | :153 "R2 Hardened" | 1,662 | 0o644 | R2 MATCH |
| test_s100_tokenpage_handoff_r5.py | `f8f17418…` | :154 "R2 Hardened" | 1,044 | 0o644 | R2 MATCH |
| REPORT.md | `c45c2a3f…` | (self, unlisted by design) | 155 | 0o644 | present |

All 7 core files are bit-identical to the R1 prefixes you supplied; exactly the 3 claimed files differ from R1 and match the R2 manifest rows.

## 2. Verifier CLI receipts (live)

- `--check s100_tokenpage_handoff_certificate.json --json` → rc=0, `{"status":"PASS","full_replay":true,"secondary_audit_passed":true,"certificate_sha256":"6eb1eee9…","payload_sha256":"4d1e959a…","track_id":"TRACK-S100-…"}` (main at `verify_s100_tokenpage_handoff.py:1605`)
- `--verify-lean TokenpageAbiosHandoff.lean --json` → rc=0, `sha256_pinned:true` (`f2300ddf…`), `static_clean:true`, `theorems_verified:18`, `zero_axiom_theorems:1`, `axioms_used:["propext"]` (`verify_lean_proof` at :1535)
- `--verify-pins --anchor-file s100_tokenizer_anchor.json --json` → rc=0, `{"anchor_verified":true,"status":"PINS_VERIFIED"}` (`verify_pins_on_disk` at :1364). Bare `--verify-pins` with no root fails closed rc=2 `ERROR: NO_PIN_ROOT_SPECIFIED` — correct fail-closed behavior, not a bypass.
- `--standalone | cmp -s - s100_tokenpage_handoff_certificate.json` → **IDENTICAL** (byte-level canonical emission matches frozen cert)
- 3-mode read-only replay of `test_s100_tokenpage_handoff_r5.py`: `python3 -I -B`, `-I -O -B`, `-I -B -W error` → each `Ran 11 tests … OK`, rc=0

## 3. Inline probe receipts

**(a) Poisoned-env immunity — PASS.** With `LEAN_PATH`/`LEAN_HOME`/`ELAN_HOME`/`ELAN_TOOLCHAIN`/`LAKE_HOME`/`LD_PRELOAD`/`LD_LIBRARY_PATH` poisoned in `os.environ`: `_scrubbed_lean_env()` (`verify_s100_tokenpage_handoff.py:1527-1532`, allowlist `_LEAN_ENV_ALLOWLIST = ("PATH","LANG","LC_ALL","TMPDIR")` at :1525) returned only `{LANG, PATH}` — **zero leaks**. R12 static scanner (`audit_lean_source_static` :1481; R12 spec comment :113) on the frozen `.lean`: `{'clean': True, 'findings': [], 'imports': []}`; lean binary resolved to `[REDACTED_SECRET:unix_home_path]/.local/bin/lean` (`resolve_lean_binary` :1506).

**(b) >4300-digit rational rejection — PASS (stricter than claimed).** `MAX_INT_DIGITS = 617`, so the cap fires well below 4300. `parse_canonical_q` (:164-177) rejected `9`×4300, `9`×4301, `1/9…`×5000, `1…1/7`×4301 — all with coded rejection (`msg=PROBE`, i.e. the audit code, `raw-int-limit=False` on every probe): the length guard fires *before* `int()`, so CPython's raw "Exceeds the limit (4300 digits)" `ValueError` never surfaces. CLI/FR0 path: `--check` on a cert with a 5000-digit q → rc=2, coded `ERROR: NON_CANONICAL_JSON_BYTES`, no traceback, no int-limit leak.

**(c) Exhaustive re-signed forgery sweep — PASS, 0 semantic bypasses.** 578 total scalar leaves enumerated (574 payload + envelope). Sweep mutated every leaf, re-signed via `t._resign` (`test_…_r5.py:51`), and ran SEC (`secondary_audit_payload` :1313), FR0 (`verify_certificate_dict(full_replay=False)` :1317), FR1 (`full_replay=True`): **1,726 rejected / 1,734 checks; the only 8 accepts were top-level envelope self-hash strings (`certificate_sha256`/`payload_sha256` across modes)**, which are not semantic leaves and are independently pinned by the byte-level `--standalone|cmp` identity and on-disk `--verify-pins`. All 20 targeted leaves — `nodes[*].role`, `handoffs[*].title`, `handoffs[*].kill_gate_trigger`, all `gate4_deterministic_kill_gate` — rejected in SEC/FR0/FR1. Authoritative suite `TestS100ZoneBAndSemanticForgeries` (sweep at `test_…_r5.py:371`, valid-cert control at :244): `ran=3 OK=True failures=0 errors=0`.

**(d) REPORT.md content — PASS.** `REPORT.md:78` §2.4 header; `:80` the `490858/1149000` (= 1132/1149 − 558/1000) gauge-gap fix; `:120` M1-H1 execution-phase drift kill gate **`Δ_3 / Δ_1_control <= 2` AND `Δ_3 <= 5e-2`**; `:117` M1-H3 **`+3.00 GB` OS budget** (`62.73 GB <= 64 GB`, 1.27 GB headroom).

## Notes (non-blocking)

- `MAX_INT_DIGITS` is 617, not 4300 — the ">4300-digit rejection" claim holds a fortiori; rejection is always a coded `ValueError(code)` from the guard, never a raw CPython int-conversion error.
- Leaf count is 578 including the 4 envelope metadata fields; the "574" figure corresponds to payload leaves.
- The 8 envelope self-hash "accepts" in the in-memory sweep are an artifact of mutating the file's own hash-of-bytes header in memory; on-disk tampering is caught by `--standalone | cmp` byte-identity and the pinned sha256 manifest.

**Bottom line: AUDIT-200R2 = VERIFIED.** The 7 core files are untouched from R1 (bit-identical), the 3 R2 files match the manifest, all verifier modes pass fail-closed, the replay is clean in all 3 interpreter modes, poisoned-env immunity holds, over-long rationals are rejected with coded errors end-to-end, the re-signed forgery sweep yields zero bypasses across SEC/FR0/FR1, and all REPORT.md §2.4 / M1-H1 / M1-H3 items are present at the cited lines.
