# External Clean-Room Audit Report: `AUDIT-203R2` on Frozen `Track S103` R2 (`track-s103-exoplanets-frontier-audit/`)

- **Report ID:** `AUDIT-203R2-KIMI`
- **Date (UTC):** `2026-11-25T09:22Z`
- **Auditor Provenance:** Moonshot **Kimi K3.1 Pro** (`opencode-go/kimi-k3.1-pro` via `opencode v2.4.1`, strictly read-only, zero model/harness identity in prompt)
- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s103-exoplanets-frontier-audit/` (`8` frozen files; `5/8` core R1 files untouched + `3/8` R2 updates)
- **Verdict:** **`VERIFIED`** (All prior blockers closed; `367/367` single-leaf re-signed SEC & FR0 probes `734/734` rejected; `19/19` live Lean 4.36.0; `22/22` live pins; `8/8 OK ×3` `-I` modes)
- **Directory Hygiene Post-Run:** Exact `8` files unchanged, `0` `__pycache__`, `0` `/tmp` scratch

---

# AUDIT-203R2 — **VERIFIED**

Both prior blockers are closed. All requested live probes passed; no re-signed SEC/FR0 bypass was reproduced.

## 1. Frozen identity and manifest — **VERIFIED**

The five core files match the supplied R1 identities and the §5 manifest. All seven companion rows match live **line count, byte count, mode, and SHA-256** (`REPORT.md:118-128`).

| File | Lines | Live SHA-256 | Citation |
|---|---:|---|---|
| `ExoplanetsFrontierOperators.lean` | 436 | `6359ee54c2e7fc8592f06b75a419177193fe799df6a6f3ad2427e8d6bb247c55` | `REPORT.md:122` |
| `lakefile.toml` | 5 | `6a85b227f6e78d9f85f37940df54bc36acd92e64ca57d6f8404caae67c1bf51b` | `REPORT.md:123` |
| `lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | `REPORT.md:124` |
| `s103_exoplanets_oracle.py` | 834 | `c3475601a8329f8a1a869a78e5c16b55dd89a5a20aaa46d6f2bd2c8ebc4d7fc6` | `REPORT.md:125` |
| `s103_exoplanets_certificate.json` | 1 | `bfd79ee0ba84d83ac0a1c548a43175a9056b4c10cd62c37ebc0bf3f4e85d6397` | `REPORT.md:128` |
| `verify_s103_exoplanets.py` | 947 | `4badebb533f7a656dac9de63b4c9e04ef94159e711c93b215b73bc1d8f56264e` | `REPORT.md:126` |
| `test_s103_exoplanets_r5.py` | 908 | `8900cabc5ed5a6ccdca040d5109bdf4e01cad7a98a9bf040ba14a4f41d482390` | `REPORT.md:127` |

**Core identity:** `5/5`. **Seven-companion manifest:** `7/7`, exactly seven rows.

`REPORT.md` is intentionally hashed externally rather than self-listed (`REPORT.md:118,130`). Its live receipt is:

- **130 lines**, **17,894 bytes**, mode `0o644`
- SHA-256: `e35df0f7f11bf12ca410a279cf498e7e5cce5cae4b89c5ab7893db8f17f0ba3b`

## 2. Prior Blocker #1: narrative forgery — **CLOSED / VERIFIED**

Each forgery was applied to a fresh payload, both hashes were recomputed, and the result was presented independently to `secondary_audit_payload` and `verify_certificate_dict(..., full_replay=False)`.

| Mutation | SEC result | FR0 result |
|---|---|---|
| `unmerged_seam = "FORGED ..."` | Rejected: `P3_SPINE_PIN` | Rejected: `P3_SPINE_PIN` |
| `aletheia_gate_bridges[0] = "FORGED ..."` | Rejected: `P3_BR_PIN` | Rejected: `P3_BR_PIN` |
| upstream `bridge = "FORGED ..."` | Rejected: `PROV_UP_PIN` | Rejected: `PROV_UP_PIN` |
| **Simultaneous three-field forgery** | Rejected: `PROV_UP_PIN` | Rejected: `PROV_UP_PIN` |

The simultaneous case fails fast on the upstream pin; the three individual probes separately establish closure of every field. Relevant enforcement:

- Upstream bridge tuple comparison: `verify_s103_exoplanets.py:722-730`
- `unmerged_seam` pin: `verify_s103_exoplanets.py:672-685`
- Aletheia bridge pin: `verify_s103_exoplanets.py:693-694`
- Semantic audit is unconditional before hash acceptance and outside the FR1-only branch: `verify_s103_exoplanets.py:775-800`
- Built-in simultaneous regression: `test_s103_exoplanets_r5.py:500-505`

### All-leaf adversarial sweep

From `s103_exoplanets_certificate.json:1`:

- **367 scalar payload leaves found**: 96 integers, 231 strings, 40 booleans.
- Applied one type-appropriate valid-JSON mutation to every leaf, re-signed both hashes, and tested SEC and FR0 independently.
- **367/367 leaves rejected on both surfaces = 734/734 rejections.**
- **0 accepted mutations, 0 wrong exception types, 0 leaves skipped.**

Thus no payload leaf survived the live mutation-plus-re-sign probe past FR0.

## 3. Prior Blocker #2: manifest and copy wording — **CLOSED / VERIFIED**

- §5 contains the exact seven-file SHA-256 and line-count manifest at `REPORT.md:118-128`; live metadata matched `7/7`.
- `REPORT.md:114` now says **“fresh deep copies from `build_certificate()`”** and does **not** contain “deeply immutable.”
- Live alias probe found **68 mutable containers**, with:
  - `0` shared with module tables;
  - `0` shared between two independent builds;
  - narrative mutations in one build leaving both the second build and module constants unchanged.
- Fresh construction is implemented at `s103_exoplanets_oracle.py:763-825`; the existing in-process poisoning regression is at `test_s103_exoplanets_r5.py:353-358`.

The revised phrasing is therefore supported by live behavior.

## 4. Live replay and adversarial receipts — **VERIFIED**

### Certificate and Lean replay

`python3 -I -B verify_s103_exoplanets.py --check s103_exoplanets_certificate.json --json`

- RC `0`, `valid:true`, `full_replay:true`
- Lean **4.36.0**, **19/19 theorems**
- Lean SHA: `6359ee54c2e7fc8592f06b75a419177193fe799df6a6f3ad2427e8d6bb247c55`
- Payload SHA: `2953651ac77d2e2e86df4474e9bc64114d849fc664c2fd7e4e541990246ae645`
- Certificate SHA: `9249b9ddd1f5a231912ce3fc7ade021a56fcecf8b9e569e3c9876756cd7f4cce`

### Real on-disk pins

Using the actual clones root and `[REDACTED_SECRET:unix_home_path]/Projects/expedition`:

- RC `0`, `status:"PINS_VERIFIED"`
- **16/16 external files + 6/6 upstream certificates = 22/22**
- Enforcement: `verify_s103_exoplanets.py:812-831`

### Test suite, with live Lean required

| Invocation | Result |
|---|---|
| `python3 -I -B test_s103_exoplanets_r5.py -v` | **8 tests, OK, RC 0** |
| `python3 -I -O -B test_s103_exoplanets_r5.py -v` | **8 tests, OK, RC 0** |
| `python3 -I -B -W error test_s103_exoplanets_r5.py -v` | **8 tests, OK, RC 0** |

All runs used `ALETHEIA_REQUIRE_LEAN=1`; zero skips.

### Poisoned-environment immunity

- Direct Lean with `LEAN_PATH` pointing to a forged `Init.olean`: **RC 1**, `invalid header`.
- The same poisoned path plus hostile `LEAN_*`, `ELAN_*`, `LAKE_*`, and `LD_LIBRARY_PATH` around the verifier: **RC 0**, valid full replay, **19/19 theorems**.
- This matches the strict subprocess allowlist at `verify_s103_exoplanets.py:385-400`.

### `>4300`-digit fail-closed check

- Runtime integer-string limit: `4300`; verifier cap: `MAX_RATIONAL_STR_LEN = 162` (`verify_s103_exoplanets.py:31,282-294`).
- 4301-digit numerator, 4301-digit denominator, and 5000-digit numerator: all rejected with `RATIONAL_TOO_LARGE`.
- Fully re-signed 5000-digit certificate through real CLI `--check`: **RC 2**, structured `RATIONAL_TOO_LARGE`, no traceback.
- Existing CLI regression: `test_s103_exoplanets_r5.py:615-622`.

## Read-only hygiene

Final inventory remains exactly the original **8 files**, with unchanged hashes and file metadata. No `__pycache__`, `.pyc`, repository scratch, or AUDIT-203R2 `/tmp/opencode` scratch remains.

**Final verdict: VERIFIED — no PARTIAL/FRAGILE or FALSIFIED finding in the requested R2 acceptance scope.**
