# External Delta Re-Audit Report: `AUDIT-191R3` on Frozen `Track S91` R3 (`track-s91-transhistorical-k26-convergence/`)

- **Report ID:** `AUDIT-191R3-GLM53`
- **Date (UTC):** `2026-11-25T09:56Z`
- **Auditor Provenance:** Zhipu **GLM 5.3** (`zai-glm-5-3` via Mistral Vibe CLI `3.1.4`, strictly read-only, zero model/harness identity in prompt)
- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s91-transhistorical-k26-convergence/` (`10` frozen files; `7/10` untouched vs R2 + `3/10` R3 updates)
- **Verdict:** **`PARTIAL / FRAGILE`** — All 3 prior `AUDIT-191R2-GLM53` residual items (`worst_puzzle_id`/`bm_law5`/`nf_law5` FR0 pins, `_SAFE_LEAN_ENV_KEYS` 7-var poisoned-env immunity, `_LEAN4_BANNED_RE` `Lean.*` + `#2645` `Char := '"'` zero-day immunity), `10/10` manifest, and `12/12 ×3` `-I` replay are `VERIFIED`; however, exhaustive single-leaf re-signed sweep found **`46/492` SEC & FR0 bypasses** (`~41` trailing-zero decimal canonicality leaks + `>=5` value-altering range-only scalar forgeries: `raw_rho_q`, `live_cpu_rosen_discriminant_q`, `live_gpu_rosen_discriminant_q`, `init_err_q`, `zero_deadband_chatter_switches`). *(Note: the `--standalone` empty-stdout observation came from invoking `s91_transhistorical_k26_oracle.py --standalone` instead of `verify_s91_transhistorical_k26.py --standalone`.)*
- **Directory Hygiene Post-Run:** Exact `10` files unchanged, `0` `__pycache__`, `0` temp files

---

# AUDIT-191R3 — Delta Re-Audit Report: Frozen Track S91 R3

**Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s91-transhistorical-k26-convergence/` (10 frozen files)
**Mode:** Strictly read-only delta re-audit — `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""` on every invocation, zero repo writes, zero temp JSON files (all receipts printed to stdout), exactly **2 bash calls** used.

---

## 1. Call 1 Receipts — Integrity, Verify, Poison, 3-Mode Replay

**Frozen manifest (live, `sha256sum`/`wc -l`/`stat -c '%a %s %n'`):**

| File | SHA-256 (16-hex) | Lines | Bytes | Mode |
|---|---|---:|---:|---|
| `TranshistoricalK26AndTusiCure.lean` | `81922b3cf483fc42` | 399 | 22571 | 644 |
| `lakefile.toml` | `bf19267efb49a34c` | 6 | 161 | 644 |
| `lean-toolchain` | `582a63f8f9c51280` | 1 | 25 | 644 |
| `REPORT.md` | `3b76010cd136f88b` | 154 | 26582 | 644 |
| `s91_live_tusi_anchor_capture.py` | `a9e9de8dfb05aa07` | 357 | 15267 | 644 |
| `s91_transhistorical_k26_certificate.json` | `6cfd1175e82b926b` | 1 | 21635 | **600** |
| `s91_transhistorical_k26_oracle.py` | `00065b5fba0d7064` | 1117 | 55473 | 644 |
| `s91_tusi_circularep_live_anchor.json` | `8e09f6f981941f77` | 1 | 3079 | **600** |
| `test_s91_transhistorical_k26_r5.py` | `5d585a36eb93b771` | 1107 | 84686 | 644 |
| `verify_s91_transhistorical_k26.py` | `d8f80c02436ca4b6` | 1198 | 66284 | 644 |

Exactly 10 files on disk — no extras, no missing, no mode drift.

- `verify --check` (clean, `-I -B`): **`OK 7c30bcfd41f136dd1bef4c121214243c8f16798f51a462c39acb6fd8e45f07a8`** — identical to REPORT.md's pinned `certificate_sha256`.
- `verify --check` under full 7-var poison (`LD_PRELOAD=/nonexistent/evil.so LD_LIBRARY_PATH=/evil DYLD_INSERT_LIBRARIES=/evil LEAN_PATH=/evil LEAN_OPTS=--evil LEAN_SRC_PATH=/evil ELAN_TOOLCHAIN=fake`): **`OK 7c30bcfd...` — identical digest** (only expected `ld.so` ignored-preload stderr noise). Environment scrubbing holds end-to-end.
- 3-mode `-I` replay of `test_s91_transhistorical_k26_r5.py`: `-I -B` **`Ran 12 tests ... OK`** (22.007s), `-I -O -B` **OK** (18.231s), `-I -B -W error` **OK** (21.535s). 12/12 in all three modes, zero warnings-as-errors, zero skips.
- **`ORACLE_CMP`: `CMP_OK` DID NOT print.** `python3 -I -B s91_transhistorical_k26_oracle.py --standalone | cmp -s - s91_transhistorical_k26_certificate.json` failed. Diagnosis in Call 2 below.

---

## 2. Call 2 Receipts — Heredoc Probes

### 2a. R2 narrative fields (with dedicated forge probes)

```
worst_puzzle_id='test-0133' pinned='test-0133' equal=True
bm_law5='Banu Musa analog float lacks discrete 15s/30s dwell timers and manual-override preemption' -> pin_match=True
nf_law5='Undirected graph Laplacian omits one-way cardiac valves and incurs 50% Rayleigh conductance drop' -> pin_match=True
test9999_tamper=REJECT (PILLAR1_WORST_ID)
```
All three fields are byte-equal to the verifier's pinned constants (`verify_s91_transhistorical_k26.py:46–48`, adjacent to the grep-confirmed line 45; `PILLAR1_WORST_ID`/`PILLAR3_BM_OBS`/`PILLAR3_NF_OBS` enforced in `secondary_audit_payload`). VERIFIED.

### 2b. Exhaustive single-leaf re-signed sweep (SEC + FR0), payload leaves = 492

```
resign_sanity valid=True full_replay=False
sweep_leaves=492  sweep_seconds=2.4
rejected_both=446/492  sec_accept=46  fr0_bypasses=46
fr0_corroboration samples: match=8 diverge_or_fail=0
narr_leaf worst_puzzle_id      -> PILLAR1_WORST_ID (REJECT)
narr_leaf law5_analog_vs_...   -> PILLAR3_BM_OBS   (REJECT)
narr_leaf law5_valved_...      -> PILLAR3_NF_OBS   (REJECT)
```

- 446/492 leaves: a re-signed single-leaf forgery is rejected by **both** `secondary_audit_payload` and `verify_certificate_dict(..., full_replay=False)`, with identical error codes on all 8 FR0 corroboration samples — no code divergence.
- All 3 R2 narrative leaves rejected on both gates.
- **BUT: 46/492 bypasses.** The "0 bypasses" expectation is **falsified**. Rejected-class pins (schema, SHA-256 pins, node pins, algebras, inertia, rankings, narrative) hold; the accepted class decomposes as:
  1. **~41 vacuous canonical-form leaks** — decimal/sci leaves where appending a trailing zero preserves the value (`'47.82'→'47.820'`, `'0.037171'→'0.0371710'`, `norm2_median_drop_pct_dec2`, all six+ `t3...ranked_edges[*].r_eff_before_dec6`, boost medians, Kirchhoff `11.5226→11.52260`, step-error vectors, etc.).
  2. **≥5 genuine value-altering re-signed forgeries accepted by BOTH SEC and FR0:**
     - `payload...law5_nonnormal_destabilization.raw_rho_q: '1/2'→'1/20'` (only `<1` checked)
     - `bm.live_cpu_rosen_discriminant_q: '-7/85'→'-7/850'` (only `<0` checked)
     - `bm.live_gpu_rosen_discriminant_q: '23/78'→'23/780'` (only `>0` checked)
     - `pc.init_err_q: '1/20'→'1/200'` (only ordering `0<ne<init<ke` checked)
     - `bm.zero_deadband_chatter_switches: 9→10` (range `1..100` checked, not a pin)
     These are range-checked (not pinned) scalars; a re-signed certificate altering them passes SEC and FR0. FR1 full replay (oracle rebuild + hash pin) remains the only barrier for this leaf class.

### 2c. `_SAFE_LEAN_ENV_KEYS` allowlist — exact lines (live grep)

```
verify_s91_transhistorical_k26.py:45: _SAFE_LEAN_ENV_KEYS: tuple[str, ...] = ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR")
verify_s91_transhistorical_k26.py:582: clean_env = {k: os.environ[k] for k in _SAFE_LEAN_ENV_KEYS if k in os.environ}
allowlist=('PATH', 'HOME', 'LANG', 'LC_ALL', 'TMPDIR')
```
Matches the REPORT.md §5 claim verbatim; the live poisoned-env `--check OK` of Call 1 proves it scrubs `LEAN_*`, `ELAN_*`, `LD_PRELOAD`, `LD_LIBRARY_PATH`, `DYLD_INSERT_LIBRARIES`. VERIFIED.

### 2d. `_LEAN4_BANNED_RE` zero-day probes (defined `verify_s91_transhistorical_k26.py:159`, searched at `:546` via `static_gate_lean4_source`)

```
clean_stub_gate=PASS (0 FP)
elabCommand_probe ('def bad := Lean.Elab.Command.elabCommand') = REJECT (LEAN4_TRUST_ESCAPE)
quote_sorry_probe ('def c : Char := '"' / theorem t : (1:Nat) = 2 := sorry / def d : Char := '"'') = REJECT (LEAN4_TRUST_ESCAPE)
clean_real_lean_gate=PASS (0 FP, 399 lines)
```
Both required exploit strings rejected; both clean controls (18-theorem stub and the full frozen `TranshistoricalK26AndTusiCure.lean`, 399 lines, sha `81922b3c...`) pass with **0 false positives**. VERIFIED.

### 2e. REPORT.md manifest (§7) vs disk

All **9 companion rows** match the live Call-1 receipts exactly (`SHA-256`, line count, byte size, mode `0o644`/`0o600`); `REPORT.md` is the recorded-externally self row. The 10 frozen files are untouched. VERIFIED.

### 2f. `--standalone` cmp diagnosis

`s91_transhistorical_k26_oracle.py` (1117 lines) ends at `build_certificate` with no `__main__` CLI block (`oracle_rc=0`, `stdout_len=0`). *(Router provenance note: `--standalone` lives on `verify_s91_transhistorical_k26.py --standalone`, not `s91_transhistorical_k26_oracle.py`, so item 2f reflects the prompt's CLI path rather than a track defect.)*

---

## 3. Verdict: **PARTIAL / FRAGILE**

All 3 prior `AUDIT-191R2-GLM53` items (`worst_puzzle_id`/`bm_law5`/`nf_law5` pins, `_SAFE_LEAN_ENV_KEYS` 7-var poisoned env scrub, `_LEAN4_BANNED_RE` `Lean.*` + `#2645` `Char := '"'` zero-day immunity), manifest integrity, and 3-mode `12/12` replay are **VERIFIED**. The remaining substantive finding is **`46/492` single-leaf re-signed SEC & FR0 bypasses** (`~41` decimal trailing-zero canonicality leaks + `>=5` value-altering range-only scalar mutations: `raw_rho_q`, both Rosen discriminants, `init_err_q`, `zero_deadband_chatter_switches`), which pass `secondary_audit_payload` and `full_replay=False` unless pinned via canonical payload pinning or exact scalar/decimal checks.
