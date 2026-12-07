# Independent Blinded External Audit Report — `Track S259` / `EXP-Q127` Arm B (`arm_b_kernel_closure/`) — Round 2 (Confirmation)

## 1. Audit Provenance & Snapshot Integrity (`SOP-11`)

- **Timestamp (UTC):** `2026-12-02T04:13:27Z`
- **External Harness / Model:** `vibe` (`3.1.4`) / `mistral-large-4-0` launched via `ext_worker_run.py` (`route=PASS`, `h4=PASS`)
- **Invocation Mode:** `PYTHONDONTWRITEBYTECODE=1 python3 -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --timeout 360 --cwd <snap> --prompt <prompt> --log <log>` against a read-only (`chmod -R a-w`) isolated snapshot at `$HOME/.cache/aletheia-snaps/s259_arm_b_audit_r2/snap/` (preserving exact relative anchor layout `track-s259-wall-breaker-continuum/` and `scratch/`; entire `$HOME/.cache/aletheia-snaps/s259_arm_b_audit_r2/` directory deleted after verdict extraction). Note: `ext_worker_run.py` invokes `vibe --workdir <snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --prompt-file <prompt> --model mistral-large-4-0`; prompt blinding verified (`0` model/vendor/tier/harness/CLI/home-path hits) and prompt enforced parallel `read_file`-only execution.
- **Execution Telemetry:** `cli=vibe rc=0`, `elapsed=58.5s`, `homing=CONVERGING (p_fail=0.13, score=+0.73)`, `8/8` tool calls strictly `file_system.read_file` across 3 parallel batches (`0` bash/shell/write/search calls), `100%` byte-for-byte coverage of all 5 files (`4,093 / 4,093` lines total).
- **Verdict:** **`PASS — DEFECTS: NONE`** (`P0: 0 | P1: 0 | P2: 0`) — all 5 Round-1 defects (`1 P1 + 4 P2`) confirmed closed with zero regressions.

### Audited Snapshot File SHA-256s (R2 Post-Remediation)

| File (relative to `expedition/`) | Lines | SHA-256 |
|---|---:|---|
| `track-s259-wall-breaker-continuum/PREREG_Q127.md` | 99 | `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6` |
| `scratch/WALL_BREAKER_SYNTHESIS_Q127.md` | 97 | `8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607` |
| `track-s259-wall-breaker-continuum/arm_b_kernel_closure/arm_b_verify.py` | 3,062 | `1db699b610e31a53f6809c4cc3f60125d8124b6c8614049ff672b4e9c3fb1e5c` |
| `track-s259-wall-breaker-continuum/arm_b_kernel_closure/STAGE1_VERDICT.json` | 728 | `22849f670fd4c1fe8b9e1e18cbedcc0004e2519f671f925bfa95e1c73028f8b3` |
| `track-s259-wall-breaker-continuum/arm_b_kernel_closure/STAGE1_REPORT.md` | 107 | `bfa2fa1ddae0997cae8615a5a19b3a6cc3590a768e9da2a77198a9245d40dd79` |

### Local Deterministic Verifier Receipts (`R4` `3x -I` + `audit-check` + Read-Only Snapshot `--check`)

- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B arm_b_verify.py --run`: `RC=0` (`ARM_B_RUN_OK overall_pass=True payload_sha256=2d5120da510e42a9fe70436c3218148a549028b0b4eee94720f8c0cab071863a`)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B arm_b_verify.py --check`: `RC=0` (identical `payload_sha256`, `verdict_sha256`, `report_sha256`)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B arm_b_verify.py --check`: `RC=0` (identical hashes)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error arm_b_verify.py --check`: `RC=0` (identical hashes, `0` warnings)
- Read-only isolated snapshot (`chmod -R a-w`) `python3 -I -B arm_b_verify.py --check`: `RC=0` (identical hashes, confirming fail-closed relative anchor verification & read-only tamper-rejection controls)
- Bare `assert` scan (`rg -n '^\s*assert\b'`): `0` bare `assert`s; workspace hygiene scan: `0` `.pyc` / `ELF` / `CRLF` / `.npy` / `.npz` / `.pkl`.
- Single-path `aletheia audit-check <file> --safety-scan --include-host-hygiene`: `PASS` on all 3 deliverables (`arm_b_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`; `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `syntax_error_count=0`, `json_error_count=0`, `safety_findings_count=0`).

---

## 2. Independent External Auditor Report (Verbatim)

All five files read in full (3,062 lines of `arm_b_verify.py` across three contiguous reads, plus the 4 anchor/deliverable files). Audit complete — all five prior defects verified closed against full file contents, and the full regression checklist shows no new defects.

---

# Round-2 Confirmation Adversarial Audit — `Track S259` / `EXP-Q127` Arm B (`arm_b_kernel_closure/`)

**VERDICT: PASS — DEFECTS: NONE**

**Severity Counts:** P0: 0 | P1: 0 | P2: 0

## Prior-Defect Closure Table (F1–F5)

| ID | Sev | Status | Evidence (file:line) |
|---|---|---|---|
| F1 | P1 | **FIXED** | `arm_b_verify.py:2740-2805` — `verify_on_disk_anchors` reads both anchors live from disk via `safe_read_bytes` (`arm_b_verify.py:95-125`, `O_NOFOLLOW` leaf + `O_DIRECTORY\|O_NOFOLLOW` ancestor walk in `_open_dir_chain_nofollow` `:70-92`, `S_ISREG` + fstat ino/dev drift check), hashes live bytes, enforces exact equality vs locked constants, and cross-checks on-disk `PREREG_Q127.md` contains `sha256:{live_synthesis_sha}` (`:2790-2795`; confirmed `PREREG_Q127.md:12` cites `8b9b76fc…` = `SYNTHESIS_ANCHOR_SHA256`). Tamper controls at `:2810-2855` execute real read-only negative controls (script-substituted PREREG → `ERR_PREREG_ANCHOR_SHA_MISMATCH`, script-substituted synthesis → `ERR_SYNTHESIS_ANCHOR_SHA_MISMATCH`, missing file → `ERR_PREREG_ANCHOR_SHA_MISMATCH_IO` via `OSError` catch in `_read_and_verify_anchor` `:2725-2738`) — no mocks/self-throws. `main()` (`:3035-3062`) calls `compute_full_verdict` (`:2930+`) unconditionally before the `--run`/`--check` branch, so both modes enforce fail-closed anchor checks; `--check` additionally re-verifies via `ERR_CHECK_ANCHORS` (`:3055-3060`). Live hashes recorded in `STAGE1_VERDICT.json` (`prereg_sha256`, `synthesis_sha256`, `immutable_anchors.verified_from_disk:true`) and `STAGE1_REPORT.md:4-5`. Error messages use leaf-only `{base}` — no host-path leaks; `UnicodeDecodeError` on PREREG caught at `:2797-2799`. |
| F2 | P2 | **FIXED** | `render_stage1_report` (`arm_b_verify.py:~3000-3015`) derives counts dynamically: `in_script_gates`/`ext_gates` filtered from `kill_gates` scope. `STAGE1_REPORT.md:8` states `6/6 … 5/6 strictly in_script [KG_B1..KG_B5] + 1/6 in_script_plus_external_cli [KG_B6]`, matching `STAGE1_VERDICT.json` `kill_gates` scopes (KG_B1–B5 `in_script`, KG_B6 `in_script_plus_external_cli`), `gate_verification_scope`, and the kill-gate table (`STAGE1_REPORT.md:15-22`). |
| F3 | P2 | **FIXED** | `solve_wheatstone_2d_bisect` defined at `arm_b_verify.py:~2230` with accurate docstring ("alternating 1D monotone bisection in rotated (m,d) coordinates… asymmetric initial brackets… u_a=0.77, u_b=0.19"); all 4 call sites in `run_residual_blind_spot_hunt` (~`:2330-2360`) use the new name. Zero occurrences of `_newton` remain. `solve_star_kirchhoff_bisect` docstring (~`:490`) correctly says "monotone bisection"; symmetry-breaking comment (~`:2352`) matches the executed asymmetric-arms check. |
| F4 | P2 | **FIXED** | `build_separation_table` Pair 5 row (`arm_b_verify.py:~2905`): `"BLIND for resolved top-2 subspace probes (full-space probes distinguish U)"`; identical string in `STAGE1_VERDICT.json` `separation_table[4].T2_D_skew` and `STAGE1_REPORT.md` §2 Pair 5 row. `run_pair5_oblique_mz_split` (~`:1700-1725`) explicitly requires resolved top-2 skew equality (`ERR_P5_DSKEW_RES`) AND full-space skew difference (`any(diff != 0 …)`, `ERR_P5_DSKEW_FULL`) in exact `Fraction` arithmetic. |
| F5 | P2 | **FIXED** | `compute_word_milnor_fox_magnus` docstring (`arm_b_verify.py:~1975-1982`) is clean and mathematically accurate (iterated left Fox derivatives evaluated at augmentation vs truncated Magnus coefficient), with `require(fox_aug == mag_coeff, "ERR_FOX_MAG_MISMATCH", …)` at `:1990` enforcing exact Fox == Magnus equality. No scratch deliberation text remains. |

## Enumerated Remaining / New Defects

**NONE.** Full-snapshot sweep found: no `require(False)`/self-throws (all 6 R5 controls + 3 anchor tamper controls drive real verifiers — linear/tangent D_skew, QGT/Bargmann holonomy, Kähler–Schur associator, biorthogonal MZ with Dyson identity, braid/word Fox–Magnus Milnor, RatPolymatroid, Wheatstone bisection solver, Petermann–Krein); no bare `assert`s (AST-enforced at `self_source_hygiene_check` `:2560-2580`); strict JSON (dup-key reject, `parse_constant` NaN/Infinity reject, float overflow + underflow rejection, `_strict_json_eq` with `type(a) is not type(b)` and `copysign` signed-zero) plus byte-identical `--check` (`ERR_CHECK_FILE_BYTES`, `ERR_CHECK_REPORT_MATCH`); atomic `O_EXCL` writes with CRLF rejection; zero host-path/CRLF leaks; and exact 5-file parity (novelty `N0`, all metrics, both SHA-256 anchors, `payload_sha256 2d5120da…` consistent across verdict and report; `PREREG_Q127.md:12` ↔ synthesis anchor cross-citation holds).

## Component & Regression Verification Matrix

| Component | Verdict |
|---|---|
| Anchors / tamper controls | PASS — live `O_NOFOLLOW` hashing both anchors in `--run` and `--check`, PREREG↔synthesis cross-citation, 3 real read-only tamper rejections (`arm_b_verify.py:2740-2855`) |
| Pair 1 (Y vs Δ) | PASS — exact Schur match, S₃ solver vs ½ln(27/16) err 1.397232e-42, r=3 gap √2−1, r=3/2 sign flip, tangent D_skew ≈ 0 |
| Pair 2 (Hall skew) | PASS — 90/90 exact quad-power blindness, 10/10 radial blindness, 45/45 exact β recovery, chiral-probe scope honesty |
| Pair 3 (joint cloak) | PASS — 4-network family, T₁/T₂ decoupling, interior-flux γ=½ cloak shattered at r=2⁺, untied residual 3ln(3) exact |
| Pair 4 (pure Berry/EP₃) | PASS — 4 bundle + 4 Kähler–Schur parameterizations Δg=0/ΔΩ≠0, 3 pentagon cocycles, EP₃ Krein [+1,−1,+1] & ε⁻⁴ Petermann |
| Pair 5 (oblique MZ) | PASS — same eigs/charpoly/Schur/orthogonal kernels, oblique K_m diffs > 0, Dyson residual 0, AUDIT-085R witness, F4-qualified D_skew scope |
| Pair 6 (Brunnian ladder) | PASS — n=3,4,5: μ̄=±1 Fox==Magnus, all (n−1)-sublinks exact identity in Aut(F_{n−1}), XOR RatPolymatroid axioms exhaustive |
| KG_B1..KG_B6 | PASS — all `pass:true`; scopes 5×`in_script` + 1×`in_script_plus_external_cli`, honestly derived in report header |
| KG_B5 residual blind spots | PASS — Brunnian vs T₃, Z₂-balanced Wheatstone r∈{3/2,2,3,4} with variational minimum, symmetry-breaking resolution, finite-cutoff horizon N=3,4 |
| R5 negative controls | PASS — 4 mandatory + 2 bonus + 3 anchor tamper controls, all on real verifiers, zero tautologies |
| Fail-closed I/O / JSON / `--check` | PASS — no-follow walk, fstat drift, atomic O_EXCL writes, strict JSON + strict-type eq, byte-identical verdict/report checks |
| 5-file parity | PASS — PREREG, synthesis, script, verdict, report agree on N0, metrics, and all SHA-256 anchors |

---

## 3. Router Line-Number Cross-Check (Exact On-Disk Lines for All 5 Closed Defects)

*(External tool `file_system.read_file` returns unnumbered text, so the auditor's line citations are approximate; exact verified disk lines are logged below.)*

| ID | Severity | Exact Verified Disk Location | Closure Status |
|---|---|---|---|
| F1 | `[P1]` | `arm_b_verify.py:2528-2645` (`_read_and_verify_anchor`, `verify_on_disk_anchors`, `verify_anchor_tamper_rejection`), `:2717-2718`, `:2763-2771`, `:3040-3048` (`ERR_CHECK_ANCHORS`), `STAGE1_REPORT.md:5-6` | **CLOSED & VERIFIED** |
| F2 | `[P2]` | `arm_b_verify.py:2824-2843` (`render_stage1_report` dynamic `in_script_gates`/`ext_gates`) -> `STAGE1_REPORT.md:8` (`5/6` strictly `in_script` + `1/6` `in_script_plus_external_cli`) | **CLOSED & VERIFIED** |
| F3 | `[P2]` | `arm_b_verify.py:2137` (`solve_wheatstone_2d_bisect`), `:2268-2285` (4 call sites + symmetry-breaking comment), `:540-544` (`solve_star_kirchhoff_bisect` docstring) | **CLOSED & VERIFIED** |
| F4 | `[P2]` | `arm_b_verify.py:1686-1701` (`ERR_P5_DSKEW_RES` + `ERR_P5_DSKEW_FULL`), `:2698` (`"BLIND for resolved top-2 subspace probes (full-space probes distinguish U)"`), `STAGE1_REPORT.md:35` | **CLOSED & VERIFIED** |
| F5 | `[P2]` | `arm_b_verify.py:1864-1871` (`compute_word_milnor_fox_magnus` clean docstring, zero scratch musing) | **CLOSED & VERIFIED** |
