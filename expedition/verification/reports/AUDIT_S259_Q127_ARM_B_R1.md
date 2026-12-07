# Independent Blinded External Audit Report — `Track S259` / `EXP-Q127` Arm B (`arm_b_kernel_closure/`) — Round 1

## 1. Audit Provenance & Snapshot Integrity (`SOP-11`)

- **Timestamp (UTC):** `2026-12-02T04:01:55Z`
- **External Harness / Model:** `vibe` (`3.1.4`) / `mistral-large-4-0` launched via `ext_worker_run.py` (`route=PASS`, `h4=PASS`)
- **Invocation Mode:** `PYTHONDONTWRITEBYTECODE=1 python3 -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --timeout 360` against a read-only (`chmod -R a-w`) isolated snapshot at `$HOME/.cache/aletheia-snaps/s259_arm_b_audit/` (deleted after verdict extraction). Note: `ext_worker_run.py` invokes `vibe --workdir <snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --prompt-file <prompt> --model mistral-large-4-0`; prompt blinding verified (`0` model/vendor/tier/harness/CLI/home-path hits) and prompt enforced parallel `read_file`-only execution.
- **Execution Telemetry:** `rc=0`, `elapsed=215.5s`, `homing=CONVERGING (p_fail=0.10, score=+0.80)`, `10/10` tool calls strictly `file_system.read_file` across 3 parallel batches (`0` shell/write/search calls), full coverage of all 4 files (`3,802` lines total).
- **Verdict:** **`CONDITIONAL`** (`P0: 0 | P1: 1 | P2: 4`) — `1` `[P1]` blocking anchor-verification gap in `--check` prevents Stage-2 promotion until remediated and re-verified (`R2`).

### Audited Snapshot File SHA-256s (Exact Match to `#5596`)

| File (relative to `track-s259-wall-breaker-continuum/`) | Lines | SHA-256 |
|---|---:|---|
| `PREREG_Q127.md` | 99 | `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6` |
| `arm_b_kernel_closure/arm_b_verify.py` | 2,887 | `64d17f03aa8e22b3ca2c19b73bc5f7ce15c0e3129308bd65fd8b1e250e037c5d` |
| `arm_b_kernel_closure/STAGE1_VERDICT.json` | 711 | `5972a796f780d28172307b5623d735d1ad3df0fd3ef8b89b7368865f0dc3b5f5` |
| `arm_b_kernel_closure/STAGE1_REPORT.md` | 105 | `5241e92cdfebe5e7ba5cfb7ab3a812c226cf827d6f173883117fbbce2e17b69b` |

### Local Deterministic Verifier Receipts (`R4` `3x -I` + `audit-check`)

- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B arm_b_verify.py --check`: `RC=0` (`ARM_B_CHECK_OK overall_pass=True payload_sha256=39a82d9db8e5fcd4628421452ef75f3f3033926ddcdba3c1b766e77371e368d9`)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B arm_b_verify.py --check`: `RC=0` (identical `payload_sha256`, `verdict_sha256`, `report_sha256`)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error arm_b_verify.py --check`: `RC=0` (identical hashes, `0` warnings)
- Bare `assert` scan (`rg -n '^\s*assert\b'`): `0` bare `assert`s.
- Single-path `aletheia audit-check <file> --safety-scan --include-host-hygiene`: `PASS` on all 4 files (`arm_b_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `PREREG_Q127.md`; `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `syntax_error_count=0`, `json_error_count=0`).

---

## 2. Independent External Auditor Report (Verbatim)

All 3,802 lines across the four artifacts have been read in full. Audit complete.

VERDICT: CONDITIONAL

**Severity Counts:** `P0: 0 | P1: 1 | P2: 4`

**Enumerated Defects:**

- `[P1]` `arm_b_kernel_closure/arm_b_verify.py:38-39` + `main()` (lines ~2790-2887): `PREREG_ANCHOR_SHA256` and `SYNTHESIS_ANCHOR_SHA256` are hardcoded constants. `--check` recomputes the verdict, verifies `payload_sha256`, strict JSON equality, and report byte equality, but **never reads on-disk `PREREG_Q127.md` to verify `prereg_sha256` against it** (only `script_sha256` inside `source_hygiene` is honestly computed from disk). The anchor hashes are unverified against their referenced artifacts — exactly the hardcoded-anchor condition the audit rules say to flag. Fix: in `--check`, `safe_read_bytes` the adjacent `PREREG_Q127.md` and `require(sha256_hex(...) == PREREG_ANCHOR_SHA256)`; do the same for the synthesis file or drop the field.
- `[P2]` `arm_b_kernel_closure/STAGE1_REPORT.md:8` (rendered from `arm_b_verify.py` `render_stage1_report`): header claims "`6/6` kill gates `in_script`", but `KG_B6` scope is `in_script_plus_external_cli` (correct in the JSON/table). Scope-label imprecision only. Fix: render "5/6 in_script + KG_B6 partial (external CLI gates deferred)".
- `[P2]` `arm_b_kernel_closure/arm_b_verify.py:2118` (`solve_wheatstone_2d_newton`): name says "Newton" but the implementation is alternating monotone 1D bisection in rotated (m,d) coordinates — there is no Jacobian. This is mathematically sound (each 1D slice is strictly monotone; the r<2 cusp at u_a=u_b is honestly handled via the 1e-35 residual relaxation with justification), only the name/docstring mismatch is misleading. Fix: rename to `solve_wheatstone_2d_bisect`.
- `[P2]` `STAGE1_VERDICT.json` separation_table Pair 5 / `build_separation_table` (`arm_b_verify.py` ~2700): cell `T2_D_skew = "BLIND to bath-orthogonal U"` overstates — `D_skew(v1,v2)=v1^T(A-A^T)v2` distinguishes A1 vs A2=U A1 Uᵀ for generic probes; blindness holds only for probes in the resolved top-2 subspace (the pair's `blind_to` list correctly omits D_skew). Fix: qualify the cell ("BLIND for resolved-subspace probes").
- `[P2]` `arm_b_verify.py:1838-1846` (`compute_word_milnor_fox_magnus` docstring): leftover deliberation text ("...! Wait: verify order..."). The order itself is fine — enforced by `require(fox_aug == mag_coeff)` and equality with the braid-oracle value. Fix: delete the musing.

**Component-by-Component Verification Matrix:**

| Component | Result |
|---|---|
| Pair 1 (Y–Δ) | VERIFIED — exact Fraction r=2 Schur match enforced; Decimal(prec=80) bisection KCL <1e-65 with strict variational-minimum check; S₃=(1/2)ln(27/16) to 1.4e-42; r=3 gap √2−1 to 4.7e-76; r=3/2 sign flip and r=3 tangent reciprocity <1e-35 all gated by `require` |
| Pair 2 (Hall βJ) | VERIFIED — J skew/row-sum-zero enforced; 90 exact quadratic-blindness, 10 radial, 45 exact β-recoveries (D_skew=2βv₁ᵀJv₂); chiral scope honesty 6/1≠10/1 |
| Pair 3 (joint cloak) | VERIFIED — 4-network family, T₁ β-blindness <1e-45, T₂ recovers 3/5 exactly; interior-flux cloak: exact Fraction Schur identity (Δ(5/12,1/3,1/3)+⅙J) enforced, flux enters nonlinear KCL honestly via `extra_interior_current`, r=2 nonlinear match 1.4e-76, slope gap 0.0184; untied residual: tied≈0 vs untied 3ln3 to 9.7e-40 |
| Pair 4 (Berry/pentagon/EP₃) | VERIFIED — QGT sign convention Q=g−iF/2 with closed forms checked; Δg=0 exact across bundle, Kähler–Schur (exact QI pinv w/ 4 MP axioms), and all 5 pentagon trees; Φ_pent=(p₁+p₂)q ∈ {2,16,−15/4} recomputed; EP₃ GLR +1, Krein sigs [1,−1,1], Petermann (1+ε⁴/4)²/ε⁴ and (1/9)δ^(−4/3) exact |
| Pair 5 (oblique MZ) | VERIFIED — A1 non-normal, charpoly exactly λ⁴−15λ³+73λ²−129λ+70; orth/Hermitian Schur and K_m^orth identical by exact algebra; oblique P=RLᵀ separates all m=1..5; Dyson residual exactly 0 (non-tautological recursion check); AUDIT-085R: true biorthogonal PAQ=0 vs Hermitian 66 |
| Pair 6 (Brunnian n=3,4,5) | VERIFIED — Artin formulas exact; strand deletion → exact identity in Aut(F_{n−1}) for every strand; crossings 12/44/132; μ̄=1 via two independent oracles (braid Magnus == word Fox) plus all lower distinct-index Fox derivatives zero (2/9/40); XOR RatPolymatroid axioms over all (2ⁿ)² pairs, proper TC/MI=0, I_n=(−1)ⁿ by inclusion–exclusion |
| KG_B1..KG_B6 | VERIFIED — all six present, none dropped/weakened; KG_B6 honestly scoped `in_script_plus_external_cli` with external gates listed |
| R5 controls (4+2) | VERIFIED — all execute real verifiers on domain-valid inputs via `require` guards; no self-throws, tautologies, or hardcoded passes |
| I/O / JSON / `--check` | VERIFIED WITH GAP — O_NOFOLLOW chain walk, fstat drift check, atomic O_EXCL write, dup-key/NaN/overflow/underflow rejection, bool-vs-int and ±0.0 strict equality, full byte-level `--check`; **gap: prereg/synthesis anchor hashes never checked against on-disk files (the P1 above)** |
| 4-file parity | VERIFIED — all report numbers match JSON exactly (S₃, errors, fractions, kernel diffs, crossings, I_n, Wheatstone sweep 1.4142/1/0.5/0.25 and separation 0.0174122026885); N0 consistent across prereg/JSON/report; minor label nit P2 |

---

## 3. Router Line-Number Cross-Check (All 5 Findings Independently Confirmed on Disk)

| ID | Severity | Confirmed Exact Location | Status |
|---|---|---|---|
| F1 | `[P1]` | `arm_b_verify.py:36-37`, `2623-2624`, `2800-2883` (`PREREG_ANCHOR_SHA256` / `SYNTHESIS_ANCHOR_SHA256` hardcoded, never hashed from disk in `--run` or `--check`) | **CONFIRMED** |
| F2 | `[P2]` | `arm_b_verify.py:2679` -> `STAGE1_REPORT.md:7` (header states `` `6/6` kill gates `in_script` `` while `KG_B6` scope is `in_script_plus_external_cli`) | **CONFIRMED** |
| F3 | `[P2]` | `arm_b_verify.py:2118-2136` (`solve_wheatstone_2d_newton` uses alternating 1D monotone bisection in `(m, d)` coordinates, not Newton/Jacobian) | **CONFIRMED** |
| F4 | `[P2]` | `arm_b_verify.py:2559` -> `STAGE1_VERDICT.json` Pair 5 (`"T2_D_skew": "BLIND to bath-orthogonal U"` omits resolved top-2 subspace qualification) | **CONFIRMED** |
| F5 | `[P2]` | `arm_b_verify.py:1848` (`compute_word_milnor_fox_magnus` docstring retains `"! Wait: verify order on u=x1, v=x2:"`) | **CONFIRMED** |
