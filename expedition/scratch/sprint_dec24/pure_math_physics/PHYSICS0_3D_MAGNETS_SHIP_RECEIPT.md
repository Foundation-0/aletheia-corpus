# Ship Receipt: Foundation-0/physics0 PR #44 (3D Frustrated Quantum Magnets LTI)

## Pull Request

| Field | Value |
| :--- | :--- |
| URL | https://github.com/Foundation-0/physics0/pull/44 |
| State | OPEN |
| Branch | `feat/frustrated-3d-quantum-magnets-lti` |
| Head commit | `1f7b44c9c0afa04e3af7d6f21241187da9d6ecff` |
| Files changed | 35 |
| Size | 328 KiB |
| Path | `studies/frustrated-3d-quantum-magnets-lti/` |

## Fresh-Clone Verification

Fresh clone at `$HOME/.cache/pr_stage/physics0_3d_magnets_verify` confirmed at exact HEAD
`1f7b44c9c0afa04e3af7d6f21241187da9d6ecff` (matches live `gh pr view` headRefOid).

### SHA256SUMS integrity

`sha256sum -c SHA256SUMS` inside `studies/frustrated-3d-quantum-magnets-lti/`: **exit 0**, all files OK.

### 3x R4 on `verify_3d_magnets.py`

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

| Pass | Flags | Exit | stderr bytes |
| :--- | :--- | :--- | :--- |
| R4-1 | `-I -B` | 0 | 0 |
| R4-2 | `-I -O -B` | 0 | 0 |
| R4-3 | `-I -B -W error` | 0 | 0 |

Stdout byte-identical across all three passes (`cmp` clean).
Stdout SHA-256: `1697adf5a9ae819eaa1702e5f1568625b489b46f3c11c762740226a1f2563350`

Result summary: `24` certificates, `40` proofs, `15737` pivots, `32` zeros, `status: ok`.

### 3x R4 on `mutate_3d_magnets.py`

~11 s per pass (well under the 90 s threshold, so full 3x R4 was run).

| Pass | Flags | Exit | stderr bytes | Elapsed |
| :--- | :--- | :--- | :--- | :--- |
| R4-1 | `-I -B` | 0 | 0 | n/a (first pass) |
| R4-2 | `-I -O -B` | 0 | 0 | 11103 ms |
| R4-3 | `-I -B -W error` | 0 | 0 | 11385 ms |

Stdout byte-identical across all three passes.
Stdout SHA-256: `8c1e82d92a42c997b35725d864a723f8bb5a82cf7a5c1e822185c08457e1013b`

Result: `688/688` mutants killed, `0` survivors, `status: ok`.
Log SHA-256 (from script output): `d6197aecb82adb67714bed9228a23c9dafb1f9bb4c4890f45fe834739afb850b`.

### Independent audit script (not re-run in this shipping pass)

`independent_audit_3d_magnets.py` (~23 min/run) already completed full re-proof in the
blinded audit. It is **not shipped inside PR #44** (not present in the study directory).
The audited copy was compile-checked for the record:

- Path: `.../pure_math_physics/magnets_3d_blinded_audit_r1/independent_audit_3d_magnets.py`
- SHA-256: `dae37df5e6a7b1546b1c949fc6859c72945ae7a0f51c935366109c1d59005a1a`
- `python3 -I -B -W error -m py_compile`: clean (exit 0).

## Live PR Body Gate

`verify_apros_gate.py --dupes --strict` on the live PR #44 body: **PASS, 0 failures, 0 warnings** (exit 0).
Body ends with: `Posted via an automated research workflow on behalf of ahrazzle.`

### Leak scan (live PR body, `\b` word boundaries)

| Category | Count |
| :--- | :--- |
| `/home/<user>` paths | 0 |
| Em dashes (U+2014) | 0 |
| En dashes (U+2013) | 0 |
| `@`-mentions | 0 |
| Internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-Q*`/`Track S*`) | 0 |
| `Astrakhantsev` (physicist surname, preserved, not flagged) | 0 occurrences in body |

## Cleanup Confirmation

Study directory copied to `$HOME/hf-releases/frustrated-quantum-magnet-certificates/frustrated_3d_quantum_magnets/`
(SHA256SUMS re-verified OK at new location, no `__pycache__`/`*.pyc`).

All four staging directories deleted and verified absent:

| Directory | Status |
| :--- | :--- |
| `$HOME/.cache/pr_stage/physics0_3d_magnets` | ABSENT |
| `$HOME/.cache/pr_stage/physics0_3d_magnets_verify` | ABSENT |
| `$HOME/.cache/pr_stage/capture` | ABSENT |
| `$HOME/.cache/pr_stage/capture_fresh` | ABSENT |
