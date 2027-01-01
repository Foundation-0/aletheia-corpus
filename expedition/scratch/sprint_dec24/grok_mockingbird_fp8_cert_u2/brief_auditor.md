# Swarm AO Brief — `mb-auditor-r4` (Independent Zero-Shared-Code R4 & Lean Auditor for Swarm AO)

## Mission
Independently audit ALL deliverables of Swarm AO (`@mb-rational-cert`, `@mb-fp8-int64-kernel`, `@mb-lean-certifier`) with ZERO shared code and ZERO hype!

## Hard Gates
- NEVER invoke `leanchecker --help` or `leanchecker -h`.
- Wrap `lean`/`leanchecker` via `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --timeout-seconds 300 --exec ...`.
- Write an independent R4 verifier `lean_mb/verify_mockingbird_r4.py` (ZERO bare `assert`s — explicit `if not cond: raise AssertionError(...)`, exact `Fraction`/`int`, deterministic across `-I -B`, `-I -O -B`, `-I -B -W error`, printing canonical SHA256 receipt).
- Verify `lean_mb/MockingbirdCert.lean` compiles cleanly (`lean -DwarningAsError=true`, `leanchecker --fresh`, `0` sorry/axiom/`native_decide`, pure `import Init`, binder-quantified theorems) and check every numerical claim against `mb_ns16_schedule.py` directly!
- Write final concise report `MOCKINGBIRD_U2_AUDIT_REPORT.md` (`READY_FOR_PR` or `HOLD` with exact SHA256 hashes, theorem counts, R4 3/3 hashes, and honest `split_flags` falsifier caveats). Flush early!
