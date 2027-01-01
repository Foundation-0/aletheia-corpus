# Swarm AQ Brief — `aq-auditor-r4` (Independent Zero-Shared-Code Lean & R4 Auditor for Swarm AQ)

## Mission
Independently audit ALL THREE standalone pure-`Init` Lean 4.37.1 files produced by Swarm AQ:
1. `silicon_laws/SiliconConservationLaws.lean`
2. `s4m03_g2/Spin6G2QuotientWall.lean`
3. `skew_brace/SkewBraceTorsion.lean`

## Hard Gates
- NEVER invoke `leanchecker --help` or `leanchecker -h`.
- Wrap ALL `lean` / `leanchecker` calls in `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --timeout-seconds 300 --exec ...`.
- For EACH of the 3 Lean files, verify: `import Init` only, `0` sorry/axiom/`native_decide`, `lean -DwarningAsError=true rc=0`, `leanchecker --fresh rc=0`, exact theorem count, and binder-quantified universal statements.
- Write independent zero-shared-code R4 verifiers (`verify_aq_all_r4.py`, 0 bare `assert`s, exact `int`/`Fraction`, verifying Cartan `det C_{D_4}=4` / `det C_{E_8}=1`, `K=8,256`, $G_2$/$\mathrm{Spin}(6)$ orbits, and $S_3/D_4/Q_8$ skew-brace YBE non-involutivity across `-I -B`, `-I -O -B`, `-I -B -W error` with identical SHA256).
- Write final `SWARM_AQ_AUDIT_REPORT.md` with exact SHA256 hashes, theorem counts, R4 3/3 receipts, and `READY_FOR_PR` / `HOLD` per file! Flush early!
