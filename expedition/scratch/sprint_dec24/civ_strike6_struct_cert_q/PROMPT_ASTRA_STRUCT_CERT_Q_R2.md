# StructCert-Q Round 2 — Independent Cross-Family Adversarial Audit, Hardening & Final Seal

You are performing Round 2 independent verification and hardening on `StructCert-Q` in `./deliverable/`.
Round 1 built a full exact-rational structural safety verification suite (seismic base-isolation survival, linear-modal blindness under P-Delta softening, controlled vertical collapse zero-lateral-kick cone, and bridge aeroelastic flutter + TMD upgrade).

## Your Mission (Adversarial, Exact, Zero Shortcuts)
1. **Read Everything in `./deliverable/` First:**
   - Read `THEOREMS.md` (especially Section 5 — Round 1 explicitly listed caveats/points for Round 2 audit!), `FINDINGS.md`, `README.md`, the engine, the independent checker, the mutation suite, and the certificates.
2. **Independent Mathematical & Code Audit (Zero Mercy):**
   - Verify EVERY mathematical inequality, ODE/Lyapunov/Chetaev/escape-tube step, rational `sin`/`cos`/polynomial enclosure, and continuous-time soundness guarantee in the independent checker.
   - Check parser hardening: does the checker reject JSON floats, exponents, `NaN`/`Inf`, booleans, duplicate JSON keys (including nested), Python-version-dependent `Fraction` strings (`"1_1/2"`, `"1/ 2"`), huge-exponent DoS strings (`"1e999999999"`), and tampered claims EVEN WITH statement hashes disabled?
   - Check for ANY hidden floating-point conversions (`float(`, `math.*`), bare `assert`s, vacuous guards, or conservative gaps flagged in `THEOREMS.md` Section 5.
3. **Repair, Tighten & Stress-Test:**
   - Fix ANY mathematical, parser, or soundness defect you uncover (and tighten any Round 1 caveat if a clean exact upgrade exists without breaking runtime).
   - Add an independent adversarial test / mutation batch testing every new edge case (nested duplicate keys, float smuggling, boundary sign flips, parameter-corner swaps).
   - Re-verify:
     - `100%` certificate acceptance by the independent zero-shared-code checker
     - `100%` adversarial mutation kill rate (`0` false accepts, `0` crashes)
     - `3× R4` interpreter-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical SHA-256
     - Re-generate and verify `sha256sum -c SHA256SUMS` (all files, excluding `SHA256SUMS` itself)
     - Verify `0` `__pycache__`, `0` `/home/` paths, `0` em-dashes (U+2014), `0` internal tracking IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave-*`, `Round-*`) in `README.md`, `FINDINGS.md`, and `THEOREMS.md`
     - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0` PASS).
4. **Deliverable Updates:**
   - Update `deliverable/FINDINGS.md`, `deliverable/README.md`, `deliverable/THEOREMS.md`, and `deliverable/SHA256SUMS` to reflect the audited and sealed state.
   - Write a crisp `ROUND2_AUDIT_RECEIPT.md` in `./` (NOT inside `deliverable/`) summarizing: every defect found & fixed (or confirmed clean), exact before/after metrics, `3× R4` SHA-256, mutation kill count, and PR readiness for `[REDACTED_SECRET:private_org_ref]` (`studies/struct-cert-q/`).
