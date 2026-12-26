# Adversarial Audit Report — binary64-cliff-atlas-w2

**VERDICT: PASS_WITH_MINOR_NOTES**

**CRITICAL_DEFECTS:** NONE

**MINOR_NOTES:**
- `README.md:16-18` — architecture prose says Tier-1 uses `α = 2(n+1)u‖A‖_F` and tests `A + αI` on failure; the code (`exact_cliff_guard.c`, `tier1_guard_sym_f64`) actually uses `α = 8(n+2)u·tr` (trace) and goes straight to the Rayleigh witness. Documentation drift, not a soundness hole.
- `README.md:93` claims "under 150 MiB RSS" while `w2_10600_benchmark_report.json` (`environment.cloud_offhost_note`) claims "<250 MiB RSS" — inconsistent unverifiable memory figures.
- `exact_tier2_core.c:5` header comment says "5120-bit" BigInt while line ~157 and `T2_BI_LIMBS=384` (header line 17) give 12288 bits — stale comment.

**BRIEF_ASSESSMENT:**
- **(A) Tier-1 soundness — sound.** Negative-diagonal witness is zero-rounding exact; zero-diagonal row check is exact (2x2 principal minor ±|aij|); Rump shifted-Cholesky certifies SPD only on completion with 8(n+2)u·tr shift (generous slack over the ~γ_{n+1} requirement) and the negative-witness Rayleigh test requires q < −16(n+2)u·|v|ᵀ|A||v| with 16× margin; everything uncertain escalates. AC-PF guard uses certified margins (32u/128u vs ~6u actual) matching the exact discriminant; SINGULAR_BOUNDARY correctly falls through to escalation. Orbital guard gates on certified-SPD Σ, uses Bernstein enclosure requiring every coefficient > 2×error plus a Lipschitz-corrected sample witness. No path returns a wrong-sign certified verdict; all margins fail closed to Tier-2.
- **(B) Tier-2 exactness — sound.** Zero-float C11 core is overflow-guarded (fail-closed `t2_fail` on limb overflow in add/mul/shl/divmod), NaN/Inf rejected at bit-unpack, and `t2_rat_is_exact_bin64` is identical to the Python predicate. Multiplicity-aware Sturm inertia loop (counting roots with mult ≥ k across square-free iterations) is mathematically correct and dual-checked against LDLᵀ for n≤5 with fail-closed disagreement abort. Byte-identical C/Python JSON parity is enforced in `check.sh` and CI.
- **(C) Benchmark honesty — figures verified verbatim.** Spot-checked every README table against the JSON: all suite counts, flip rates (e.g., S1_CORE_1000 15.20% 152:92FA/60FS), tube bins (B00 70%/16%, B10 62%, B11 0%), grid MW-equivalents, ACPF2 51/36/21, orbital 1267/2500 and 501 (483 FP/18 FN), S5 latency 1495.90/1528.47 ns, +2.177%, 2.500%, 13 flips, 22.29×/3.29×, sha256 `05d3f336…`, 154,374 entries, 29.63 s — all match. Caveats (meshed 57/118 topologies, k+1/2 grid alignment, no cloud tokens) are disclosed.
- **(D) Tests/CI — clean.** 36 mutants each required to die on all engines; check.sh has static hygiene (no symlinks/CRLF/bare asserts/forbidden C tokens), 5-way parity, telemetry gates; CI pins action SHAs, `contents: read`, no secrets; deploy uses env-var tokens only, spend caps, try/finally teardown. No leaked internal IDs or host paths.
