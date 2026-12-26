# Strike B · 23 December 2026

**The exact calculation beats the saved record. Full Lean verification of the improvement remains open.**
- The [attested record](sources/attestation.json) is 130144/133253 (97.6668442737%) under the site's RH foundation.
- It counts a double zero twice. One Fejér hat, a step window and tests x, x² give the optimum at t = 237840/133253.
- **P1 arithmetic PASS.** Adding x³, x⁴ gives 1821503/1864813 (97.6775151181%) at t = 3329760/1864813.
- The gain is 26516187/248491926689, about 0.0106708445 percentage points.
- Weights are (−741600, −689295, 0, 104055)/1864813. Powers 1, 2, 4 solve every standard row in this fixed model.
- The opening cap S₂/N ≤ 1651/1250 gives 2099/2500 by 3N ≤ 2L + S₂. Singles and triples attain equality.
- Beating the record via moments alone needs S₂/N capped below 139471/133253 or S₃/N below 158125/133253.
- [Arithmetic.lean](receipts/arithmetic.log) passed leanchecker --fresh RC=0. [Reference preparation](receipts/reference.log) returned RC=0.
- **Full proof OPEN.** [Solution.lean build](receipts/single.log) and [FourDetectors.lean prerequisite](receipts/common.log) stop mid-build. No candidate dual-kernel receipt.
- **Next** run replay.sh single, then fresh and export with MODULE_DIR=single, then check for target matching, nanoda and Lean.
- The best single marked addition tested, mk1 1 3, gives 4061265542324/4157771773255. Its mixed moments still need proof.

**P2 finite models PASS.** At r = 1 + 10⁻⁸⁰ the [Bareiss inertia](receipts/zeta_bareiss_inertia.base.log) was (+,−,0) = (2,1,1) in dimension four.
One coordinate missed the pair, giving (1,0,0). Coalescence gave (2,0,2) in dimension four. No inference about actual zeros follows.

**Note 000201 N0 PASS.** Sparse Lake RC=1 lacked Note 000017. The [dependency-complete build](receipts/note_build.log) passed 142 modules and 32 axiom lists, RC=0.
At distance 1/4 the limiting LP rate lies in (0.3495989460321838, 0.3495989460321840). Actual binary codes stay strictly below it.
**Law 5 REJECT** for direct moment transfer. Equal moments 0–3 and low give different ripple squares. No quotient operator map was established.

[R4 PASS](receipts/r4.log) for all four verifiers in all three modes, RC=0, zero bare assertions. All 14 replay logs matched byte for byte.
The temporary checkout was removed. See the [full report](STRIKE_B_REPORT.md) for derivations and receipts.
