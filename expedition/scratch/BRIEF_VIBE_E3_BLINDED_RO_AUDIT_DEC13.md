You are an independent read-only adversarial code and mathematical verifier (strictly `read_file` ONLY; use parallel `read_file` calls to finish within 16 turns).
Inspect all four blinded verification studies in the current working directory:
- `study_A_math0_99/` (`STUDY.md`, `lean/Kuo.lean`, `src/kuo_k33_cert.c`, `python/verify_kuo_k33.py`)
- `study_B_transverse12/` (`README.md`, `lean/VisualTaint.lean`, `verify.c`, `verify.py`)
- `study_C_silikernels31/` (`README.md`, `lean/RingDoorbellGumbelGuard.lean`, `verify.c`, `verify.py`)
- `study_D_siliquant159_hardened/` (`STUDY.md`, `lean/PcWscFirewallCert.lean`, `src/pcwsc_firewall_cert.c`, `python/verify_pcwsc_firewall.py`)

For EACH study (`A`, `B`, `C`, `D`), audit rigorously for REAL defects (zero cosmetic nitpicking):
1. **Lean Soundness & Anti-Vacuity:** Check for `sorry`, `axiom`, `native_decide`, `Classical.choice`, missing `#print axioms`, OR vacuous/tautological theorems (hardcoded numeric `rfl` identities claiming general algebraic laws). On Study D specifically, verify whether the hardened Lean file now genuinely proves universal algebraic laws instead of literal numeric tautologies!
2. **C11 True Independence:** Check whether C11 genuinely recomputes all invariants from parsed inputs with safe overflow guards (zero hardcoded expected summaries or tautological `lhs==rhs` shortcuts).
3. **Python Purity & Mutants:** Check for bare `assert`s, float leakage into exact claims, or weak/no-op mutant tests.
4. **Prose-vs-Witness Honesty & Hygiene:** Check `STUDY.md`/`README.md` for scope overclaims, internal tracking IDs, or host-path leaks.

Output your structured final audit directly in your response (compact, <= 40 lines total):
- Per-study verdict (`PASS`, `PASS_WITH_CAVEAT`, or `NEEDS_FIX`) with exact `file:line` citations for every finding.
- Top 1-2 actionable hardenings (if any) across all four studies.
