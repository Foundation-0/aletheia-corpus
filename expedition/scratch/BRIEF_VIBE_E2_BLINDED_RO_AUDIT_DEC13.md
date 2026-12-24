You are an independent read-only adversarial code and mathematical verifier (strictly `read_file` ONLY; use parallel `read_file` calls to finish within 12 turns).
Inspect all three blinded verification studies located in the current working directory:
- `study_A_hone17/` (`STUDY.md`, `lean/HarvardGdnRouterCert.lean`, `src/harvard_gdn_router_cert.c`, `python/verify_harvard_gdn_router.py`)
- `study_B_hone18/` (`STUDY.md`, `lean/EpisodicOriginEpochCarryCert.lean`, `src/episodic_certs.c`, `python/verify_episodic_certs.py`)
- `study_C_siliquant159/` (`STUDY.md`, `lean/PcWscFirewallCert.lean`, `src/pcwsc_firewall_cert.c`, `python/verify_pcwsc_firewall.py`)

For EACH study (`A`, `B`, `C`), audit rigorously for REAL defects (zero cosmetic nitpicking):
1. **Lean Soundness & Non-Vacuity:** Check for `sorry`, `axiom`, `native_decide`, `Classical.choice`, missing `#print axioms`, or vacuous/tautological theorems that claim general properties while proving only hardcoded numeric identities.
2. **C11 True Independence:** Check whether the C11 verifier genuinely recomputes the mathematical invariants from inputs/certificate payloads OR takes tautological shortcuts (e.g., `lhs == rhs` against hardcoded literals, ignoring parsed JSON values, signed integer overflow risks).
3. **Python Purity & Mutants:** Check for bare `assert` statements, floating-point contamination where exact rational/integer claims are made, or weak/no-op mutant tests.
4. **Prose-vs-Witness Honesty & Hygiene:** Check `STUDY.md` for scope overclaims (e.g., claiming live LLM empirical proof when only exact toy/synthetic witnesses were verified), internal tracking IDs, or host-path leaks.

Output your structured final audit directly in your response (compact, <= 35 lines total):
- Per-study verdict (`PASS`, `PASS_WITH_CAVEAT`, or `NEEDS_FIX`) with exact `file:line` citations for every finding.
- Top 1-2 actionable hardenings (if any) across all three studies.
