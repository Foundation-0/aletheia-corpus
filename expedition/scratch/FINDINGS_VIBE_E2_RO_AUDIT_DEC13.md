All 12 files reviewed. Final audit:

## Audit Results

**Study A (`study_A_hone17`) — PASS**
- Lean: no `sorry`/`axiom`/`native_decide`/`Classical.choice`; 50 `#print axioms` (HarvardGdnRouterCert.lean:361-411). Theorems are genuinely general (quantified over arbitrary `Scalars`/`Split` structures, e.g. `protectedStream`, `stableTopK`, `sweep`); hardcoded ones (`decayLeak`, `roundingFlip`) are explicitly labeled numeric witnesses, not general claims.
- C: exact `__int128` rational arithmetic recomputed from integer inputs; only float use is the volatile binary64 negative control (harvard_gdn_router_cert.c:358-371), honestly scoped. Input range validated (`:386-393`).
- Python: `Fraction` throughout; floats only in `rounding_trap()` and never serialized (verify_harvard_gdn_router.py:236-247); `require()` not bare `assert`; 96 mutants all must fail (`:76-80`).
- STUDY.md: explicitly disclaims any inference about the real model ("uses synthetic inputs throughout", STUDY.md:7). No IDs/path leaks.

**Study B (`study_B_hone18`) — PASS**
- Lean: pure `Init` development; zero-axiom Int ring built constructively; 40 `#print axioms` (EpisodicOriginEpochCarryCert.lean:1055-1094); general quantified theorems (`geom_identity`, `carry_stable_rat`, `fwht8_iso`), no vacuity.
- C: i128/U256 exact arithmetic with explicit widening and overflow `die()` checks; recomputes all certificate fields; no embedded expected results.
- Python: `Fraction`-only, deterministic integer LCG, `require()`-based checks; 72 mutants with zero false accepts enforced (verify_episodic_certs.py:419-421).
- STUDY.md: synthetic-benchmark claims match code; no overclaim, no leaks.

**Study C (`study_C_siliquant159`) — PASS_WITH_CAVEAT**
- Lean: no `sorry`/axioms, 60 `#print axioms` (PcWscFirewallCert.lean:84-143), but several theorems are pure tautologies adding no evidentiary weight: `clip_radius_exact : 9 = 9` (:71), `spike_radius_cross_exact : 7569*2500 = 7569*2500` (:70), `adaptive_lowfreq_shift_exact : 64 = 64 ∧ 0 = 0` (:54), `high_step_exact`/`low_step_exact` (:17-18). Acceptable only because STUDY.md honestly frames these as exact witnesses of a synthetic proxy, not general properties.
- C: genuinely recomputes every field from parsed `certificate.json` (pcwsc_firewall_cert.c:404-480) with overflow-checked i128 rationals; `expect_rat` compares against declared values, not literals.
- Python: `Fraction`-only (docstring claim holds), no bare asserts, 72 mutants all must be killed (verify_pcwsc_firewall.py:371-379).
- STUDY.md: honest scope — explicitly denies white-box immunity and reports the adaptive counterexample.

## Top hardenings
1. **Study C Lean**: replace tautological identities (`9=9`, self-product equalities at PcWscFirewallCert.lean:17-18,54,70-71) with cross-multiplied identities tied to the witness vectors so each theorem carries actual content.
2. **All studies**: none required beyond the above; the only floating-point exposure (Study A's binary64 trap, Study C's timing `now_sec`) is confined to negative-control/timing paths and never feeds certificate fields — keep it that way.
