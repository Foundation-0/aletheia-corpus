You are conducting a blinded, independent adversarial audit of a standalone formal-verification and computational mathematics study staged read-only in the current directory.

Inspect every file in this snapshot thoroughly:
- `studies/caelis-sleep-resolvent/README.md`
- `studies/caelis-sleep-resolvent/lean/CaelisSleepResolvent.lean`
- `studies/caelis-sleep-resolvent/lean/VerifyAxioms.lean`
- `studies/caelis-sleep-resolvent/lean/lakefile.toml`
- `studies/caelis-sleep-resolvent/lean/lake-manifest.json`
- `studies/caelis-sleep-resolvent/lean/lean-toolchain`
- `studies/caelis-sleep-resolvent/python/verify_caelis_sleep_resolvent.py`
- `studies/caelis-sleep-resolvent/src/caelis_sleep_resolvent_cert.c`
- `studies/caelis-sleep-resolvent/certificate.json`
- `studies/caelis-sleep-resolvent/check.sh`
- `.github/workflows/verify-caelis-sleep-resolvent.yml`

Audit rigorously for any mathematical, formal, computational, or methodological flaw:
1. **Lean 4.36.0 soundness & non-vacuity:**
   - Are there any `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or custom macros/elaborators?
   - Do `SolvesPos` ($D > 0$), inverse uniqueness (`solves_unique`), rational ridge decoding (`ridge_resolvent_decode`), constructive positive-denominator existence (`D3_ge_one`, `D4_ge_one`, `solvesPos3`, `solvesPos4`), eigenmode strict monotonicity (`mode_rational_increasing`), weighted scaled-factorisation rank ceiling (`rank_ceiling_weighted`), dimension ceiling (`dim_ceiling`), strict leverage monotonicity (`node_comparison_strict`, `effective_increases_strict`), grounding positivity (`ground_positive`), Cauchy–Schwarz `↔` uniqueness (`weighted_cauchy_eq_iff`, `importance_unique`), and $4\times 4$ orthogonal matrix Cayley equivalence (`cayley_matrix_orthogonal`, `cayley_matrix_equiv_quat`) have non-vacuous, mathematically faithful hypotheses and conclusions?
   - Does `VerifyAxioms.lean` cover 100% of public theorems (`215/215`) with empty axiom sets?
2. **Cross-language mathematical & witness parity:**
   - Do Lean witnesses (`boundary_sixteen`, `dwell_motion`, `isotropic_control`, `sample3_normal`, `sample4_filters`, `rank_two_ceiling`, `sample_variance`) match Python, C11, and `certificate.json` consistently without silent parameter drift?
   - Does every active step of the Schmitt-Cayley trajectory cross-check Hamilton quaternion multiplication against the independent $4\times 4$ orthogonal matrix Cayley transform?
3. **Mutant integrity (`88/88`):**
   - Are all 88 Python and C11 mutants genuine single-site operator/guard/control-flow mutations (no hardcoding or overwriting observed outputs/expected counts, no multi-site C mutations)?
4. **C11 ISO strictness & benchmark anti-gaming:**
   - Is `caelis_sleep_resolvent_cert.c` strictly ISO C11 (`-std=c11 -Wall -Wextra -Werror -pedantic`, zero `__int128`, portable integer formatting, checked I/O and timing)?
   - Does `--bench` use runtime-varying SPD pools, defeat constant-folding and dead-code elimination across all 16 entries and all 4 quaternion components, and validate numerical accuracy and finiteness?
5. **Harness, CI, and README claim-to-proof fidelity:**
   - Does `check.sh` use comment-stripping declaration-aware theorem counting with exact count enforcement and `\bpartial\b` detection?
   - Does `README.md` match every theorem hypothesis, scope boundary, arithmetic cost caveat, and prior-art attribution accurately without overclaiming, internal identifiers, host paths, or tool branding?

Do NOT write to the workspace (it is read-only). If you run any verification command, use a fresh temp directory under `/tmp` and clean it up before finishing. If you run Lean commands, serialize with `flock /tmp/lean_build.lock`.

End your report with:
- `BLOCKERS:` (list each concrete blocker, or `None`)
- `NITS:` (list any minor observations, or `None`)
- `VERDICT: PASS` or `VERDICT: FAIL`
