You are an independent adversarial mathematical and formal-verification auditor reviewing a read-only study snapshot in the current working directory:
- `studies/caelis-sleep-resolvent/`
- `.github/workflows/verify-caelis-sleep-resolvent.yml`

Perform a thorough, sceptical, first-principles audit of every file in this snapshot. Do not assume anything passes without inspecting the exact source code and independently checking the claims.

Audit all five areas:
1. **Lean 4 Formal Verification (`lean/CaelisSleepResolvent.lean`, `lean/VerifyAxioms.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`):**
   - Check that all public theorems are non-vacuous, mathematically faithful to the claims in `README.md`, free of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or classical axioms, and that `VerifyAxioms.lean` covers 100% of public theorems.
   - Verify the four theorem families:
     (a) PSD ridge-resolvent / variational push-through identity $(H + aI)^{-1} = \lambda (I + \lambda S)^{-1}$ ($\lambda = 1/a$),
     (b) $d=3,4$ Faddeev–LeVerrier exact polynomial resolvent and $O(Nd^2)$ solver identity,
     (c) Weighted ridge leverage scores $\ell_i(\lambda) \in [0, 1)$, effective dimension $d_{\mathrm{eff}}(\lambda) = \sum_i \ell_i(\lambda) \le \operatorname{rank}(S)$, strict monotonicity in $\lambda$, and Cauchy–Schwarz $S^{d-1}$ quadrature variance reduction (plus isotropic equality control),
     (d) Companion $SU(2) \cong S^3$ hysteretic Schmitt-trigger + rational Cayley frame-lock dwell bound, chatter elimination, and exact unit-norm preservation.
2. **Cross-Language Exact-Arithmetic & Witness Parity (`python/verify_caelis_sleep_resolvent.py`, `src/caelis_sleep_resolvent_cert.c`, `certificate.json`, `lean/CaelisSleepResolvent.lean`):**
   - Verify that Python uses exact `int`/`Fraction` (zero floats in exact certification, zero bare `assert`s) and C11 uses exact arbitrary-precision integer/rational arithmetic (zero `__int128`, strict ISO C11).
   - Verify that all algebraic witnesses, rational values, leverage scores, variance gaps (including both $\lambda=1$ and $\lambda=3$ plus isotropic controls), and Cayley/Schmitt trajectory outputs match across Lean, Python, C11, and `certificate.json`.
3. **88-Mutant Suite Genuineness (`python/verify_caelis_sleep_resolvent.py`, `src/caelis_sleep_resolvent_cert.c`):**
   - Inspect EVERY SINGLE ONE of the 88 mutants (`1..88`) in BOTH Python and C11.
   - Verify that every mutant is a genuine single-site operator, formula, index, sign, coefficient, or guard mutation inside the computation itself — NOT a witness-input perturbation, NOT a post-hoc overwrite/negation of an already computed scalar, and NOT a trivial forced error flag.
   - Verify that Python and C11 implement semantically identical mutations for each ID `1..88` and that each mutant is genuinely killed by the verification checks while the nominal (`0`) run passes cleanly.
4. **Strict ISO C11 Safety, Portability & Benchmark Validity (`src/caelis_sleep_resolvent_cert.c`):**
   - Check strict ISO C11 conformance (`-std=c11 -Wall -Wextra -Werror -pedantic`, no GNU extensions, no `__int128`, no UB, checked `snprintf`/buffer bounds, proper memory/overflow guards).
   - Check the `--bench` floating-point kernels (Faddeev–LeVerrier $4\times 4$ vs Gaussian elimination, and Schmitt-Cayley $SU(2)$ trajectory validation) for genuine accuracy checks, dead-code-elimination resistance, and honest framing.
5. **Harness, CI Workflow, Documentation & Hygiene (`check.sh`, `.github/workflows/verify-caelis-sleep-resolvent.yml`, `README.md`):**
   - Check `check.sh` for completeness (comment-stripping Lean scanner, exact theorem/mutant count assertions, 3-mode Python isolation, `-O3` + ASan/UBSan C11, byte-identical certificate check, fresh kernel replay).
   - Check `.github/workflows/verify-caelis-sleep-resolvent.yml` for pinned Lean toolchain SHA-256, minimal permissions, and end-to-end execution.
   - Check `README.md` for mathematical precision (every inequality has its hypotheses stated, honest scope separating the 3 PSD-resolvent families from the companion $SU(2)$ family), accurate prior-art attribution (`arXiv:2611.22070` and `arXiv:2612.07754`), and zero host paths, secrets, or stray internal tags.

End your report with:
```
VERDICT: PASS   (or VERDICT: FAIL)
BLOCKERS: None  (or numbered list of concrete blockers with file:line)
```
