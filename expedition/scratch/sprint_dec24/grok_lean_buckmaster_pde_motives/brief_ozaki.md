# Brief: Pure-Init Lean 4.37.1 Builder — Ozaki Symmetric AA^T Trichotomy & Exact Multi-Prime CRT Bounds

You are `lean-ozaki-trichotomy` in a pure-`Init` Lean `4.37.1` formalization factory (`grok-lean-buckmaster-pde-motives`).

## MANDATORY TECHNICAL DISCIPLINE
- **PURE-`Init` LEAN `4.37.1` ONLY!** Zero `Mathlib`, zero external packages, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`!
- **SAVE-EARLY INCREMENTAL CORE:** Within your FIRST 15 tool turns, save a compiling core `ozaki_trichotomy/OzakiSymmetricTrichotomy.lean` (10–15 solid theorems) and verify compilation via:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- bash -c 'lean -o /tmp/oz_test.olean ozaki_trichotomy/OzakiSymmetricTrichotomy.lean'`
  **PERMANENT BAN:** NEVER run `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug in Lean 4.37.1)!
- Expand iteratively to 45–65 substantive theorems with ZERO tautologies or vacuous hypotheses!

## MATHEMATICAL TARGET (CROSS-FAMILY VERIFIED FROM BUCKMASTER STAGE-13 / `Moissanite-Labs/kernels#126`)
Formalize in pure-`Init` Lean `4.37.1`:
1. **Exact Ozaki Block-Split Bit-Budget & Asymmetric vs Symmetric $AA^T$ Trichotomy:**
   - Given $s$ non-overlapping $\beta$-bit integer slices (each entry bounded by $|a^{(i)}| < 2^\beta$), inner dimension $n \ge 1$, and IEEE-754 binary64 exact-integer significand ceiling $M = 2^{53}$:
   - Prove the exact worst-case inner-product bound for a single slice product $a^{(i)} \cdot b^{(j)}$ is $n \cdot (2^\beta - 1)^2 < n \cdot 2^{2\beta}$, and for an off-diagonal symmetrized pair $a^{(i)} (a^{(j)})^T + a^{(j)} (a^{(i)})^T$ summed directly before accumulation, the bound doubles to $2 n \cdot (2^\beta - 1)^2$.
   - Prove the **Exact Buckmaster Stage-13 Trichotomy at $n = 152642, \beta = 17, s = 6$**:
     - Diagonal / single-product term: $152642 \cdot (2^{17} - 1)^2 < 2^{52} < 2^{53}$ (EXACT in FP64 with 1 full bit of safety headroom!).
     - Naive sum-pair schedule ($21$ paired products): $2 \cdot 152642 \cdot (2^{17} - 1)^2$ — check exact comparison vs $2^{53}$ (and prove exact threshold $n_{\max}(\beta)$ where single-product fits $2^{53}$ while doubled sum-pair overflows or loses exactness, e.g., exact characterization of $n \cdot 2^{2\beta} \le 2^{53}$ vs $2n \cdot 2^{2\beta} > 2^{53}$!). Wait: verify exact arithmetic: $152642 \cdot 2^{34} \approx 2.622 \times 10^{15} < 2^{52} = 4.503 \times 10^{15}$, and $2 \cdot 152642 \cdot 2^{34} \approx 5.245 \times 10^{15} < 2^{53} = 9.007 \times 10^{15}$, whereas summing TWO slices with signed carries (`|s_i| <= 2^{17}` in round-to-nearest split gives factor `4` or concatenated `[A_i, A_j]` doubles `n` to `2*152642 = 305284` -> check `ozaki_schur.py` in `[REDACTED_SECRET:unix_home_path]/Projects/Moissanite-Labs/kernels` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_cuda_rns_julia_cert` for the EXACT formula!). **READ the exact formula from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_cuda_rns_julia_cert/JULIA_VERIFIER_BOTTLENECK_BREAKTHROUGH.md` before formalizing so every bound matches to the exact bit!**
   - Prove the exact triangular count identity: symmetric $AA^T$ uses $\frac{s(s+1)}{2} = 21$ width-$K$ `dgemm`s (at $s=6$), whereas general asymmetric $AB$ requires $s^2 = 36$ `dgemm`s, giving exact multiplicative savings $\frac{2s}{s+1} = \frac{12}{7}$ (and strict inequality $\frac{s(s+1)}{2} < s^2$ for all $s \ge 2$).
2. **Exact 8-Term FP64 Inertia-Flip Counterexample Witness & Exactness Necessity:**
   - Formalize a concrete finite integer/dyadic $2 \times 2$ (or $3 \times 3$) symmetric matrix witness (with exact rational eigenvalues / Sylvester principal minors / determinant sign) showing that a tiny perturbation $\delta$ at ULP scale flips the Sylvester inertia signature from $(+2, 0, 0)$ (positive definite) to $(+1, 0, -1)$ (indefinite), proving why exact/certified Schur complement arithmetic is structurally required!
3. **Exact Multi-Prime CRT Unique Reconstruction & Signed Centering Soundness:**
   - Formalize pairwise-coprime prime moduli $P = \prod_i p_i$, Bezout/CRT uniqueness (`x ≡ y (mod p_i)` for all $i \implies x \equiv y \pmod P$), and exact centered-residue recovery (`|x| < P/2` recovers $x$ uniquely from its residues mod $p_i$), plus exact Kulisch unaligned bit-width lower bound (`2098 + 2098 + log2(n)`) vs exponent-aligned bit-width bound!
4. **Companion Pure-Python R4 Verifier:** Write `ozaki_trichotomy/verify_ozaki_trichotomy.py` (stdlib only, exact `int`/`Fraction`, 0 bare `assert`s, R4 3/3 clean).

Post progress + final handoff to `@lean-auditor-w5` as soon as your core compiles and again when full 45+ theorem module is ready!
