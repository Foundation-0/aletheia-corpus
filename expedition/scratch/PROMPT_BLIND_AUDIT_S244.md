Work strictly as ONE agent; NEVER invoke workflow/subagent tools and NEVER run shell/bash commands.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-1 blinded audit of a self-contained Lean 4.36.0 + exact-arithmetic Python verification bundle in the current working directory.

Do NOT modify any files. Read ALL files in full using parallel read calls:
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
- `Strike1.lean`, `VerifyAxioms.lean`
- `Strike1/ZPhi.lean`, `Strike1/ChebyshevObstruction.lean`, `Strike1/V120Geometry.lean`, `Strike1/FourDesignIsotropy.lean`, `Strike1/V720Covering.lean`
- `verify_strike1.py`, `STRIKE1_RECEIPT.md`

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Check for ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or Mathlib dependencies.
   - Verify `VerifyAxioms.lean` `#print axioms` coverage against EVERY headline theorem claimed in `STRIKE1_RECEIPT.md` (113 listed vs 744 total theorem declarations in `Strike1.*` — check whether unprinted theorems/defs are covered transitively or unchecked).
   - Inspect EVERY major theorem signature carefully for vacuity, tautology, degenerate hypotheses, unused arguments, or hidden weakening (e.g., `False -> P`, `x == x`, missing positivity/non-degeneracy guards, or naming/docstring overclaims vs proved statement).
2. **Mathematical Exactness of Claims:**
   - **`ZPhi.lean`:** Ordered integral domain laws for `ZPhi` (`Z[phi]`) and `ZPhiSqrt2` (`Z[phi, sqrt(2)]`), `nonneg_total`, `mul_eq_zero`, `two_mul_sq_ne_sq`.
   - **Part A (`V120Geometry.lean`, `ChebyshevObstruction.lean`):** Check 120 vertices of `2V_120`, `2I` transitivity, nearest-neighbor bound `<= 2*phi` (`alpha_nn = pi/5` vs `theta_pack = pi/10`, `T_5(phi/2) = -1` vs `T_5(cos(pi/10)) = 0`), regular tetrahedral cell `cos^2(theta_cov) = (2+3*phi)/8`, Voronoi global optimality over all 120 vertices, `4y^2 + 2y - 11 = 0` mod-2 unit obstruction in `Z[phi]` & Gauss-lemma content obstruction, and `V120`/`V600` complementary `pi/6` duality.
   - **Part B (`FourDesignIsotropy.lean`):** Check all-`n` `zener_isotropy_iff_four_design`, `cauchy_born_zener_eq_one_iff`, `elastic_quartic_decomposition`, all-`n` `D_n` formula `A(D_n) = 2/(n-2)` (`= 1 iff n = 4`), `2V_120`, `2E_8` (`112 + 128` with spinor odd 4th moment vanishing), and concrete `[24,12,8]` Golay `G_24` `4,096`-codeword `W24` pipeline (`lambda_1 = 253`, `lambda_2 = 77` -> `Lambda_24` 196,560 4-design `A = 1`).
   - **Part C (`V720Covering.lean`):** Check `H_4` simple roots & dual rays, `600` dual vertices `V_600` & Voronoi optimality of `P_0` / `P_3` (`H_4` reflection invariance on `V_120` vs `V_600`), entrywise nonnegative `4x4` `M^(0)` and `6x6` `M^(3)` certificates in `Z[phi, sqrt(2)]`, global covering bound `cos^2(theta_cov(V_720)) = (96 + 121*phi + (57 + 86*phi)*sqrt(2))/604` attained tightly at `W_1`, quartic `151t^4 + 582t^3 + 89t^2 - 1822t - 1759 = 0`, and `psi_151 : Z[phi, sqrt(2)] -> Z/151Z` unit homomorphism proving `v720_covering_no_monic_root`.
   - Verify the two scope boundaries in `STRIKE1_RECEIPT.md` §3 (algebraic Chebyshev obstruction vs transcendental Niven bridge; `Z[phi, sqrt(2)]` cone coefficients vs real cone `R_>=0` + `V_600` `H_4` reflection invariance in Python vs Lean).
3. **Exact-Arithmetic Python Verifier (`verify_strike1.py`) Rigor:**
   - Verify exact `int`/`Fraction`/`QPhi`/`QPhiS2` arithmetic on all mathematical checks (check `to_float`/`math.acos`/`math.sqrt` usage strictly for display vs verification, zero bare `assert`s, zero tautologies).
   - Verify ALL 6 R5 must-fail controls are genuinely domain-valid inputs hitting the real verifiers (not synthetic early range rejections or self-throws).
   - Check `196,560` Leech enumeration performance/correctness and whether `verify_strike1.py` performs any Lean static/live check.
4. **Law-4 Prior-Art (`N0`/`N1`/`N2`) & Public Hygiene / Licensing:**
   - Check novelty tags (`N0`/`N1`/`N1+`/`N2-candidate`) and citations (Coxeter, Conway–Sloane, Lehmer, Niven, Conway–Jones, Zener, Delsarte–Goethals–Seidel, Venkov, Bannai–Bannai) for honest scope boundaries.
   - Check for ANY raw unix home paths (`[REDACTED_SECRET:unix_home_path]`), `$HOME/...` paths, internal tracking IDs (e.g., `track-s*`, `Strike1`/`STRIKE-1`, `LOCK-C*`), or missing `LICENSE` / `ATTRIBUTION.md` / SPDX headers.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
