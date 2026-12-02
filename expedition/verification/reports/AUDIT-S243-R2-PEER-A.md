# Static audit report: SchurSteklov bundle (all 17 files read)

**VERDICT: CONDITIONAL_PASS**
**SEVERITY_COUNTS (C/H/M/L): 0 / 0 / 1 / 9**

I could not run anything in this session. These claims in `STRIKE0_RECEIPT.md` are **unverified-in-this-audit**:
- the live `lake build` and `#print axioms` results (`STRIKE0_RECEIPT.md:5-6`)
- the per-module axiom split (`:30-38`)
- the 3x `-I` Python runs (`:76-84`)
- the mutation run (`:86-89`)
- all SHA-256 hashes (`:119-136`)

---

## Criterion 1: Lean constructive integrity and non-vacuity

- **Toolchain and dependencies.** Pass.
  - `lean-toolchain:1` is `leanprover/lean4:v4.36.0`.
  - `lake-manifest.json:3` lists no packages (`"packages": []`).
  - `lakefile.toml:5-7` defines one `lean_lib` and nothing else.
  - The only imports are internal (for example `SchurSteklov.lean:6-11` and `AquariusA2.lean:16`). There is no Mathlib or `Lean` import.
- **Banned constructs.** Pass. I searched all 8 `.lean` files for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `set_option`, `Classical`, `ofReduceBool`, `trustCompiler`, `by_cases`, `#eval` and `noncomputable`.
  - Every match is inside a comment or docstring (for example `AquariusA2.lean:5,13,239`, `SteklovEnvelope.lean:14,640`, `VerifyAxioms.lean:3,5`).
  - Case splits use `Int.decEq`, `Nat.decEq` and `Int.decLe` (`AquariusA2.lean:105,247`, `GaloisDescent.lean:266,270`).
  - `decide` is used only on small closed propositions.
- **Coverage of `VerifyAxioms.lean`.** Pass, 230/230.
  - The regex `^theorem` finds 66 / 27 / 28 / 31 / 10 / 68 declarations in the six modules. That matches the `#print axioms` blocks at `VerifyAxioms.lean:17-82`, `85-111`, `114-141`, `144-174`, `177-186` and `189-256`.
  - There are no `private` theorems.
  - The verifier also requires the exported theorem set and the axiom output to match exactly, at `verify_strike0.py:1036-1041` and `1110-1114`.
- **Headline theorem signatures.** No vacuous statements, circular hypotheses or unused parameters found.
  - **PolyIdentity.** The ring-level hypotheses are explicit cancellation and inverse conditions (`PolyIdentity.lean:982-1001`). `all_even_n_sum_rule_and_eigenvalues` reduces to `all_even_n_csc_sum_rule_and_dft`, but with the scaled coupling `M*g` rather than restating it (`:1147`).
  - **GaloisDescent.** The iff results take all their assumptions through one structure, `OddHarmonicRingData` (`GaloisDescent.lean:889-910`). That structure is actually built for M = 1, 2, 3, 4, 6 and 5 (`ConcreteRings.lean:477, 496, 531, 584, 655, 762`), so neither side of the iff is vacuous. `IsRationalInRing` (`GaloisDescent.lean:516-517`) is a meaningful definition.
  - **ConcreteRings.** The N = 8 and N = 12 strict-descent results and the N = 10 obstruction are obtained through the general iff (`ConcreteRings.lean:1010, 1082, 1123`). The couplings come from `oddRingPoly` (`:443-445`), not from hand-entered values.
  - **AquariusA2.** `a2_repaired_continuity_at_u1` (`AquariusA2.lean:240-379`) is a genuine Archimedean argument by contradiction, using k = 4·y.den.
  - **TaylorJet7A12.** `a12a_ode_fixed_point_7jet` (`TaylorJet7A12.lean:1063`) has no hypotheses. The derivation theorems assume only `ParamsConst` (`:1287`). The `QSeries` instance discharges that assumption concretely (`:3064, 3098-3102`).

## Criterion 2: Mathematical exactness and honesty about scope

I recomputed these by hand. All are consistent:
- **Schur diagonal.** The formula S₀ = (2M²+6M+1)/(3(M+1)) gives:
  - 3/2, 7/3, 37/12, 19/5, 9/2 and 109/21 for M = 1, 2, 3, 4, 5, 6
  - matching `ConcreteRings.lean:947, 959, 975, 997, 1066, 1116`
- **Off-diagonal entries.** (2 − 2cos(2πk/M))·S̃ₖ = −8M² gives:
  - −288 / −96 / −72 for N = 12
  - −64 / −32 for N = 8
  - −100 − 20√5 for N = 10 (checked numerically against csc² 18° = 6 + 2√5)
- **21·S₁₂ eigenvalues.** These are 39, 99, 135 and 147, which equal 21 × (2m+1)(13−2m)/7 (`ConcreteRings.lean:1085-1098`).
- **Riesz envelope.** The bounds 49/242 and 10082/49729 equal 2/(22/7)² and 2/(223/71)².
- **Symbol envelope.** The difference works out to (2M² + M − 4m(M−m)) / (2M²(M+1)), which lies in [1/(2M), 1/M). This matches `SteklovEnvelope.lean:552-554`.
- **Defect-ratio lower bound.** It requires (1 + t/3)(1 − t/3 + 2t²/45) ≤ 1. That holds for t ≤ 4.5, so it covers the stated range t < 3.
- **Odd-Basel bracket.** The upper bound (22/7)²/8 = 1.23469 is above π²/8 = 1.23370. The tail of the series is about 1/(4K), so the asymptotic bracket needs K > 426; the theorem uses K ≥ 450, which is sufficient.
- **A12 numbers.** F = 3·5 + (−2)·11 = −7 and dk4 = 19 − 7 = 12. These agree across `verify_strike0.py:802-806`, `test_strike0_r5.py:192` and `TaylorJet7A12.lean:3076`.
- **Scope statements are honest.** The algebraic theorem versus its analytic specialization is separated at `README.md:19` and `STRIKE0_RECEIPT.md:19`. The rational π bounds are stated as rational at `README.md:20` and `SteklovEnvelope.lean:465`. The differential-integral ring is formal, with no claim about ODE convergence (`TaylorJet7A12.lean:213-239`). Novelty is classed N1 throughout (`STRIKE0_RECEIPT.md:14`).

## Criterion 3: Python verifier and negative controls

- **Exact arithmetic.** Only `Fraction` and `int` are used. There is no float or complex literal and no `math` import.
  - `require` (`verify_strike0.py:43-47`) and `check` (`test_strike0_r5.py:23-25`) raise real exceptions instead of using `assert`, so they still work under `-O`.
  - The verifier's AST self-audit is at `verify_strike0.py:930-943`.
- **The 10 negative controls** (`verify_strike0.py:836-923`). Each one runs real verifier functions on valid inputs, and `expect_fail` requires the exact error code (`:823-833`). I checked that each perturbation reaches its named check rather than failing earlier:
  - **Control 2:** the zero-mean perturbation leaves the sum unchanged but changes the m = 1 eigenvalue by (ζ − ζ⁻¹)/100.
  - **Control 9:** with k3 ≠ 0, the first difference appears in dp[5]. dq stays zero through order 5, and the cubic energy term is pushed past α⁷.
  - **Control 10:** it gets past the dp[5] check and then fails at dq[6]′.
- **Error-code and count consistency.** The control names and error codes match `STRIKE0_RECEIPT.md:104-113`. The banned-token list has 18 patterns (`verify_strike0.py:1014-1033`), as the receipt states.
- **Test suite.** `test_strike0_r5.py` covers:
  - all the refusal guards
  - the M = 1 and N = 2 boundaries
  - exact equality at the Steklov, sine-squared, π, symbol and Basel endpoints
  - every branch of `audit_live_lean`, using a mock runner (`:302-403`)

## Criterion 4: Release hygiene and licensing

- MIT `LICENSE` is complete. `ATTRIBUTION.md:18-29` gives the upstream repo, commit, DOIs, license split and clean-room policy. I could not check the URLs or DOIs from here.
- There are no home-directory paths and no vendor or model names. My search for those patterns found only bundle-internal strings.
- Internal tracking IDs are present; see defect 1.

---

## Defects

**Medium**
1. **Internal workflow and tracking identifiers in the shipped files.**
   - Tracking tags appear in Lean docstrings:
     - "Closes H1" at `GaloisDescent.lean:969`
     - "Closes H3" at `SteklovEnvelope.lean:896, 1004`
     - "H2 Closure" / "Closes H2" at `TaylorJet7A12.lean:563, 1269, 2369`
     - "M1/M2" at `ConcreteRings.lean:440, 850, 937`
   - Filenames use workflow names: `STRIKE0_RECEIPT.md`, `verify_strike0.py`, `test_strike0_r5.py`.
   - The receipt cites a mutation tool and its `--max-mutants 0` option (`STRIKE0_RECEIPT.md:8, 86-89`), but that tool is not in the bundle, so the claim can't be reproduced from it.

**Low**
1. **`schur_block_solve` is called a "solver"** (`README.md:9`, `PolyIdentity.lean:1180-1199`). Since A_OO = M(M+1)·I, the lemma only checks scaling by a scalar identity with X = A_OE. That is true but trivial.
2. **"EXACT UNIQUE FIXED POINT"** is claimed in the docstring at `TaylorJet7A12.lean:1061`. The theorem at `:1063-1064` proves only that it is a fixed point, not that it is unique.
3. **Step count is inconsistent.** Docstrings say "8-step" (`TaylorJet7A12.lean:11, 1061`), but the code is `iterN 7` (`:561`) and the README and receipt say "7-step".
4. **Untested N is implied.** The receipt says the identities are verified "for N ≤ 24" (`STRIKE0_RECEIPT.md:19`), but N = 22 is not in the tested list (`verify_strike0.py:359`).
5. **Gaps in the banned-token scanner.**
   - `#eval` is not in the list.
   - `\bClassical\.` (`verify_strike0.py:1029`) does not catch `open Classical`.
   - `import\s+Lean` does not catch `Std` or `Lake` imports.

   The live `#print axioms` check would still catch any actual use of `Classical.choice`.
6. **The test file does not check itself for floats.** Its docstring says "0 float", but its self-check only looks for `assert` (`test_strike0_r5.py:3` vs `:406-413`).
7. **Leftover scratch comments.** "Wait:" appears at `AquariusA2.lean:288` and `TaylorJet7A12.lean:1586`.
8. **Attribution gaps.**
   - There is no link to the CC BY 4.0 license text, which CC BY requires (`ATTRIBUTION.md:22-25`).
   - Theorem A17 has no `paper.tex` line locator (`:41`).
   - The classical prior art (Niven, Cauchy, Euler) has no bibliographic references (`:7-10`).
9. **Partly circular Python sine-squared check.** `verify_sinsq_bracket` and `verify_steklov_defect_ratio` are tested against a 10-term truncated series (`verify_strike0.py:509-513`), not against an independent bound on sin².

**PUBLIC_RELEASE_READY: NO**
