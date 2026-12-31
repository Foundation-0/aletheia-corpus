VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:4

The theorem and its scope claims hold up. The one P1 is a gap in the AST scanner's coverage, not an error in the mathematics or in either shipped engine.

## Method and execution limits

**I ran no code.** This session has only read and search tools, so these are not confirmed by execution:
- the exit status of `verify_bundle.py --check`, and the SHA-256 digests
- the PSD ranks of the 15 matrices and of the contrast remainder
- the slacks of the 455 non-witness models
- the other seven witness contractions
- runtime behaviour on a `0444/0555` tree

Mutant, tamper and crash results come from tracing the control flow.

**Files read in full:** all nine, including all 1,020 lines of `CERTIFICATES.json`. Nothing outside the snapshot was opened, and nothing was modified.

**Re-derived by hand, exactly:**

| Check | Result |
| --- | --- |
| Orbit mass Σ 1/\|Aut\| over the 456 rows | Automorphism counts are 1 (×399), 3 (×47), 5 (×4), 7 (×1), 9 (×4), 21 (×1). The sum is 2,097,152/5,040. |
| Diamond mass Σ c_M/\|Aut\| | 3508 + 362/3 + 8 + 32/9 + 2/3 = 18,350,080/5,040, which matches the expected 35·16/64 = 8.75 diamonds per labelled word |
| Tight models | 10, equal to the necklace count (1/14)(2⁷ + 6·2) for locally transitive 7-tournaments. All have c_M = 0. |
| Witness `34961` arcs and diamonds | Exactly the four stated sets, found by scanning every in- and out-neighbourhood |
| Witness one-root contraction | All 70 root/partition pairs sum to 288,792,044,455. Multiplying by 72 gives 20,793,027,200,760, matching `MANUSCRIPT.md:126`. |
| Witness totals | The eight table entries sum to A_M = 261,815,510,048,760, giving r_M = 1,532,959,356,879,360 |
| Ratio | 35·r_M/(4·64·5040·D) = 66534694309/829440000000 exactly. The common factor is 806,400 and the excess over 2/25 is 179494309/829440000000. |
| Sole minimizer | No other recorded row reaches r/c ≤ r_M/4. The runner-up is `99329`. |
| Null direction of Z^(1,0) | The circular-limit flag vector annihilates rows 0 and 1 exactly |
| Target `99328` | Explicitly isomorphic to the pivot construction |
| Circular words | The 14 listed integers are closed under complement and form one twisted-rotation orbit |

## Findings

### P0
None.

### P1

**P1-1. The AST scanner does not catch dynamic evaluation and misses many inexact `math` functions.**
- **Location:** `mutate_flag_diamond.py:22-26`, `:59-86`, `:89-107`
- **Dynamic evaluation:** `scan()` works from a denylist that omits `eval`, `exec`, `compile`, `getattr`, `__import__`, `globals` and `__builtins__`. By trace, `eval("1/2")` and `__import__("decimal")` are both accepted.
- **Inexact `math` attributes:** plain `import math` is allowed (`:17-20`, `:80`). `MATH_IMPORTS` applies only to `from math import …` (`:85-86`). So `math.log2(8)`, `math.pi`, `math.tan(1)` and `math.hypot(1,2)` pass.
- **Float parsing:** `json.loads("0.5")` also passes.
- **Controls:** none of the 20 scanner controls tests any of these cases.
- **Impact:** this affects assurance only. Neither engine uses any of these constructs. The only `exec`/`compile` calls are the harness loaders at `mutate_flag_diamond.py:112` and `verify_bundle.py:81`.
- **Fix:**
  - Ban the dynamic names, with an exemption for those two loader sites.
  - Allowlist `math.<attr>` the same way as `from math import`.
  - Add negative controls for each case.

### P2

**P2-1. The "missing witness declaration" pair dies on a tautological check, so 30 of 32 mutants die on live mathematics.**
- **Location:** `verify_flag_diamond.py:379` (literal at `:371`), `independent_oracle.py:415` (literal at `:409`), `mutate_flag_diamond.py:147-149`
- **Problem:** `WITNESSES == [witness_word]` compares two hard-coded literals. The real test is the exhaustive census at `verify_flag_diamond.py:406` and `independent_oracle.py:441`, which this mutant never reaches.
- **Fix:** delete the literal comparison and expect `minimizer census` / `full minimizer enumeration`.

**P2-2. Certificate tampers do not check why they were rejected.**
- **Location:** `mutate_flag_diamond.py:219-228`, especially `:225`
- **Problem:** any status 2 with a non-empty string counts as a kill. The semantic mutants, by contrast, require an exact reason at `:188`. Ten of the 13 tampers are also re-serialized, with no unmodified round-trip control.
- **Current state:** by trace, all 13 do reach their intended guards in both engines. The harness would not notice if that changed.
- **Fix:** store an expected reason per engine, and add a control that re-serializes the clean certificate.

**P2-3. The zero-pivot PSD branch has no negative control.**
- **Location:** `verify_flag_diamond.py:136-138`, `independent_oracle.py:133-136`
- **Problem:** ten of the 15 matrices and the contrast remainder are rank-deficient, so rejecting a zero pivot with a nonzero cross term matters for soundness. No mutant or tamper reaches that rejection.
- **Fix:** add a symmetric tamper that produces a zero pivot with a live cross term.

**P2-4. The prior-work claims cannot be checked from the bundle.**
- **Location:** `MANUSCRIPT.md:195`, `README.md:5`
- **Problem:** the *Tournament Flag Algebra Certificates* study is named without an author, date, link or hash. The text says it established the 1/125 coefficient and that all fifteen matrices are retained from it.
- **Impact:** the present inequality does not depend on this. The engines re-check the 1/125 baseline themselves.
- **Fix:** add a citation and, ideally, the earlier certificate's hash.

## Confirmed strengths

**Mathematics**
- **Averaging identity:** C(n−4,3)/(C(n,7)·C(7,4)) = 1/C(n,4) is correct, so E[c_M]/35 = d_◇(T).
- **Contrast term:** 4(p³+(1−p)³)−1 = 12(p−½)² is correct, and its square gives 144(p−½)⁴ with the stated 1/(1000n) weight.
- **Error terms:** the bounds 12/N, 72/N and 2Kk²/(n−t) all follow from the mixture argument. The O(1/n) error is uniform in T.
- **PSD logic:** the completing-the-square proof covers negative and zero pivots correctly. The certified set is 15 flag matrices plus the remainder 1000Z − Dwwᵀ, which makes 16 checks.
- **Sharpness:** the circular construction gives 14/128 = 7/64.
- **Scope:** `MANUSCRIPT.md:13` and `:197` limit maximality to the pointwise comparison for these fixed matrices. They disclaim global optimality and finite-n uniqueness.

**Independence and exactness**
- The two engines share no code and do not import each other.

| Task | `verify_flag_diamond.py` | `independent_oracle.py` |
| --- | --- | --- |
| PSD certification | Rational LDL | Fraction-free Bareiss with remainder checks |
| Relabelling | Signed bit tables | Adjacent-swap walk |
| Diamond test | Outdegree sequences | Direct cyclic-triangle test |

- Both PSD methods eliminate in the same pivot order, so they are distinct implementations of related algebra. The manuscript describes them accurately.
- The oracle's swap check on zero and every basis word fully proves each swap, because the action is affine over GF(2).
- I found no floats, true division or approximations in either engine. The JSON parsers reject non-integer tokens, and booleans are rejected as matrix entries.

**Controls**
- All 32 mutation sites are unique, and each traces to its declared reason. They run in `pure=True` mode, so no stored row or digest causes a kill.
- All 12 crash injections land in guarded code that actually executes. The guards catch only their own exception type, so by trace `crash_as_kill` is 0.

**Packaging**
- All four entrypoints check every path component with `os.lstat`. The only root `.resolve()` comes after that check (`verify_bundle.py:32-42`).
- Carriage returns are rejected in every bundle file, including the manifest, and none are present.
- The `TMPDIR` guard checks both lexical and resolved paths. It exists only in `verify_bundle.py`, but no script creates temporary files.
- `--check` contains no write path, which is consistent with read-only use.
- Every entrypoint checks for Python 3.10+ and POSIX.
- The public prose contains no host paths or internal tags.
