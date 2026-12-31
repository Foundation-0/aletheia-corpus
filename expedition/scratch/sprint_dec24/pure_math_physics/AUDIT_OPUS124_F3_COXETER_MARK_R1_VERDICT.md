VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 5 | P2: 10

# Referee report: Signed 𝔽₃ Coxeter marks, connecting ranks and nine-node grids

**Scope of this review.** I had read and search access only, so nothing was executed. I read all nine files and checked the proofs and code paths by hand. I did not:
- recompute the SHA-256 digests
- replay the engines, the mutants or the `-O` run
- independently confirm the timings
- retrieve the cited papers; citation comments are from memory

**Summary.** I found no unsound theorem or broken proof. The primary engine is a real computation. The main problem is the oracle: for the headline identity `E = D[::-1]` it cannot disagree with the theorem, because the reversal is built into its code. Two harness gaps also need fixing: timeout reaping and mutation coverage.

---

## P1 findings

### P1-1. The oracle's sign-reversal check is a tautology
`independent_oracle.py:167-173`, `:192-193`

- **`connecting` field.** `forward[0]` pairs with `by_sign[2]` and `forward[1]` with `by_sign[1]`. `reverse[0]` pairs with `by_sign[1]` and `reverse[1]` with `by_sign[2]`.
  - Since `form(v,w) = -form(w,v)`, `reverse[1]` equals `forward[0]` and `reverse[0]` equals `forward[1]` as nonvanishing tests.
  - Line 173 is therefore `e = [d[1], d[0]]` for every input. No dual module or dual boundary is ever built.
- **`branch_rows` field.** Line 193 types the conclusion directly: `e = [int(defect != 0 and sign == -s) ...]`. The eigenvectors (`trace`, lines 183-185) are also typed and never checked against the permutation.
- **Consequence.** The duality is tested by one engine only: the primary, through `dual_matrix` and `both_boundaries` (`verify_f3_coxeter_mark.py:178-224`). The oracle's branch mutant (`mutate_f3_coxeter_mark.py:103-104`) only edits the typed conclusion.

**Fix.** Build `F⁻¹` on `W`. Enumerate functionals `λ` on `U` with `λ∘F⁻¹ = σλ`, and evaluate `t ↦ λ((F⁻² − 1)(0,t))` on `T^σ`. Convert to ordinary sign by computing the eigenvalue of the `ω`-dual vector, not by writing `3 - s` or `-s`. Verify that each `trace` is an eigenvector.

### P1-2. Typed constants are presented as derivations
- **Cube roots of 2** (`independent_oracle.py:465-467`). `mod4 = [0] + [odd residues]` and `mod9 = [0] + [1, -1]` are typed cube sets that cannot contain 2. No cube is computed. `.count(2)` also counts distinct cube values, not roots, so it matches the documented field only because the answer is 0.
- **Transvection order** (`independent_oracle.py:246`). `len({i * 1 % 3 for i in range(3)})` is the constant 3. No transvection is iterated.
- **Rooted cover versus constant control** (`verify_f3_coxeter_mark.py:505-507`, `independent_oracle.py:459-467`). Both engines select `fixed[1]` and `fixed[0]` by index. Neither derives the translation `i ↦ i+1` from `x³ = t` under `w ↦ ζw`.

**Fix.**
- Count roots by a different exact method, such as Hensel lifting from residues mod 2 and mod 3.
- Iterate `u ↦ u + ω(u,x)x` until it returns to the identity.
- Represent sheets as exponents `(i, w-degree)`, apply the deck substitution, and derive the affine map for `x³=t` and `x³=2`.

### P1-3. Three other oracle fields evaluate the result under test
- **`cycles`** (`independent_oracle.py:99-107`) returns `len(parts)` or `len(parts) - 2`, plus the even-cycle count. That is the manuscript's formula. It is a valid comparison with the primary, but not a second derivation.
- **`cohomology`** (`:82-96`) tests that 2 is invertible mod 3, then writes the dimensions from `n mod 3`. Only the Coxeter relators at lines 72-79 are computed on permutations. The cocycle dimension is assembled from the theorem.
- **Margin equivariance count** (`:329`) is `count * group_order`. The `copies * ...` weights at lines 316-328 also assume equivariance. Only the primary (`verify_f3_coxeter_mark.py:411-414`) tests it.

README line 23 partly discloses this as "structural formulas". README line 18 ("two independent derivations") and MANUSCRIPT line 284 claim more.

**Fix.** Use distinct computations:
- For cycles, count solutions of `gv − v ∈ k1` by transfer along cycles.
- For cohomology, compute `H¹` by restricting to a Sylow 3-subgroup and taking stable classes, or by a bar-resolution calculation for small `n`.
- For margins, check equivariance on the generators of `J`.

Otherwise, relabel these fields "formula-versus-computation checks" and drop the independence claim for them.

### P1-4. Timeout reaping is demonstrated but not used by the real runners
`mutate_f3_coxeter_mark.py:82-83`, `verify_bundle.py:127-129`

- The control at `mutate_f3_coxeter_mark.py:225-269` is sound. It uses a pipe handshake, `start_new_session`, `os.killpg`, a subreaper, `waitpid`, and a PID-death check on both processes.
- Every production call uses plain `subprocess.run(..., timeout=…)`, which kills only the direct child.
- If the 60 s limit in `verify_bundle.py` fires on the mutation suite, its running verifier is orphaned and loses its own 30 s limit. If it fires during the sleeper control, both 90 s sleepers survive in their own session.

**Fix.** Write one `run_group()` helper with a new session, `killpg` on timeout and reaping. Use it in both files, and make the sleeper control call that same helper. The outer runner also needs to reach nested sessions, for example by acting as subreaper and killing remaining descendants.

### P1-5. Mutation coverage omits headline fields, and some mutants test only bookkeeping
`mutate_f3_coxeter_mark.py:93-121`

- **No mutant evaluates `connecting`, `translation` or `inertia`.** The exhaustive `3⁸` histogram, the `x³=t` control and the central-minus calculation are therefore untested by mutation.
- **`grid_groups` (`:118-120`).** Both edits corrupt the stabilizer count and trip an orbit–stabilizer identity. Nothing mutates the coupled quotient-graph construction, the side-exchange condition or the "orbit ≤ 3" guard.
- **Primary `geometry` (`:114-115`).** Changing `parity_images[parity]` to `parity_images[0]` merges two dictionary buckets. No mathematical rule changes.
- **Oracle `cycles` and `branch_rows` mutants** edit typed formulas (see P1-1 and P1-3).

The other pairs do break real rules: the braid order, the quotient by the diagonal, the transvection identity and the sign of `−d`.

**Fix.** Add paired mutants for:
- the `F⁻ᵗ` dual
- the boundary subtraction
- central `−1` changed to `+1`
- the deck translation
- `iso[a[i][j]] != b[iso[i]][iso[j]]`
- the `g² ∈ H` test

Replace the parity-bucket mutant.

---

## P2 findings

1. **Lost divisibility hypotheses** (`MANUSCRIPT.md:90`, `:113`).
   - Line 90 says `(1,1,j−2)` has a one-dimensional fixed space and `(1,j−1)` has none. That needs `3 ∣ j`. For `j=4` the dimensions on `M₄=A₄` are 2 and 1.
   - Line 113 gives "two mark lines", which needs `3 ∣ d` and `3 ∣ s`. The model at line 100 restates neither.
   - *Fix:* add both hypotheses where they are used.

2. **Overclaim in the introduction** (`MANUSCRIPT.md:3`). It says the second theorem "determines the size of a smallest orbit". Theorem 2 only bounds it by three. *Fix:* "bounds the size of a smallest orbit by three".

3. **`translation` field does not match its description** (`MANUSCRIPT.md:305`, `verify_f3_coxeter_mark.py:363-364`, `independent_oracle.py:262-265`).
   - The text describes maps from translations to a four-space. For `s=6` and `dim U=4` that space has dimension 20·4 = 80.
   - Both engines use a 20-dimensional space, which is the translation module itself. Both answers are 0, so the certificate cannot show the difference.
   - *Fix:* build the 80-dimensional space, or redescribe the field as central-minus-fixed translations.

4. **Inputs listed as geometric outputs** (`MANUSCRIPT.md:308`, `verify_f3_coxeter_mark.py:463-466`, `independent_oracle.py:454`).
   - The nine nodes and nine planes are generated as `3×3` products. The code checks that these points are singular, not that the lists are complete.
   - Completeness comes from the proof at lines 206-218. *Fix:* say so in the table.

5. **Notation and rendering** (`MANUSCRIPT.md:59`, `:71-75`, `:268-278`).
   - `\Sha` is not a standard MathJax or KaTeX macro and will probably fail to render. Define it or use `Ш`.
   - Replace `D[::-1]` with `(D_-, D_+)`.
   - `Δ_C` refers to the module `V`; rename it `Δ_V`.

6. **Loose tamper diagnostics and uninformative crash counters** (`mutate_f3_coxeter_mark.py:177`, `:192-193`, `:209`, `:280-293`).
   - The float, NaN and truncated variants accept any `REJECTED …` message, including an unrelated `OSError`. Pin the exact diagnostic for each engine.
   - `crash_as_kill` covers only the four staged programs, not the 16 mutants or the certificate stage.
   - `semantic_crashes` can never be reported as nonzero, because line 193 aborts first.
   - The gate itself fails closed. *Fix:* collect all outcomes, then assert, and run the wrong scorer on the certificate stage too.

7. **Exactness lint can be bypassed** (`verify_bundle.py:97-109`).
   - It misses attribute calls such as `math.pow`, `math.sqrt` and `operator.truediv`, as well as aliased builtins.
   - The present code is clean on inspection: no float literals, `/`, `**` or `pow`, and only integer-valued `math` functions.
   - `seal_bundle` would also accept an empty `PAIRS`, since `0 == 2*0` at line 174.
   - *Fix:* allow-list the `math` names and require a minimum mutant count.

8. **Missing context in the arithmetic sections.**
   - `MANUSCRIPT.md:98`: "a chosen third" is undefined. Say "a point `Q` with `3Q = P`".
   - `:133-135`: "the same absence of a quotient" refers to a conclusion never stated. Add "Hence `𝒢` has no quotient of order three."
   - `:256-264`: say which claim `x³=t` refutes, namely that a geometrically defined sheet always descends étale over the trait.
   - `:268`, `:278`: say that `T₀` is the Néron–Severi torus when universal torsors are discussed.

9. **Citations and reproducibility notes** (`MANUSCRIPT.md:250-252`, `:276`; `README.md:9`, `:30`).
   - The Colliot-Thélène–Salberger title and DOI match my recollection. I recall the Shepherd-Barron paper's title as *The Hasse principle for 9-nodal cubic threefolds*; give the full title.
   - Pinpoint the Milne theorem. I believe it is I.4.20; please confirm.
   - The README should state Python ≥ 3.10 (`zip(strict=True)`), the approximate runtime, and the 30 s and 60 s limits.
   - It should also say that replay timings are wall-clock with three modes running concurrently (`verify_bundle.py:162-163`).

10. **Boundary cases not certified** (`verify_f3_coxeter_mark.py:261-263`, `:512`).
    - Theorem 1 covers `j=3`, but the replay starts at `j=4`. My hand check agrees with the theorem: `M₃` is the sign line and `H¹` is one-dimensional.
    - `V` is fixed at `(1,11)`, so `Δ_C = 0` in all 20 branch rows. The values `2, 0, −2` at `MANUSCRIPT.md:88` are never evaluated as `Δ_C`.
    - *Fix:* add `j=3` and vary the `V` type.

---

## Axis 1: mathematical soundness

| Item | Result |
|---|---|
| Coset enumeration, involutive lifts, `H²(S_j,k)=0` | Correct, including `j=3` |
| `H¹(S_j,M_j)`: mark line for `3∣j`, zero otherwise | Correct; `H¹(S_j,A_j)=k/jk`, and the passage to the quotient is justified |
| Cycle dimensions `(o+h−2,h)`, and `(o+h,h)` when all lengths are divisible by 3 | Correct; `(3,3)` gives `(2,0)` |
| `E=(D_-,D_+)` | Correct; the sign comes from `U* ≅ (U,−F)`, and Jordan blocks cause no difficulty |
| Local model, `Δ_C`, `Δ_T`, transverse dimensions | Consistent with the stated assumptions |
| `t_{x+y}t_{x−y}=t_x²t_y²` and perfectness | Correct for `dim U ≥ 4`; `2τ=4τ` and `3τ=0` give `τ=0` |
| Coupled row/column orbit proof | Correct; it uses quotient graphs and never assumes `H=A×B` |
| Transitive `K` implies transitive `H` | Correct; the number of `H`-orbits divides both 2 and 9 |
| Subgroup table | The 21 certificate rows sum to the 8 table rows, 112 subgroups in total |
| Signed lift and its equivariance | Correct in all three cases, with agreement on overlaps |
| Nine-node normal form | Correct; the length 24, `r ≥ 2` and `A+B≠0` steps all hold |
| `x³=t` inertia example | Correct; inertia cycles all three sheets, while `x³=2` is inertia-fixed but not rational |
| Torus duality | Correctly restricted to torsors over ℚ; it does not claim rational points on the surface |

## Axis 2: arithmetic and independence

- Arithmetic is exact `int`/`Fraction`, and `parse_float` and `parse_constant` both reject.
- The engines share no code.
- **Substantively distinct in both engines:** `grid_groups`, the symplectic direction, pair and group-order counts, and the margin matrices.
- **Not independent in the oracle:** `connecting` (its `E` entries), `branch_rows`, `inertia`, the transvection order, `cycles`, `cohomology` and the equivariance count (P1-1 to P1-3).

## Axis 3: harness

- **Confirmed by reading:**
  - component-by-component `lstat` walks in all four entry points
  - the `TMPDIR`/`TEMP`/`TMP` guard
  - `-O` and `-W error` flags passed to child processes
  - a ban on `assert`
  - CRLF and digest-mismatch controls
  - a working wrong-scorer self-check
- **Gaps:** P1-4, P1-5, P2-6 and P2-7.
- **Timings:** the receipt values are plausible and measured with `perf_counter_ns`. `--check` validates them only as positive integers, which is reasonable and disclosed.

## Axis 4: hygiene

- A search found no host paths, user names or internal identifiers, and no carriage returns.
- The certificate digest in the receipt matches its manifest line. File counts and control counts agree across files.

## Conditions for a clean PASS

1. Give the oracle a real dual-boundary computation (P1-1).
2. Replace the typed constants (P1-2).
3. Recompute or relabel the formula-based fields (P1-3).
4. Route every subprocess through the group-killing runner (P1-4).
5. Extend the mutants to the uncovered fields (P1-5).
6. Reseal the bundle.

The theorems can stand as stated once the P2-1 hypotheses are added.
