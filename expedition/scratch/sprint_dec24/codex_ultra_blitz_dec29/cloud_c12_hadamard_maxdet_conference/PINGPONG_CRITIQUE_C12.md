# PINGPONG_CRITIQUE_C12.md

Adversarial critique and prior-art check for the CLOUD C12 report
(`CLOUD_C12_REPORT.md`): candidate nonexistence of the Butson Hadamard
matrix BH(19,15) and a strictly improved maximal-determinant upper bound
at order 65. All verification statements below were re-executed locally in
this workspace on 29 December 2026; nothing is taken on trust from the
report.

## 1. Local independent re-verification (executed here)

| Check | Command | Result |
|---|---|---|
| Python verifier, isolated | `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_c12.py` | RC=0, output byte-identical to the recorded certificate |
| Python verifier, optimized | `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_c12.py` | RC=0, byte-identical |
| Python verifier, warnings-as-errors | `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_c12.py` | RC=0, byte-identical |
| Bytecode hygiene | `ls __pycache__` | absent in all three runs |
| C++20 NTT cross-check (LP(115)) | `g++ -O2 -std=c++20` + run | `mod 47 words 3850 profiles 3850 complementary 0`, matches recorded output exactly |
| BH(10,5) positive control | `entry(i,j)` regenerated rows vs the ten printed exponent rows | exact match |
| Lean 4.37.1 build + leanchecker | `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh C12'` | see Section 5 |

Local interpreter was Python 3.14.8 (report used 3.12); all results
reproduced identically, so no version-sensitive behavior was observed.

Premise audit of the verifier itself:

- Zero skipped cases: every enumeration branch ends in a `check(...)` that
  raises `ValueError` on failure; there are no `assert` statements, so the
  `-O` run cannot silently drop checks (confirmed by identical output
  under `-I -O -B`).
- Zero floating point: the entire script uses `int` arithmetic only
  (`isqrt`, `divmod`, `prod`); the order-65 radical is bracketed with
  integer square roots at scale `D = 10^50`, and the Lean `rounding`
  theorem re-checks the same inequality with exact `Nat` arithmetic.
- Mutation coverage actually executed: 400/400 fifth-root replacements on
  the BH(10,5) control rejected, 100/100 sign flips on the order-65
  construction rejected, LP(115) profile set reproduced at 3850 words with
  0 complementary matches, in both the Python and the independent C++20
  NTT implementations.

## 2. Prior art check: BH(19,15)

- **Aalto Butson tables** (wiki, "Matrices up to monomial equivalence"):
  BH(19,15) is marked **U** (existence undecided). The same table marks
  BH(15,12) and BH(17,12) as U. The report's claim of nonexistence would
  resolve a table-open case, not contradict a published result.
- **Lampio, Östergård, Szöllősi, "Orderly generation of Butson Hadamard
  matrices" (arXiv:1707.02287)**: exhaustive orderly-generation
  classification for small parameters. Their resolved nonexistence results
  cover cases such as BH(8,15), BH(11,q) for q in {10,12,14,15}, BH(13,10);
  BH(19,15) (np = 285) lies outside their classified range. No published
  nonexistence proof for BH(19,15) was found.
- **Egan, Flannery, Ó Catháin, "Classifying cocyclic Butson Hadamard
  matrices" (arXiv:1502.02717)**: classification of *cocyclic* Butson
  matrices for odd primes p with np <= 100. BH(19,15) has np = 285 and is
  additionally not restricted to the cocyclic class, so it is outside this
  classification entirely.
- **Butson's original tables (1960s)**: predate all modern computational
  classifications; BH(19,15) was left open.

Conclusion: no prior published resolution of BH(19,15) was located, so the
nonexistence claim is a plausible N1 candidate. The report itself
correctly refuses to certify global priority, and this critique agrees
with that refusal (see Section 4).

## 3. Prior art check: order-65 maximal determinant

- Classical baseline: Barba bound `16^32 * sqrt(129)` in units of
  `2^64` (g-units), with `148 * 16^31` achieved (Orrick's tables,
  archived Indiana maxdet site). The report's new upper bound
  `3827929643007201715298525311575818292460` (g-units) is strictly below
  the Barba ceiling `3864864746871976787784893100070865923179` and
  strictly above the achieved lower bound
  `3147611894018680787036215118743855955968`. All three inequalities were
  re-verified locally in exact integer arithmetic.
- **Concurrent prior art flagged**: pull request #975 in
  `daniel-munro/leaps-in-bounds` ("Improve 12 maximal determinant upper
  bounds using the two Gram matrices", merged 28 December 2026) applies
  the *same* two-Gram-matrix idea to order 65 and eleven other orders
  (69, 73, 77, 81, 89, 93, 97, 101, 105, 109, 117), with Lean-checked
  proofs. The report's source audit is dated 29 December 2026 but does not
  cite this PR. The exact order-65 figure in that PR could not be
  independently confirmed from available sources (a synthesized search
  summary quoted a number that reduces exactly to the
  divisibility-rounded Barba bound, i.e. no improvement, which suggests
  the summary conflated values). **Action required before any N1 claim on
  the maxdet bound: fetch PR #975's actual order-65 theorem statement and
  compare numerically against `3827929643007201715298525311575818292460`.**
  The report's bound is stronger than Barba by about 0.96% in g-units;
  whether it is stronger than PR #975 is unverified.

## 4. Adversarial critique of the proof structure

1. **The Lean formalization does not cover the reduction.** The Lean module
   proves only the terminal obstructions: the F_5 point-count identity
   (`point`), the two pigeonhole contradictions (`noTen`, `noEleven`), the
   BH(10,5) witness (`witness`), and the determinant rounding inequality
   (`rounding`). The entire reduction — projection to cube roots, the
   `N_rt = v_t + u_r` count decomposition, the Gram determinant
   valuations at 107 and 2, the histogram/domain enumeration
   (`domain`, `profiles`, `cores`), and the F_5 sparse-elimination rank
   computation (`lift`) — exists only as Python code plus prose. The
   report states this plainly ("The reduction to those obstructions is not
   formalized in Lean"; "Complete end-to-end Lean formalization:
   Incomplete"). The nonexistence claim therefore rests on the correctness
   of ~150 lines of dense, uncommented Python, not on a machine-checked
   proof.
2. **The Python `check(...)` calls are self-consistency checks, not
   independent verification.** Several assert the exact values the report
   claims (e.g. `check(P=={((0,5,6),(3,2,3)):2,...})`,
   `check(cnt==({24:8,4:6,16:2} if m==11 else {12:4,38:1}))`). They confirm
   the code reproduces the report's numbers; they cannot detect a shared
   misreading of the mathematics in both prose and code. The second
   implementation cited in the report (full-system F_5 ranks 337/345/357/
   323/349 with multiplicities 8/2/6/1/4) is described only in a table;
   its source code is not included in the report, so it could not be
   re-run here. Only the C++20 NTT check (LP(115), a side result) was
   fully reproduced from included source.
3. **Mutation testing targets the validators, not the enumeration.** The
   400 fifth-root and 100 sign-flip mutations attack the BH(10,5)
   validity predicate and the order-65 determinant value. No mutation
   testing is applied to the nonexistence enumeration itself (e.g.
   perturbing the `113+15*r` trace identity, the distance-6 compatibility
   condition, or the `[13,3,3]`/`[3,8,8]` color-count split). A subtle
   off-by-one in those constants would invalidate the proof while all
   current mutations still pass.
4. **The order-65 upper bound's case analysis is prose plus isolated
   inequalities.** The Python checks verify the final numeric
   inequalities for each minimum-degree case (d = 1, 2, 3, >= 4), but the
   graph-theoretic steps (antichain argument at d = 3, the K_{4,4}
   forcing at d >= 4, the projector rank bound) are not machine-checked in
   either Python or Lean. The Lean `rounding` theorem covers only the
   final spectral-product rounding step.
5. **Honesty tags are appropriate and should be kept.** The report labels
   both headline results "N1 candidate", marks global priority
   unconfirmed, and lists what was not done. Any downstream use (including
   the math0 PR) must preserve these caveats verbatim.

## 5. Lean 4.37.1 verification receipt (executed locally)

Command (run under the host resource guard, lean pool, 10 GiB minimum
headroom, 900 s timeout):

```
python3 -I -B host_resource_guard.py --exec --pool lean --min-mem-gib 10 \
  --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh C12'
```

Result: **exit code 0**. `lake build` completed successfully (5 jobs) on
Lean 4.37.1 (commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release),
and `leanchecker --fresh C12` re-checked the module from scratch with exit
0 (leanchecker is silent on success). The build printed:

```
C12.lean:98:0: 'rounding' does not depend on any axioms
C12.lean:99:0: 'noTen' does not depend on any axioms
C12.lean:100:0: 'noEleven' does not depend on any axioms
C12.lean:101:0: 'witness' does not depend on any axioms
```

Static audit of the module: exactly one import (`import Init`); grep for
`sorry|admit|axiom|native_decide|unsafe` matches only the four
`#print axioms` dependency-check commands themselves, i.e. zero
`sorry`/`admit`/`axiom` declarations, zero `native_decide`, zero
`unsafe`. Two operational notes from the local run: (a) an earlier
`leanchecker --version` invocation hangs waiting on stdin and held
10.8 GiB RSS until killed, briefly starving the guard's memory check;
(b) the lean pool is single-slot and shared with other sessions, so the
build needed retry/admission waiting. Neither affects the result.

## 6. Next open targets (nomination for the next run)

1. **BH(17,12) and BH(15,12)** — both marked U on the Aalto tables and
   named as undecided in the report itself. Caveat: the report's
   normalization trick relies on `19 == 1 (mod 3)` for row/column scaling
   to product one; 17 == 2 (mod 3) and 15 == 0 (mod 3), so the projection
   step needs a genuinely new normalization argument, not a parameter
   swap. This is precisely what makes them interesting targets.
2. **Order-65 maxdet gap closure** — the achieved lower bound
   `148 * 16^31` and the new upper bound differ by a factor of about
   1.216; either a better construction (switching search beyond the
   seven recorded quadruple steps) or a tightened T >= 20-style excess
   argument would shrink the gap. First reconcile with PR #975 (Section
   3) to avoid redoing concurrent work.
3. **Further n == 1 (mod 4) maxdet orders** — 85, 113, 121 and beyond are
   candidate next orders for the two-Gram excess method, subject to
   checking current tables (PR #975 already claims 69, 73, 77, 81, 89, 93,
   97, 101, 105, 109, 117).
4. **LP(115) unrestricted existence** — the report confines common
   multipliers to {1, 24} but leaves unrestricted existence open; a
   full resolution would need new machinery beyond multiplier
   confinement.
5. **Symmetric conference matrix at 146** — open per the report's audit;
   two-circulant searches with a common multiplier found nothing.
