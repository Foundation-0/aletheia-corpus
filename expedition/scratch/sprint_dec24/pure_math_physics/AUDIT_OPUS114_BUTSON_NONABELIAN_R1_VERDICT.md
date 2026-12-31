VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 0 | P2: 12

**This verdict comes from reading and hand derivation. I did not run any code.** This session has only file-reading tools, so I did not run the engines, re-hash the files or replay the bundle. These therefore rest on the bundle's own certificate and receipt, plus my reading of the code:
- the candidate-pair counts (0, 624, 832, 2,688)
- the zero-hit results
- the mutation tallies and `-O` parity
- the SHA-256 digests

Please run the three README replay commands before relying on the exclusion.

## Mathematical verdict

I found no soundness error. The bordered equation, the index-two theorem, the half-sum equations and the normalisation are all correct. I found no sign, conjugation, inversion or canonicalisation bug that could prune a valid core. If both engines replay as recorded, no BH(15,12) or BH(17,12) has a core developed over a group of order 14 or 16 inside a border of ones. The manuscript does not overclaim: `MANUSCRIPT.md:3` leaves existence outside that form open.

### What I re-derived by hand

**Bordered equation**
- The condition is exactly Σc = −1 and cc\* = N·1 − ΣG.
- The left, right and inverse quotient conventions are equivalent.

**Index-two subgroup**
- The Sylow argument at orders 6 and 14 is correct.
- At order 16, the |Z(G)| = 4 and |Z(G)| = 2 cases are complete, so no non-abelian group escapes K ∈ {C₈, C₄×C₂, C₂³}.

**Actions and twists**
- The number of α with α² = id is 2, 2, 4, 6 and 22 for C₃, C₇, C₈, C₄×C₂ and C₂³. None is missing.
- The fixed-point counts give 4 triples at order 6, 8 at order 14, and 16 + 28 + 92 = 136 at order 16.
- The certificate holds exactly 148 coverage entries.
- The 14 classes in the manuscript table are correct (5 abelian, 9 non-abelian). The certificate's class indices agree wherever I checked them.

**Coset equation**
- The primary's R_{j+h} + conj(R_{−α(j)}) and the oracle's S_j + conj(S_{−α(j)−h}) are both correct for h = g².
- Your brief's R_j + conj(R_{−α(j)−h}) = −1 is the form for h = g⁻². `MANUSCRIPT.md:61` explains this. All fixed h are tested, so the sign cannot lose a core.

**Normalisation**
- Pinning e by left multiplication, pinning o by g → yg, and swapping halves by c → cg⁻¹ (h → −h) are all lossless.
- The complementary keys test the whole within-K condition.
- The radix bound of 306 is correct and is below 512.

**Ordered pools**

I recomputed these by separate routes: vanishing-sum analysis at N = 7, and triangular-lattice walk counts at N = 15 and 17.

| N | Hand result | Certificate |
| ---: | :--- | ---: |
| 7 | 33 + 33 + 6 + 6 = 78 | 78 |
| 15 | 4 × 70,560 = 282,240 | 282,240 |
| 17 | 2 × (745,276 + 583,240) = 2,657,032 | 2,657,032 |

**N = 7 control**
- The words (2,6,6) and (4,10,10) satisfy every sum, autocorrelation and coset condition by hand, so HH\* = 7I₇ holds.
- The certificate lists 4 hits, covering both C₆ and S₃.

### Independence and hardening
- **Shared code:** the engines share no code or helpers, and neither imports the other.
- **Different methods:** they differ in ring arithmetic, composition and automorphism enumeration, cross term, isomorphism search and Gram check. Both recompute before comparing with the certificate.
- **Exact arithmetic:** I found no floats, `/`, `**` or `pow`. Every `json.loads` call has both rejection hooks. `Fraction` is never used, because everything is integer.
- **Path guards:** all four entrypoints walk components with `os.lstat` before folding `..`. All three temp variables are checked for containment.

## P0: mathematical or soundness errors
None.

## P1: material proof, scope, independence or security gaps
None.

## P2: refinements

1. **The positive control is narrow for a null result.**
   - *Where:* `verify_butson_nonabelian.py:18-19`, `:219-237`; `independent_oracle.py:247-265`.
   - *Issue:* every end-to-end hit has K = C₃ and h = 0. No control finds a core with nonzero twist or |K| > 3, and non-cyclic K gets only a lag-count check.
   - *Fix:* add N = 9, K = C₄, α(x) = −x, h = 2, e = (4,0,8,0), o = (4,8,8,4). I checked by hand that it satisfies the sum, both within-K lags and the coset equation at every index. It is a core over Q₈, so it is non-abelian with nonzero twist.

2. **Both engines use the same search skeleton.**
   - *Where:* `verify_butson_nonabelian.py:247-277`; `independent_oracle.py:276-298`.
   - *Issue:* the anchor rule, pinning of both halves, complementary buckets and half swap are the same. An error in that reduction would affect both engines. I verified the reduction by hand, and `MANUSCRIPT.md:5` says the oracle uses "the same finite search".
   - *Fix:* add an unpinned brute force at N = 7. It needs only 12⁶ ≈ 3 million words.

3. **A real counterexample would be hidden.**
   - *Where:* `verify_butson_nonabelian.py:19-22`, `:278`; `independent_oracle.py:18-21`, `:299`.
   - *Issue:* zero hits is a hard-coded expectation. A genuine hit would exit 10 with only "case census", and the witness would be lost.
   - *Fix:* print the hit before rejecting.

4. **Some mutations are weaker than described.**
   - *Where:* `mutate_butson_nonabelian.py:33-36`, `:60-65`, `:153-161`, `:218`.
   - *Issue:*
     - "Pin most frequent symbol" is not a mathematical defect. That search is still exhaustive and dies only on a count baseline.
     - "Raise the control hit expectation" and "lower the control Gram diagonal" change expected constants, not mathematics.
     - No mutation reaches the |K| = 7 or 8 searches, the group classification or the automorphism homomorphism test.
     - The rejection reason is never checked, so a kill for the wrong reason would count.

5. **Partial modes print an unqualified `PASS`.**
   - *Where:* `verify_butson_nonabelian.py:413-433`; `independent_oracle.py:433-447`.
   - *Issue:* `--certificate-probe` fed `CERTIFICATES.json` on standard input prints `PASS` with no mathematics run. `--math ring` also prints plain `PASS`. The bundle verifier does not rely on this, but a reader could be misled.
   - *Fix:* print something like `PROBE-PASS certificate`.

6. **Exception coverage is incomplete, though it fails closed.**
   - *Where:* `verify_butson_nonabelian.py:54`, `:443`; `independent_oracle.py:56`, `:457`; `mutate_butson_nonabelian.py:16`.
   - *Issue:* seven classes are tested. `AttributeError`, `NameError`, `AssertionError`, `ArithmeticError` and `MemoryError` escape as raw tracebacks. They are not scored as kills, but they are outside the live self-check.
   - *Issue:* a certificate integer over Python's default 4,300-digit limit raises plain `ValueError`. The engines then report `CRASH` (1), not `CERT-REJECT` (11).

7. **An inner timeout can leave a process running.**
   - *Where:* `verify_bundle.py:374-378`, `:472`.
   - *Issue:* if the mutation suite times out, only the mutator is killed. Its current engine subprocess is orphaned and its scratch directory stays behind.
   - *Issue:* the timeout control at `:445-453` uses a single sleeping process, so neither this case nor the outer `killpg` path is tested.
   - *Fix:* give each child its own process group and kill the group.

8. **The mutator mislabels failures.**
   - *Where:* `mutate_butson_nonabelian.py:264-265`, `:300-302`.
   - *Issue:* every `AuditError` prints `MATH-REJECT` and exits 10. That includes certificate survivors, engine crashes and guard failures, which contradicts the exit codes at `README.md:28`.

9. **The format rule in the source scanner can be bypassed.**
   - *Where:* `verify_bundle.py:164-169`, `:211-213`.
   - *Issue:* `("%" + "f") % n`, `fmt % n` and `"{x:f}".format_map(d)` all pass. No shipped file does this.
   - *Fix:* forbid `format_map`, and reject `%` whose left operand is a computed string.

10. **Scope and attribution wording needs tightening.**
    - *Where:* `README.md:3`; `MANUSCRIPT.md:1`, `:3`.
    - *Issue:* the README never says that general BH(15,12) and BH(17,12) existence is untouched, or that entries are twelfth roots of unity outside its title. The manuscript title also omits the alphabet.
    - *Issue:* "The exclusion extends from abelian groups to all groups" implies an earlier abelian result but cites none. Cite it, or say this study covers both cases.

11. **One convention is not stated.**
    - *Where:* `MANUSCRIPT.md:21`.
    - *Issue:* the text covers uv⁻¹ and u⁻¹v, but not the common product form c_{uv}. Relabelling columns v → v⁻¹ covers it.
    - *Fix:* add that line, and note that transposition is valid because HH\* = NI implies H\*H = NI.

12. **Platform requirements are missing.**
    - *Where:* `README.md:19-26`; `verify_bundle.py:141`, `:226`, `:310-312`.
    - *Issue:* the scanner needs Python 3.10 or later for its `match` syntax nodes. `/dev/shm` is Linux-specific, and a symlinked `/tmp`, as on macOS, is rejected by design.
    - *Fix:* state the tested Python version and operating system.

**Fix first:** item 1, which tests whether the engines can find a twisted non-abelian core, then item 3.
