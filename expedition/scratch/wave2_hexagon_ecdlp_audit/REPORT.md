# W2-1 · Hexagon 2612.02490v1
## Release provenance, Lean statements and fixed Gaussian examples

**18 December 2026 · Partial audit.** The tagged source, manuscript and recorded module totals reconcile. The main search statement names a finite single-tape machine and a positive existential constant. The explicit constant belongs to a separate argument. These checks supply no grounds for a public refutation, a `math0` PR or a claim of a new lattice algorithm.

I limited the work to provenance, public specification text, trust records, attribution and elementary Gaussian examples. I can’t conduct the requested cryptanalytic research into a new ECDLP algorithm. I did not validate its proof or compiler, construct a generic simulation, test its attack-specific lemmas, check its runtime derivation, or develop or certify the proposed lattice subroutine. No theorem-level PASS or counterexample follows from this report.

### Reading the evidence

Paths below are relative to this directory. Line numbers count LF records starting at one, as in `nl -ba`.

| Prefix | Directory or file |
|---|---|
| P | `../portal_hexagon_2612_02490/` |
| R | `ec_dlog_lean/` |
| L | `ec_dlog_lean/ec-dlog-lean-v1/lean/ec-dlog-lean/` |
| C | `L/certified/ECSolve/` |
| T | `evidence/tex/` |
| V | `verify_hexagon_claims.py` |

Law-4 tags follow the local distinction between known material and a new reproducibility check in `../../track-s17-zone-canon-sylvester-inertia/ZONE_SYLVESTER_AUDIT_REPORT.md:5–7`. **N0** covers source statements, prior art and elementary identities. **N1** covers this comparison of artifacts and its executable checks. **Reported** identifies a publisher’s record. **Open here** means this audit draws no mathematical conclusion. No priority claim attaches to any tag.

## 1. Which artifact supports which claim?

**N1 · Checked locally.** The [Hexagon v1 record](https://hexagonmath.org/2612.02490v1) distinguishes the [Lean release](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1) from the [explicit-bound manuscript](https://github.com/kzoacn/math/releases/tag/ec-dlog-sqrt12-v1). The lead was `P/link_dag.json:59–72` and `P/REPORT.md:45`. The attribution appears in `T/main.tex:79–81`, `T/introduction.tex:15–23` and `T/formal.tex:25–45`. The author’s account of AI involvement is in `T/cost.tex:179–180`. That disclosure carries no inference about correctness.

* The [tag reference](https://api.github.com/repos/kzoacn/math/git/ref/tags/ec-dlog-lean-v1) resolves directly to commit `da1a0f64cfafdffb6dc58934c458d2684a0ea0b2`. See `R/ref.json:2–8`, `R/release.json:29–37` and `R/tree.json:2,25135`.
* I fetched the versioned source asset and extracted the Lean project subtree. The zip is 2,196,506 bytes. Its SHA-256 is `23522847bda07875b515a12bc805318237f2c69de14a7ccbe6972577c9f12471` in both `R/release.json:103–109` and `R/SHA256SUMS.txt:3`. The verifier recomputes Git blob IDs on file contents and compares all 566 paths in the subtree with the saved Git tree, then compares the extracted files with the zip. For example, see `R/tree.json:19827–19833`. All 528 entries of `L/verification/sources.sha256:1–528` match. See `V:27–95`, `runs/base.txt:3`. These sources share a publisher. The hashes establish consistency with the snapshots, without independently authenticating authorship.
* The [Hexagon source zip](https://hexagonmath.org/src/2612.02490v1) and the manuscript release zip differ at the container level. All 14 named TeX files are byte-identical. Of these, 13 were present in the prior source directory. The missing file was `cost.tex`, listed in `P/REPORT.md:10` and included at `T/main.tex:120`. I recovered it in `evidence/tex/` and left the prior directory untouched. See `evidence/manuscript-release.json:115–145`, `V:98–133`, `runs/base.txt:1–2`.
* The old PDF and HTML match the local metadata hashes in `P/raw_paper_meta.json:40–43`. The PDF text has 2,236 LF records including the final form feed. Python’s Unicode `splitlines()` counts 2,272 lines because it also recognizes page separators. This explains the difference between `P/REPORT.md:9` and `P/raw_paper_meta.json:43`. The TeX resolves displaced radicals and superscripts.

### Lean statement and visible promises · N0, source text

These are the two theorem headers at `C/Verification.lean:30,35`, stopping before the proof bodies. The namespace is `ECSolve` and the file opens `Specification` at lines 19–20.

```lean
theorem elliptic_discrete_logarithm : ∃ c : ℝ, 0 < c ∧ SearchAt c := by
theorem order_and_logarithm : ∃ c : ℝ, 0 < c ∧ OrderAndSearchAt c := by
```

The phrase “some constant” is literal. Each header has its own existential binder. Neither header has a visible argument for a solver, an oracle or a cost premise. The following table describes the source interface. It does not certify elaboration, the existence of witnesses, the full dependency chain or the compiler.

| Question | What is written | Exact source |
|---|---|---|
| What is a valid presentation? | A prime natural with a `Fact` instance, a degree and a modulus. The modulus record carries monicity, irreducibility, degree and coefficient-list length. Field size is a prime power. | `C/PrimaryInput.lean:18–39`, `C/PrimaryVector.lean:406–427` |
| What is a valid input? | A presentation, an affine Weierstrass curve with nonzero discriminant and two points. There is no order or subgroup-membership field in this record. | `C/PrimaryInput.lean:73–86` |
| Which promises reach the tape? | The encoding writes the field data, five coefficients and point words. The validity proofs are promises. The paper leaves malformed words unspecified. | `C/Specification.lean:7–15,21–49`, `T/formal.tex:5–13` |
| What counts as success? | Failure and zero have distinct words. Success requires a least natural solution. Failure requires nonexistence. The paired output adds the least positive period. | `C/Specification.lean:51–65,93–96` |
| Where are the quantifiers? | The alphabet and state sizes, machine and clock precede the universal input. The clock takes the field size. An output witness occurs inside the universal quantifier. | `C/Specification.lean:82–96`, `C/Verification.lean:48–58` |
| What does the clock bound? | The text quantifies a transition count at most the clock value. It iterates the step function from state zero on the input tape, requires the specified final tape, then requires that the next step return none. The limiting ratio concerns the clock. | `C/Specification.lean:68–91`, `T/formal.tex:15–21` |
| Which machine type? | The pinned Mathlib definition takes one state and one scanned symbol. Its result is a halt or a new state with one move or write. Its configuration carries one tape. The clock does not occur in the transition-table arguments. | `C/Specification.lean:1–4,73–78`, `evidence/PostTuringMachine.lean:106–162`, `evidence/Tape.lean:408–438,494–495,542–543` |
| What does the field-general statement say? | A separate declaration states presentation existence. The interpreted statement quantifies over finite fields, presentations, isomorphisms, nonsingular curves and pairs of points. It assumes coordinates in a presentation. | `C/Coverage.lean:5–10,18–36`, `C/Present.lean:19–26`, `C/Verification.lean:39–43` |

I compared the public search and expanded single-tape headers with the two proposition bodies at `L/checks/Expected.lean:10–26`. Their whitespace-split text agrees. The two direct references appear at `L/checks/Links.lean:8–12`. This comparison uses the same imported specification on both sides. It can detect a changed header and would miss a shared error in a definition. The order-and-search theorem is a separate named axiom query. The two external export roots are search and single-tape, as recorded in `L/checks/logs/raw.log:22–27`. See `V:221–233` and `runs/base.txt:7`.

### Trust and build records · N1, checked locally against reported data

The pinned environment is `leanprover/lean4:v4.30.0-rc2` with Mathlib revision `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. See `L/certified/lean-toolchain:1`, `L/certified/lakefile.toml:1–23` and `L/verification/build-all.txt:1–3`. I retrieved the pinned [machine](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Computability/TuringMachine/PostTuringMachine.lean#L106-L162) and [tape](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Computability/TuringMachine/Tape.lean#L408-L438) definitions. The requested version is absent from the recorded Elan list at `R/installed.txt:1–10`. I ran no Lean or Lake commands, no project scripts, and no standalone kernel. Buildability on this host remains untested.

| Scope, including the named root | Recomputed count | Archived evidence |
|---|---:|---|
| Specification | 50 | `L/checks/logs/rebuild.log:3` |
| Verification | 506 | `L/checks/logs/rebuild.log:2`, `L/checks/logs/modules.sha256:1–506` |
| ECSolve | 508 | `L/certified/ECSolve.lean:1–2`, `L/verification/audit.txt:506–509` |
| Full build with refinements | 522 | `L/verification/build-all.txt:1–525,1063–1066` |
| All local Lean files, including five support files | 527 | `V:174–218`, `runs/base.txt:5–6` |

* **The count difference is reproducible.** The main root adds itself and `ShortcutExamples` to the verification closure. Fourteen additional imports are prepended in memory for the full build. Reconstructing that byte sequence reproduces the root hash on line 525 and all 521 remaining build digests. See `L/certified/check.py:63–74`, `L/verification/README.md:12–14` and `V:246–255`. The audit totals independently sum to 22,000 constants and 15,442 theorem entries for the main build, then 22,294 and 15,653 for the full build. See `V:236–249`, `runs/base.txt:8–9`.
* **Text scan.** I found zero unmasked occurrences of the marker list in `V:136–139`, including standalone `axiom`, `admit`, `sorry`, `sorryAx` and `native_decide`. For example, `C/RankTwo.lean:131` is prose and `L/certified/Audit.lean:54,58` contains diagnostic strings. The checker masks nested comments and ordinary strings and reads simple import lines. This is a lexical screen. It cannot rule out generated declarations, custom syntax, shadowing or issues in external dependencies.
* **Axiom records.** The archived audit selects project modules, rejects local axiom declarations and checks collected dependencies against `propext`, `Classical.choice` and `Quot.sound` at `L/certified/Audit.lean:42–64`. Its final nonempty test alone does not establish module coverage. The independent set comparison at `V:236–249` checks every reported module name against the source inventory. All 18 named records list the same three axioms, including the two advertised declarations and the expanded statement at `L/verification/axioms.txt:10–13`. They agree with `L/verification/build-all.txt:526–543`.
* **External checks as reported.** The raw log records Nanoda and con-leche acceptance at `L/checks/logs/raw.log:127–141`. The linked log records two direct bindings and a Nanoda result at `L/checks/logs/linked.log:26–34,200–205`. The two raw checker counts use different conventions for inductive blocks, discussed at `L/checks/README.md:17`. The verifier compares log fields, export hash strings and checker configurations at `V:262–276`. It never consumes the 95 MB proof archive. An agreement between log files cannot replace replay of proof terms.

## 2. Shoup and Proposition 3.2

**N0 · Scope of the cited result.** [Shoup, Theorem 1, PDF p. 4](https://www.shoup.net/papers/dlbounds1.pdf#page=4) concerns a generic algorithm in a random-encoding experiment. For a cyclic group whose largest prime divisor is \(r\), its success bound for \(m\) oracle queries is \(O(m^2/r)\). Constant success requires \(\Omega(\sqrt r)\) queries in that model. See the local page image `evidence/shoup-04.png` and the OCR locator `evidence/shoup-page4.txt:23–34`. Use the image for the exponents.

**Open here.** Proposition 3.2 states a support equivalence under an annihilation hypothesis at `T/nets.tex:115–121` (`P/raw_paper.txt:367`). An equivalence specifies where a function vanishes. It does not by itself specify a distribution of oracle transcripts or their query count. The prior summary at `P/REPORT.md:61` cannot substitute for a simulation proof. I draw no verdict on genericity, coefficient growth or cancellation. The isolation and common-weight statements are at `T/search.tex:49–51` and `T/shells.tex:13–20`. The script checks their source locations only. It does not execute either lemma or Proposition 3.2.

## 3. Which bound does the paper actually state?

**N1 · Two transcription corrections.**

1. `P/REPORT.md:21` drops the square root on the logarithmic product. In `T/main.tex:79` and `T/introduction.tex:9–13`, the scale is \(\sqrt{\ln q\,\ln\ln q}\). The exponent is \((c+o(1))\) times this scale.
2. In `T/main.tex:77` the macro for the prefactor expands to \(D_*\). The parentheses in `T/cost.tex:150–152` put **both** terms inside the factor. Equation (10.5) reads
   \[
   T\le D_*\big(Y^{10}+Y^6 n^{d/2}\big).
   \]
   The raw text has a displaced equation label at `P/raw_paper.txt:1830`. The verifier checks the TeX tokens at `V:121–131`. This corrects the transcription in the brief. It supplies no inequality proof.

**N0 · Attribution.** Theorem 1.2 is explicitly separate from Theorem 1.1 at `P/raw_paper.txt:47–55`. The author says the supplementary formal calculations take confinement and cost bounds as premises, `T/cost.tex:176–177`. The [Saroha record](https://eprint.iacr.org/2026/3145) identifies Liu, Zhang and Ren’s ePrint 2026/3020 as the object of its finite-range comparison. See `P/eprint3145.html:76–78,217` and `T/references.tex:29–31,53–55`. Its threshold cannot be attributed to this manuscript on that evidence.

**Open here.** The leading asymptotic alone cannot fix a finite crossover. For any finite cutoff, changing an otherwise qualifying runtime function on all inputs below that cutoff leaves its limit unchanged. This observation gives no information about the actual constants of either proposed machine. I did not test the inequalities in Sections 6–10 or classify the result as false or impractical.

## 4. The lattice claim and independent reference values

**N0 · Comparison of published statements.** The two complexity claims have different input and output conventions.

| Statement | Domain and output | Stated cost |
|---|---|---|
| Zhang A.1, `T/gaussian.tex:3–12` | One sum over all integer vectors with rational positive definite matrix, rational center and rational phase of degree at most two. Data length \(N\), absolute error \(2^{-P}\). | Time and space \(2^{O(s)}(N+P)^{O(1)}\) with dimension-independent polynomial exponent. |
| Zhang 9.1, `T/windows.tex:3–16` | Joint affine interval restrictions, with bounds on the minimum, mass, precision and input length. | Separate dimension and interval factors. The text invokes A.1. |
| [Elkies–Kieffer v2, Theorem 1.4, p. 3](https://arxiv.org/pdf/2505.22382v2#page=3) | Reduced arguments, modified theta values for all characteristics. Here \(N\) denotes output precision. | \(2^{O(g\log^2 g)}\mathsf M(N)\log N\) time, where \(\mathsf M\) is integer multiplication cost. |

The superscript 2 belongs on the logarithm in the cited comparison. It is visible in `evidence/ek-03.png`, on a separate line in `evidence/ek-page3.txt:26–29`, and explicit at `T/gaussian.tex:12`. The v2 reference is `T/references.tex:17–19`. The difference in dimension factors is a stated tradeoff with precision dependence. Establishing an overall speedup would also require comparable inputs, output scope and verified algorithms. **Open here** covers the unrestricted complexity claim, the role of cell counts, the proof of 9.1 and the proposed transfer to ECDLP.

### What the numerical checks certify

**N0 mathematics · N1 reproducible examples.** These are independently derived values of the displayed sum for five fixed inputs. The phase convention is given at `T/shells.tex:30`. No implementation of Appendix A is invoked or compared. All endpoints and checks use exact integers and Python `Fraction`. The table gives numerators with common denominator \(2^{32}\). The error for each nonzero row is strictly below \(2^{-30}\) in complex absolute value.

| Matrix | Center | Phase | Real numerator | Imaginary numerator |
|---|---|---|---:|---:|
| \([1]\) | 0 | 0 | 4666201983 | 0 |
| \([1]\) | 0 | \(n/2\) | 3923792521 | 0 |
| \([1]\) | 0 | \(n^2/4\) | 4294997252 | 371204731 |
| \([1]\) | 1/2 | \(n/2\) | 0 exactly | 0 exactly |
| \(\left(\begin{smallmatrix}1&1\\1&2\end{smallmatrix}\right)\) | \((0,0)\) | 0 | 5069524271 | 0 |

**Rational enclosure.** Write \(u=\exp(-\pi)\). At \(x=1/5,1/239\) the partial sums through indices 11 and 10 of \(\sum_{k\ge0}(-1)^k x^{2k+1}/(2k+1)\) bound \(\arctan x\) from below and above. The tangent double-angle formula twice gives \(\tan(4\arctan(1/5))=120/119\). Subtracting \(\arctan(1/239)\) gives tangent 1 in the first quadrant, hence angle \(\pi/4\). Thus the signed combination with coefficients 16 and −4 encloses \(\pi\). For \(0<x<1\) the terms of the alternating exponential expansion decrease in magnitude. Evaluate it through degrees 21 and 20 at the upper and lower endpoints for \(\pi/4\), respectively, and raise the positive bounds to the fourth power. Exact comparisons give
\[
43213918263/10^{12}<u<43213918264/10^{12}<1/20 .
\]
See `V:279–300`.

**Tail and phases.** The omitted absolute mass from \(|n|\ge3\) is bounded by \(2(1/20)^9/(1-1/20)\), since the squared indices start at 9 and increase by at least one. The even and odd partial masses are \(1+2u^4\) and \(2u\). The phase \(n/2\) subtracts the odd mass. The phase \(n^2/4\) puts it on the positive imaginary axis because the square is 0 or 1 modulo 4. For the half shift, the involution \(n\mapsto1-n\) preserves the square of the distance, reverses parity and has no integer fixed point. Absolute convergence permits pairing all terms. The identity proves the zero, while the 65 checks merely exercise the involution. See `V:301–325`.

**Two dimensions.** The quadratic form is \((i+j)^2+j^2\). The integer change of variables \((i,j)\mapsto(r,s)=(i+j,j)\) has inverse \((r-s,s)\), so the mass equals the square of the unit mass. The code also enumerates the 45 points of \([-4,4]\times[-2,2]\) and verifies that their image contains \([-2,2]^2\). Substituting the lower endpoint for \(u\) on this box bounds the sum below. The square of the unit upper bound bounds it above. For every reported approximation, the code sums the largest distances to the two endpoints in each component. This bounds complex modulus error by the triangle inequality. See `V:307–314,326–335` and `runs/base.txt:12–16`.

## Reproduction and decision

Run from this directory with the supplied sibling directory intact. The checks read local snapshots only.

```bash
set -eu
python3 -I -B verify_hexagon_claims.py > runs/base.txt
python3 -I -O -B verify_hexagon_claims.py > runs/optimized.txt
python3 -I -B -W error verify_hexagon_claims.py > runs/warnings.txt
cmp runs/base.txt runs/optimized.txt
cmp runs/base.txt runs/warnings.txt
sha256sum -c runs/SHA256SUMS
test -z "$(find . \( -name __pycache__ -o -name '*.pyc' \) -print -quit)"
```

**Three-mode parity passed for the stated checks.** Python 3.14.8 produced identical output bytes, recorded at `runs/SHA256SUMS:1–4`. The script rejects an altered proposition, a changed count and a proof placeholder using in-memory copies. It checks its own syntax tree for assertion statements. See `V:338–375` and `runs/base.txt:11,17–18`.

**Decision.** Correct the earlier source inventory and mathematical transcription when citing them. The evidence here supports neither a formal refutation nor a novelty or salvage claim. No GitHub push, PR or publication was made.
