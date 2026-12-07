# GitHub Portfolio Table: `teorth` (SOP-9 + SOP-10 Read-Only Snapshot)

- Total public owner repos: **28**

| Repo | Fork | Stars | Lang | SizeKB | Lean | Py | ExtraBr | OpenPR | Mirrored | Description |
|---|---|---:|---|---:|---:|---:|---:|---:|---|---|
| `optimizationproblems` | N | 401 | `Python` | 1942 | 0 | 3 | 0 | 7 | Y | A collection of optimization problems in mathematics |
| `analysis` | N | 2005 | `Lean` | 2958 | 109 | 5 | 5 | 0 | Y | A Lean companion to Analysis I |
| `heegner-stark` | N | 2 | `Lean` | 203 | 60 | 0 | 0 | 0 | Y | A formalization of the Heegner-Stark theorem, and the nonexistence of Landau-Siegel zeroes |
| `sendov` | N | 43 | `Lean` | 748 | 80 | 11 | 0 | 1 | Y |  |
| `erdosproblems` | N | 895 | `Python` | 22460 | 0 | 55 | 3 | 10 | Y | A community database for the problems on the erdosproblems.com site |
| `tao-web` | N | 118 | `Wolfram Language` | 15305 | 1 | 5 | 0 | 1 | Y | Structured source of truth for Terence Tao's web content (book errata, rendered to GitHub Pages) |
| `IEANTN` | N | 35 | `Lean` | 8146 | 1127 | 75 | 29 | 10 | Y |  |
| `estimates` | N | 343 | `JavaScript` | 8571 | 0 | 21 | 0 | 0 | Y | Code to automatically prove or verify estimates in analysis |
| `expdb` | N | 85 | `Lean` | 7247 | 40 | 58 | 29 | 0 | Y | Exponent pair database |
| `equational_theories` | N | 571 | `Lean` | 165370 | 1347 | 59 | 17 | 1 | N | A project to map out the relations between different equational theories of Magmas. |
| `QED` | N | 130 | `-` | 761 | 0 | 0 | 0 | 0 | Y | Repository for the QED interactive text and possible extensions |
| `pfr` | N | 245 | `Lean` | 6070 | 74 | 2 | 0 | 0 | Y | Repository for formalization of the Polynomial Freiman Ruzsa conjecture (and related results) |
| `teorth.github.io` | N | 17 | `HTML` | 1 | 0 | 0 | 0 | 0 | Y | Web page for exponent pair database |
| `mathlib4` | Y | 10 | `Lean` | 445772 | 9060 | 29 | 26 | 0 | N | The math library of Lean 4 |
| `oai-math-revised` | Y | 2 | `-` | 817319 | 57286 | 0 | 3 | 0 | N | Math is of the people, by the people, and for the people, and we will cite the people. |
| `PalomarWeb` | Y | 2 | `-` | 933 | 0 | 1 | 19 | 1 | N | Static human-facing explorer for the Palomar database |
| `estimate_tools` | N | 78 | `Lean` | 879 | 17 | 0 | 0 | 0 | Y |  |
| `erdos-guy-selfridge` | N | 31 | `TeX` | 54518 | 0 | 41 | 15 | 0 | Y | Project to verify the Guy-Selfridge conjectures |
| `MathBases` | Y | 5 | `-` | 198 | 0 | 1 | 8 | 0 | N |  |
| `dbn_upper_bound` | Y | 8 | `C` | 55673 | 0 | 18 | 0 | 0 | N | Computational effort to upper bound the de Bruijn-Newman constant as part of a Polymath project |
| `symmetric_project` | N | 96 | `Lean` | 751 | 31 | 0 | 0 | 0 | Y |  |
| `equational` | N | 9 | `Lean` | 45 | 3 | 2 | 0 | 0 | Y |  |
| `HelloThere` | Y | 12 | `-` | 72 | 0 | 0 | 0 | 0 | N | Trying out collaboration on Git |
| `newton` | N | 12 | `Lean` | 214 | 4 | 0 | 0 | 0 | Y |  |
| `explain-explain-xkcd` | N | 5 | `Perl` | 79 | 0 | 0 | 1 | 0 | Y |  |
| `test2` | N | 2 | `-` | 0 | 0 | 0 | 0 | 0 | Y | test2 |
| `asymptotic` | N | 10 | `C` | 1722 | 7 | 0 | 0 | 0 | Y |  |
| `test` | N | 3 | `-` | 0 | 0 | 0 | 0 | 0 | Y |  |

---

## `teorth/optimizationproblems` (`8a8e5dcb`, `Python`, 142 files, 1942 KiB, fork=False)
**Description:** A collection of optimization problems in mathematics
**Open PRs:** `#498:55a: improved upper bound C_55 <= 3.048 (acyclic chromatic i ; #497:22a upper, 22b lower ; #496:1a: upper bound C_1a <= 1.502664613363157* ([VH2026c], N=2,0 ; #495:89d: upper bound C_89d <= 0.6614986139 * 2^-20* ([VH2026b],  ; #494:1b: upper bound C_1b <= 0.3808556353079796* ([Sam2026f], N=3 ; #493:12a: improved bounds 0.6656* <= beta_2 <= 0.8356* (Kır, Çeti ; #381:Update Constant 21a: two claimed proofs of GRH`
**Key files (3 total, showing up to 25):** `scripts/check_pages.py`, `scripts/test_check_pages.py`, `scripts/triage.py`
```markdown
# Optimization Constants in Mathematics
A curated collection of optimization constants $C$ in mathematics, often arising from solving a variational problem, or finding the best constant in a functiona
- Here is an initial blog post introducing the project: [A crowdsourced repository for optimization constants?](https://terrytao.wordpress.com/2026/01/22/a-crow
## Table of Constants
We are arbitrarily numbering the constants as $C_{1}$, $C_{2}$, etc., mostly based on the order in which the constants were added to the repository.  Constants 
**IMPORTANT NOTE**: while submissions to this site are reviewed to meet minimal standards of plausibility and replicability, they are not certified by this site
Bounds for which the level of available verification is currently at minimal levels will be marked with an asterisk in the table below.  (This status may be upd
| Number | Description | Best lower bound | Best upper bound |
| ------ | ----------- | ---------------- | ---------------- |
| [1a](https://teorth.github.io/optimizationproblems/constants/1a.html) | Sidon set autocorrelation constant | 1.31 (1.3113*) | 1.502664613439360 |
| [1b](https://teorth.github.io/optimizationproblems/constants/1b.html) | Erdős minimum overlap constant | 0.379005 (0.3806350250521232*) | 0.38085856 (0.380855
| [1c](https://teorth.github.io/optimizationproblems/constants/1c.html) | Barnard–Steinerberger autocorrelation constant | 0.410378195 | 0.4107675 (0.41076725*)
| [1d](https://teorth.github.io/optimizationproblems/constants/1d.html) | Signed third autocorrelation constant | 1 (1.333333333441*) | 1.459989046905384 (1.451
| [2](https://teorth.github.io/optimizationproblems/constants/2a.html) | Crouzeix constant | 2 | 2 |
| [3a](https://teorth.github.io/optimizationproblems/constants/3a.html) | Gyarmati-Hennecart-Ruzsa sum-difference constant | 1.21418 | 1.31237331 |
| [3b](https://teorth.github.io/optimizationproblems/constants/3b.html) | Kakeya sums-differences constant | 1.77898884 | 1.83333 (1.82634837*) |
| [3c](https://teorth.github.io/optimizationproblems/constants/3c.html) | 4-slope Kakeya-type sum-difference constant | 1.674894211307116 | 1.75 |
| [3d](https://teorth.github.io/optimizationproblems/constants/3d.html) | Single-set sum-difference exponent | 2 | 2 |
| [3e](https://teorth.github.io/optimizationproblems/constants/3e.html) | Unnormalized single-set sum-difference exponent | 1.27255802 | 1.33333 |
| [4a](https://teorth.github.io/optimizationproblems/constants/4a.html) | Cap set constant | 2.2292 (2.2296*) | 2.756 |
| [4b](https://teorth.github.io/optimizationproblems/constants/4b.html) | Furstenberg–Sárközy square-difference constant | 0.7580758 | $<1$ |
| [4c](https://teorth.github.io/optimizationproblems/constants/4c.html) | Behrend constant for three-term progression-free sets | 0 | 2.66654 (2.665303*) |
| [5a](https://teorth.github.io/optimizationproblems/constants/5a.html) | Sidon set size constant | 0 | 0.94304 (0.942809048611*) |
| [5b](https://teorth.github.io/optimizationproblems/constants/5b.html) | Sidon set density inside (4,5) sets | 0.5294 (0.52947*) | 0.5714 (0.5556*) |
```

## `teorth/analysis` (`554b68e7`, `Lean`, 125 files, 2958 KiB, fork=False)
**Description:** A Lean companion to Analysis I
**Non-default branches:** `fix/section-1-4-build, revert-454-patch-1, teorth-patch-1, teorth-patch-2, teorth-patch-3`
**Key files (115 total, showing up to 25):** `Analysis.lean`, `Analysis/Appendix_A_1.lean`, `Analysis/Appendix_A_2.lean`, `Analysis/Appendix_A_3.lean`, `Analysis/Appendix_A_4.lean`, `Analysis/Appendix_A_5.lean`, `Analysis/Appendix_A_6.lean`, `Analysis/Appendix_A_7.lean`, `Analysis/Appendix_B_1.lean`, `Analysis/Appendix_B_2.lean`, `Analysis/MeasureTheory/Notation.lean`, `Analysis/MeasureTheory/README.md`, `Analysis/MeasureTheory/Section_1_1_1.lean`, `Analysis/MeasureTheory/Section_1_1_2.lean`, `Analysis/MeasureTheory/Section_1_1_3.lean`, `Analysis/MeasureTheory/Section_1_2_0.lean`, `Analysis/MeasureTheory/Section_1_2_1.lean`, `Analysis/MeasureTheory/Section_1_2_2.lean`, `Analysis/MeasureTheory/Section_1_2_3.lean`, `Analysis/MeasureTheory/Section_1_3_1.lean`, `Analysis/MeasureTheory/Section_1_3_2.lean`, `Analysis/MeasureTheory/Section_1_3_3.lean`, `Analysis/MeasureTheory/Section_1_3_4.lean`, `Analysis/MeasureTheory/Section_1_3_5.lean`, `Analysis/MeasureTheory/Section_1_4_1.lean`
```markdown
# Lean formalization of _Analysis I_
The files in this directory contain a formalization of my text [_Analysis I_](https://terrytao.wordpress.com/books/analysis-i/) into [Lean](https://lean-lang.or
Portions of the text that were left as exercises to the reader are rendered in this translation as `sorry`s.  Readers are welcome to fork the repository here to
While the arrangement of definitions, theorems, and proofs here are closely paraphrasing the textbook, I am refraining from directly quoting material from the t
Much of the material in this text is duplicated in Lean's standard math library [Mathlib](https://leanprover-community.github.io/mathlib4_docs/), though with sl
In order to align the formalization with Mathlib conventions, a small number of technical changes have been made to some of the definitions as compared with the
- Sequences are indexed to start from zero rather than from one, as Mathlib has much more support for the 0-based natural numbers `ℕ` than the 1-based natural n
- Many operations that are left undefined in the text, such as division by zero, or taking the formal limit of a non-Cauchy sequence, are instead assigned a "ju
- The Chapter 2 natural numbers are constructed by an inductive type, rather than via a purely axiomatic approach.  However, the Peano Axioms are formalized in 
## Sections
- _Chapter 1: Introduction (not formalized)_
- Chapter 2: Starting at the beginning: the natural numbers
  - Section 2.1: The Peano axioms ([Verso page](https://teorth.github.io/analysis/Analysis/Section_2_1/)) ([Documentation](https://teorth.github.io/analysis/doc
  - Section 2.2: Addition ([Verso page](https://teorth.github.io/analysis/Analysis/Section_2_2/)) ([Documentation](https://teorth.github.io/analysis/docs/Analys
  - Section 2.3: Multiplication ([Verso page](https://teorth.github.io/analysis/Analysis/Section_2_3/)) ([Documentation](https://teorth.github.io/analysis/docs/
  - Chapter 2 epilogue: Isomorphism with the Mathlib natural numbers ([Verso page](https://teorth.github.io/analysis/Analysis/Section_2_epilogue/)) ([Documentat
- Chapter 3: Set theory
  - Section 3.1: Fundamentals ([Verso page](https://teorth.github.io/analysis/Analysis/Section_3_1/)) ([Documentation](https://teorth.github.io/analysis/docs/An
  - Section 3.2: Russell's paradox ([Verso page](https://teorth.github.io/analysis/Analysis/Section_3_2/)) ([Documentation](https://teorth.github.io/analysis/do
  - Section 3.3: Functions ([Verso page](https://teorth.github.io/analysis/Analysis/Section_3_3/)) ([Documentation](https://teorth.github.io/analysis/docs/Analy
  - Section 3.4: Images and inverse images ([Verso page](https://teorth.github.io/analysis/Analysis/Section_3_4/)) ([Documentation](https://teorth.github.io/ana
  - Section 3.5: Cartesian products ([Verso page](https://teorth.github.io/analysis/Analysis/Section_3_5/)) ([Documentation](https://teorth.github.io/analysis/d
  - Section 3.6: Cardinality of sets ([Verso page](https://teorth.github.io/analysis/Analysis/Section_3_6/)) ([Documentation](https://teorth.github.io/analysis/
  - Chapter 3 epilogue: Connections with ZFSet ([Verso page](https://teorth.github.io/analysis/Analysis/Section_3_epilogue/)) ([Documentation](https://teorth.gi
```

## `teorth/heegner-stark` (`e140477c`, `Lean`, 68 files, 203 KiB, fork=False)
**Description:** A formalization of the Heegner-Stark theorem, and the nonexistence of Landau-Siegel zeroes
**Key files (60 total, showing up to 25):** `Challenge.lean`, `LandauSiegel/Classify/Bridges.lean`, `LandauSiegel/Classify/ClassNumber.lean`, `LandauSiegel/Classify/EvenOrder.lean`, `LandauSiegel/Classify/Final.lean`, `LandauSiegel/Classify/Full.lean`, `LandauSiegel/Classify/GoalA.lean`, `LandauSiegel/Classify/MainEven.lean`, `LandauSiegel/Classify/MainOdds.lean`, `LandauSiegel/Classify/Minkowski.lean`, `LandauSiegel/Classify/OddOrder.lean`, `LandauSiegel/Classify/QField.lean`, `LandauSiegel/Classify/QuadInert.lean`, `LandauSiegel/Classify/Witness.lean`, `LandauSiegel/Classify/Witnesses.lean`, `LandauSiegel/Corollary8_4/Closure.lean`, `LandauSiegel/Corollary8_4/Complete.lean`, `LandauSiegel/Corollary8_4/GlobalTail.lean`, `LandauSiegel/Corollary8_4/LogSum.lean`, `LandauSiegel/Corollary8_4/PrimeTail.lean`, `LandauSiegel/Corollary8_4/Psi.lean`, `LandauSiegel/Corollary8_4/PsiInterface.lean`, `LandauSiegel/Corollary8_4/Reduction.lean`, `LandauSiegel/Corollary8_4/Tail.lean`, `LandauSiegel/Lattice.lean`
```markdown
# An explicit Mertens-type bound for inert primes, and the Heegner–Stark theorem, in Lean 4
This repository contains a Lean 4 / Mathlib formalization of three results:
1. an **explicit upper bound for the sum of `log p / p` over primes inert in a quadratic field**
   (Theorem 5.2 of the manuscript cited below);
2. the same bound with an **absolute, effective constant** (Theorem 5.1), the estimate which,
   by the classical argument recalled in the manuscript, rules out Landau–Siegel zeros;
3. the **Heegner–Stark theorem**: the imaginary quadratic fields of class number one are exactly
   those of discriminant `-3, -4, -7, -8, -11, -19, -43, -67, -163`.
The proofs follow closely the arguments of
> V. Blomer, B. Green, A. Pascadi, K. Pratt, L. Silberman and T. Tao,
> *The log-product formula method and Landau–Siegel zeros*, manuscript in preparation.
The manuscript is not yet public. This README will be updated with a reference once it is.
## The results
The statements of record are in [`Challenge.lean`](Challenge.lean), written using Mathlib
definitions only; the proofs are in [`Solution.lean`](Solution.lean), which derives each
statement from the library [`LandauSiegel/`](LandauSiegel). All logarithms are natural.
Throughout, `D ≠ 1` is a fundamental discriminant, i.e. the discriminant of a quadratic field
(Mathlib's `Int.IsFundamentalDiscr`, which also counts `D = 1`, so that case is excluded
explicitly). A prime `p` is *inert* in `ℚ(√D)` when the Kronecker symbol `(D/p)` equals `-1`. In
the Lean statements this is written out as `jacobiSym D p = -1` for odd `p`, and as
`D ≡ 3, 5 (mod 8)` for `p = 2`.
**Theorem 5.2 (`HeegnerStarkChallenge.inert_prime_sum_le_explicit`).** Let `N ≥ √|D|` be a
natural number, and put `s = √|D|`, `t = log N` and `m(x) = ∑_{p ≤ x} log p / p − log x`. Then
```text
```

## `teorth/sendov` (`1ddea92d`, `Lean`, 114 files, 748 KiB, fork=False)
**Open PRs:** `#4:Degree-uniform endgame and verified first-origin/centered ex`
**Key files (99 total, showing up to 25):** `Challenge.lean`, `Sendov.lean`, `Sendov/Analytic/Defect.lean`, `Sendov/Analytic/Jsum.lean`, `Sendov/Analytic/LowDegree.lean`, `Sendov/Analytic/Maclaurin.lean`, `Sendov/Analytic/Origin.lean`, `Sendov/Analytic/OriginExact.lean`, `Sendov/Analytic/Polar.lean`, `Sendov/Boundary.lean`, `Sendov/Common/Basic.lean`, `Sendov/Common/Chord.lean`, `Sendov/Common/Quadratic.lean`, `Sendov/Common/Rpow.lean`, `Sendov/Common/Sinh.lean`, `Sendov/Conjecture.lean`, `Sendov/Counterexample/Factor.lean`, `Sendov/Counterexample/Identities.lean`, `Sendov/Defs.lean`, `Sendov/FiniteRange/Batch.lean`, `Sendov/FiniteRange/Cover.lean`, `Sendov/FiniteRange/Degree10_11.lean`, `Sendov/FiniteRange/Degree12_13.lean`, `Sendov/FiniteRange/Degree14_15.lean`, `Sendov/FiniteRange/Degree16_18.lean`
```markdown
# Sendov's conjecture in Lean
A formalization of **Sendov's conjecture** and the **Phelps–Rodriguez conjecture**, in full
generality.
```lean
/-- Sendov's conjecture. -/
theorem Sendov.sendov {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hdeg : p.natDegree = n)
    (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {a : ℂ} (hpa : p.eval a = 0) :
    ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - a‖ ≤ 1
/-- The Phelps–Rodriguez conjecture. -/
theorem Sendov.phelps_rodriguez {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hdeg : p.natDegree = n)
    (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {a : ℂ} (hpa : p.eval a = 0) :
    (∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - a‖ < 1)
      ∨ (‖a‖ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ p = C c * (X ^ n - C (a ^ n)))
```
If every zero of a complex polynomial of degree `n ≥ 2` lies in the closed unit disk, then
every zero `a` has a critical point within distance `1` — and within distance *strictly* less
than `1`, unless `a` is on the unit circle and `p` is a scalar multiple of `zⁿ - aⁿ`.
The informal proof being formalized is
[*A digestion of the proof of Sendov's conjecture*](https://terrytao.wordpress.com/2026/08/12/a-digestion-of-the-proof-of-sendovs-conjecture/).
Both are in [`Sendov/Conjecture.lean`](Sendov/Conjecture.lean#L83), and both depend on
`propext`, `Classical.choice` and `Quot.sound` only.
[`Challenge.lean`](Challenge.lean) is the statement of record: 87 lines, importing only
Mathlib, declaring no definitions of its own. A reader who wants to check *what* has been
proved should read that file and need not read anything else.
```

## `teorth/erdosproblems` (`d8fd724e`, `Python`, 85 files, 22460 KiB, fork=False)
**Description:** A community database for the problems on the erdosproblems.com site
**Non-default branches:** `fc-formal-status-batch, revert-326-fix/887-lean-companion-comment, status-split`
**Open PRs:** `#582:Record the Lean proof link for Erdős problem 446 ; #581:Problem 506: record the no-three-collinear variant ; #580:Link Erdős problem 305 to OEIS A091834 and A111807 ; #578:Link Erdős problem 576 to OEIS A402951 ; #570:Update #742 (Murty–Simon conjecture): proved ; #562:Link the published Lean proofs of Erdős 20 and 114 ; #553:Mark 985 as proved ; #549:Link Erdős problem 700 to OEIS A402268 ; #479:Mark problem 620 as solved (arXiv 2607.16118) ; #366:Record Lean solution for Erdős Problem 593`
**Key files (62 total, showing up to 25):** `docs/app.js`, `docs/filters.js`, `docs/index.html`, `docs/styles.css`, `docs/theme-toggle.js`, `docs/url-state.js`, `docs/utils.js`, `scripts/binomial_S.py`, `scripts/cycle_sets.py`, `scripts/derive_status.py`, `scripts/equal_area_triangles.py`, `scripts/equal_lcm_triple_free.py`, `scripts/erdos_962.py`, `scripts/erdos_selfridge_chain.py`, `scripts/generate_readme.py`, `scripts/hypercube_ramsey.py`, `scripts/irreducible_coverings.py`, `scripts/lambda4_cubic.py`, `scripts/lower_bound_certificates.py`, `scripts/min_circles.py`, `scripts/minimal_unit_fraction_relation.py`, `scripts/multiplicative_sidon.py`, `scripts/nearby_divisor_pairs.py`, `scripts/oeis_cons_compare.py`, `scripts/oeis_false_match_traps.py`
```markdown
# Erdős problem database
**[Browse the interactive table](https://teorth.github.io/erdosproblems/)** - Sort, filter, and search all the problems in the database
A community database for the problems on the [erdosproblems.com](https://www.erdosproblems.com/) site.  We are particularly [seeking community contributions reg
The table below is auto-generated from the YAML file [data/problems.yaml](data/problems.yaml), which is the "ground truth" for this data as far as this reposito
- To propose changes, open a PR editing [data/problems.yaml](data/problems.yaml).
- See [CONTRIBUTING.md](CONTRIBUTING.md) for guidelines and field definitions.
For further discussion of this project, see [this blog post](https://terrytao.wordpress.com/2025/08/31/a-crowdsourced-project-to-link-up-erdosproblems-com-to-th
Several of the problems have received assistance from various AI tools.  A list of such assistance [can be found here](https://github.com/teorth/erdosproblems/w
## Progress
The progress chart is **frozen as of October 6, 2026** and is no longer shown here; it remains available as an image: [light](data/statistics_history_light.svg)
This is in accordance with the [policy changes announced at erdosproblems.com](https://www.erdosproblems.com/forum/thread/blog:9) on that date, under which that
The underlying data stays active: [data/statistics_history.csv](data/statistics_history.csv) continues to be updated as the database changes, so a current chart
## Table
Summary counts — how many problems are proved, open, formalized in Lean, linked to the OEIS, and so on — are on a separate page: **[Summary statistics](STATISTI
<!-- TABLE:START -->
| # | Prize | Status | Statement formalized | AI Attempts | OEIS | Tags | Comments |
|---|---|---|---|---|---|---|---|
| [1](https://www.erdosproblems.com/1) | $500 | disproved (Lean) | [yes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Erdos
| [2](https://www.erdosproblems.com/2) | $1000 | disproved (Lean) | [yes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Erdo
| [3](https://www.erdosproblems.com/3) | $5000 | open (Lean) | [yes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProb
| [4](https://www.erdosproblems.com/4) | $10000 | proved | [yes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems
| [5](https://www.erdosproblems.com/5) | no | open | [yes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/5.lea
| [6](https://www.erdosproblems.com/6) | $100 | proved (Lean) | [yes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosPro
| [7](https://www.erdosproblems.com/7) | $25 | verifiable | [yes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblem
```

## `teorth/tao-web` (`57d48bde`, `Wolfram Language`, 195 files, 15305 KiB, fork=False)
**Description:** Structured source of truth for Terence Tao's web content (book errata, rendered to GitHub Pages)
**Open PRs:** `#10:Add errata`
**Key files (63 total, showing up to 25):** `data/errata/an-introduction-to-measure-theory.yaml`, `data/errata/six-math-essentials.yaml`, `data/errata/solving-mathematical-problems-a-personal-perspective.yaml`, `data/errata/solving-mathematical-problems.yaml`, `data/errata/topics-in-random-matrix-theory.yaml`, `dev/grimoire/Grimoire/Nat.lean`, `scripts/build.py`, `scripts/gen_travel.py`, `scripts/import_wordpress.py`, `scripts/validate.py`, `static/apps/fundamental-theorem.html`, `static/apps/residue-theorem.html`, `static/apps/tools/leanblueprint_to_paperdiagram.py`, `static/papers/polymath8b/BddGapsSize6.pdf`, `static/papers/polymath8b/BddGapsSize6.tex`, `static/papers/polymath8b/DegreeOptimizer-2014-02-13-BiggerRegion5.nb`, `static/papers/polymath8b/DegreeOptimizer-2014-03-31-AdG1.nb`, `static/papers/polymath8b/DegreeOptimizer-2014-03-31-AdG2.nb`, `static/papers/polymath8b/JM/asymptotics-new.tex`, `static/papers/polymath8b/JM/asymptotics-old.tex`, `static/papers/polymath8b/JM/introduction-old.tex`, `static/papers/polymath8b/JM/introduction.tex`, `static/papers/polymath8b/JM/more-sieving-new.tex`, `static/papers/polymath8b/JM/more-sieving-old.tex`, `static/papers/polymath8b/JM/sieving-old.tex`
```markdown
# tao-web
The structured source of truth for [Terence Tao's](https://www.math.ucla.edu/~tao/)
web content — book errata, papers, CV, teaching, contact/policies, travel,
collaborative projects, and curated links. The data lives as YAML, is validated
against JSON Schema, and is rendered to a static site published at
**<https://teorth.github.io/tao-web/>** via GitHub Pages. The YAML is the ground
truth; the pages are generated (with AI assistance).
## Layout
```
data/<type>/*.yaml    # ground truth, one directory per content type
schema/*.schema.json  # the contract each data file must satisfy
scripts/validate.py   # validate all data against the schemas (CI gate)
scripts/build.py      # render YAML -> static HTML into site/
site/                 # generated output (gitignored; built in CI)
.github/workflows/    # validate + build + publish to Pages on push to main
```
## Content types
Each type is a directory under `data/` with a matching `schema/<type>.schema.json`
that documents every field:
| type       | what it holds                                                     |
|------------|-------------------------------------------------------------------|
| `errata`   | book bibliographic details and errata (one file per book)         |
| `papers`   | a searchable, tag-organized database of papers, short stories, …  |
| `cv`       | profile, bio, education, awards, service → bio + short/full CV     |
```

## `teorth/IEANTN` (`def116f2`, `Lean`, 1931 files, 8146 KiB, fork=False)
**Non-default branches:** `ci/derived-push, codex/rs75-psi-b23, derived/views, docs/buthe-lemma-3-sign, docs/ch2-band-limited, docs/citation-fixes, docs/define-node-statuses, docs/scope, feat/bridged-net-status, fix/check-receipts-online, fix/derived-views-test-on-windows, fix/dudekplattnumerics-v2-thresholds, fix/lifecycle-test-on-windows, fix/maintenance-detects-voided-receipts, fix/queue-waits-for-builds`
**Open PRs:** `#327:Docs and citation fixes from the #323 audit (no statement ch ; #326:Derive the b = 23 Rosser–Schoenfeld bound from Schoenfeld’s  ; #325:ZetaHadamard.v1: solution without the Hadamard product ; #324:ZetaZeroLocations.v1: solution (Garald1/zeta-zero-locations, ; #322:Clarify the Rosser–Schoenfeld citation in Büthe’s (1.10) ; #321:FKS2Numerics.v1: designate the verified theta-floor bridge ( ; #320:Solve LeanCertTheta.v1 with the kernel instead of native_dec ; #319:RosserYoheSchoenfeld.v1: trace what the 1968 computation res ; #318:Detect source changes during fingerprint computation ; #290:Add WeilExplicitFormula.v1 and ZetaGoodHeights.v1, with solu`
**Key files (1361 total, showing up to 25):** `IEANTN.lean`, `IEANTN/Bridges.lean`, `IEANTN/Bridges/ButheNumerics/V2ToV1.lean`, `IEANTN/Bridges/ChebyshevNumerics/FromEquation335.lean`, `IEANTN/Bridges/ChebyshevNumerics/V2FromEquation335.lean`, `IEANTN/Bridges/DudekPlatt/V4ToV1.lean`, `IEANTN/Bridges/DudekPlattNumerics/V4ToV3.lean`, `IEANTN/Bridges/FKS/ClassicalToAllX.lean`, `IEANTN/Bridges/FKS/Rescaling.lean`, `IEANTN/Bridges/FKS/ThresholdTwo.lean`, `IEANTN/Bridges/FKS2Numerics/PiFloor.lean`, `IEANTN/Bridges/FKS2Numerics/ThetaFloor.lean`, `IEANTN/Bridges/Lcm/V2ToV1.lean`, `IEANTN/Bridges/Platt/P2015ToRosserYoheSchoenfeld.lean`, `IEANTN/Bridges/Platt/P2017ToP2015.lean`, `IEANTN/Bridges/Platt/P2017ToWedeniwski.lean`, `IEANTN/Bridges/RosserSchoenfeld/ToClassical.lean`, `IEANTN/Bridges/Saouter1998/V2ToV1.lean`, `IEANTN/Bridges/ZetaZeroLocations/ToLowZeroes.lean`, `IEANTN/Nodes.lean`, `IEANTN/Nodes/BKLNW/v1/Challenge.lean`, `IEANTN/Nodes/BKLNW/v1/Conclusions.lean`, `IEANTN/Nodes/BKLNW/v1/Tables.lean`, `IEANTN/Nodes/BKLNW/v2/Challenge.lean`, `IEANTN/Nodes/BKLNW/v2/Conclusions.lean`
```markdown
# IEANTN
The **Integrated Explicit Analytic Number Theory Network**: a graph of claims about explicit
analytic number theory, together with a record of how well each one is justified.
Explicit analytic number theory is a field of long dependency chains. A bound on `π(x)` rests on a
bound on `ψ(x)`, which rests on a zero-free region, which rests on a numerical verification of the
Riemann hypothesis to some height — and in the published literature those dependencies are recorded
only in prose, if at all. Some links are fully rigorous, some rest on very large computations, and
some rest on claims a paper states without proof.
This repository records that structure explicitly. Each **node** makes a mathematical claim,
declares what it assumes, and carries evidence for the step from its assumptions to its claim. The
evidence may be a Lean proof checked by [Comparator](https://github.com/leanprover/comparator), a
numerical computation, or a citation. The goal is not that everything is certain — it is that **for
any result you can read off exactly what it rests on and how good that evidence is.**
## Scope
**Contributions anywhere in explicit analytic number theory are welcome**, subject to two
conditions:
1. **The claim is tied to an accepted result in the literature** — published, or available as a
   preprint. A node records a claim *someone else has already made and stood behind*; the
   repository's job is to say what that claim rests on and how good the evidence is, not to
   adjudicate new mathematics. Original work is welcome in the *proofs* — a Lean solution may take
   any correct route it likes, and often a better one than the paper's — but the statement itself
   needs a citation.
   Faithfulness is required of a source's **conclusions**, not of its internal lemmas: a node
   stating a paper's results must state them as printed, while justifications and the paper's
```

## `teorth/estimates` (`1dfdd683`, `JavaScript`, 125 files, 8571 KiB, fork=False)
**Description:** Code to automatically prove or verify estimates in analysis
**Key files (37 total, showing up to 25):** `docs/asymptotic.md`, `docs/exercises.md`, `docs/lemmas.md`, `docs/linprog.md`, `docs/littlewood_paley.md`, `docs/navigation.md`, `docs/tactics.md`, `docs/tactics/linarith.md`, `docs/tactics/propositional.md`, `docs/tactics/simplification.md`, `docs/tactics/substitution.md`, `src/estimates/__init__.py`, `src/estimates/basic.py`, `src/estimates/bounded.py`, `src/estimates/lemma.py`, `src/estimates/linarith.py`, `src/estimates/linprog.py`, `src/estimates/littlewood_paley.py`, `src/estimates/log_linarith.py`, `src/estimates/main.py`, `src/estimates/order_of_magnitude.py`, `src/estimates/proofassistant.py`, `src/estimates/proofstate.py`, `src/estimates/prooftree.py`, `src/estimates/proposition.py`
```markdown
# A mathematical proof assistant (Version 2.0)
This project aims to develop (in Python) a lightweight proof assistant that is substantially less powerful than full proof assistants such as Lean, Isabelle or 
## Documentation links (current version)
- [A blog post describing the project](https://terrytao.wordpress.com/2025/05/09/a-tool-to-verify-estimates-ii-a-flexible-proof-assistant/) - Terence Tao - May 
- [List of tactics](docs/tactics.md)
- [List of exercises and examples](docs/exercises.md)
- [List of navigation tools](docs/navigation.md)
- [Linear programming code](docs/linprog.md)
- [Implementation details for asymptotic orders of magnitude](docs/asymptotic.md)
- [Some support for Littlewood-Paley type frequency estimation](docs/littlewood_paley.md)
- [List of lemmas](docs/lemmas.md)
- [Instructions for contributors](CONTRIBUTING.md)
## Older versions and posts
- [Original blog post explaining the project](https://terrytao.wordpress.com/2025/05/01/a-proof-of-concept-tool-to-verify-estimates/) - Terence Tao, May 1 2025
    - A [companion post](https://terrytao.wordpress.com/2025/05/04/orders-of-infinity/) on the algebraic structure of orders of infinity - Terence Tao - May 4 2
## Getting started
Install [`uv`](https://docs.astral.sh/uv/) - this will take care
of managing dependencies, and will install Python for you as needed:
```console
# On macOS and Linux.
curl -LsSf https://astral.sh/uv/install.sh | sh
```
```console
# On Windows.
```

## `teorth/expdb` (`e5010ca1`, `Lean`, 178 files, 7247 KiB, fork=False)
**Description:** Exponent pair database
**Non-default branches:** `auto-update/patch-0bni6wt, auto-update/patch-1q2ioa6, auto-update/patch-5icbejp, auto-update/patch-6oy66ma, auto-update/patch-19xsp2r, auto-update/patch-839eude, auto-update/patch-a9xx729, auto-update/patch-d1vh97v, auto-update/patch-eb3f9vl, auto-update/patch-ewgwrzh, auto-update/patch-flqedjt, auto-update/patch-itfd0ki, auto-update/patch-jdll2g3, auto-update/patch-jh79a83, auto-update/patch-jn97u3p`
**Key files (131 total, showing up to 25):** `Expdb.lean`, `Expdb/Basic/Asymptotics.lean`, `Expdb/Basic/AutomaticUniformity.lean`, `Expdb/Basic/Definitions.lean`, `Expdb/Basic/DerivativeAsymptotics.lean`, `Expdb/Basic/PowerAsymptotics.lean`, `Expdb/ExponentialSums/AProcess.lean`, `Expdb/ExponentialSums/BProcess.lean`, `Expdb/ExponentialSums/DifferencePhase.lean`, `Expdb/ExponentialSums/Differencing.lean`, `Expdb/ExponentialSums/DualPhase.lean`, `Expdb/ExponentialSums/ExponentPairs.lean`, `Expdb/ExponentialSums/ExponentPairsNonAsymptotic.lean`, `Expdb/ExponentialSums/ExponentSumGrowth.lean`, `Expdb/ExponentialSums/ExponentSumGrowthBounds.lean`, `Expdb/ExponentialSums/ExponentSumGrowthLiterature.lean`, `Expdb/ExponentialSums/ExponentSumGrowthNonAsymptotic.lean`, `Expdb/ExponentialSums/ExponentialSumTransformation.lean`, `Expdb/ExponentialSums/FixedExponentialSum.lean`, `Expdb/ExponentialSums/LogPhase.lean`, `Expdb/ExponentialSums/OscillatoryBounds.lean`, `Expdb/ExponentialSums/PhaseExtension.lean`, `Expdb/ExponentialSums/PhaseFunctions.lean`, `Expdb/ExponentialSums/ScaleTransfer.lean`, `Expdb/ExponentialSums/SmoothCompletion.lean`
```markdown
# Analytic Number Theory Exponent Database
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![Code Style: Black](https://img.shields.io/badge/Code%20Style-Black-000000.svg)](https://github.com/psf/black)
This is the repository for the Analytic Number Theory Exponent Database (ANTEDB), an ongoing project to systematically record known theorems for various exponen
This is intended to be a living database; additional corrections, updates, and contributions to the ANTEDB are welcome.  Instructions for contributors can be [f
- [Main web page](https://teorth.github.io/expdb/) for this project.
- [Web blueprint](https://teorth.github.io/expdb/blueprint/), containing a human-readable version of the database that is accessible online (see also the [intro
- [Dependency graph](https://teorth.github.io/expdb/blueprint/dep_graph_document.html) of the theorems in the database.
- [PDF form of blueprint](https://teorth.github.io/expdb/blueprint.pdf), a downloadable, human-readable version of the database stored as a single file.
- [Python code repository](https://github.com/teorth/expdb/tree/main/blueprint/src/python), containing a programmable version of this database and various optim
## External links
- T. Tao, T. Trudgian, A. Yang, "[New exponent pairs, zero density estimates, and zero additive energy estimates: a systematic approach](https://arxiv.org/abs/2
- [A blog post](https://terrytao.wordpress.com/2025/01/28/new-exponent-pairs-zero-density-estimates-and-zero-additive-energy-estimates-a-systematic-approach/) b
- [Mathbases](https://github.com/MathBases/MathBases) - A directory of math databases (including this one)
## Python database and proof automation
Each theorem and conjecture in the database is represented both in [natural language](https://teorth.github.io/expdb/blueprint/intro-chapter.html) and also in P
```math
N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma) + o(1)}\qquad (1/2 \le \sigma \le 1, T \to \infty)
```
is represented as a `Hypothesis` in `literature`, and can be retrieved using
```
import literature
h = literature.find_hypothesis(hypothesis_type="Zero density estimate", keywords="Ingham")
print("Hypothesis name:", h)
```

## `teorth/equational_theories` (`02b063b6`, `Lean`, 2512 files, 165370 KiB, fork=False)
**Description:** A project to map out the relations between different equational theories of Magmas.
**Non-default branches:** `auto-update/patch-s4dwytp, blueprint, contributions_shreyas, hard, joachim/all4x4lean, joachim/fix-widget, joachim/imp-graph-correct, joachim/nix-shell, joachim/no-egg, joachim/rsimp2, joachim/update-prune, joachim/z6plus, lean4checker, pitmonticone/bump_v4.15.0-rc1, pitmonticone/docbuild`
**Open PRs:** `#1534:commentary: Equation 5093 is an Austin law (infinite models `
**Key files (1472 total, showing up to 25):** `blueprint/src/chapter/1323.tex`, `blueprint/src/chapter/1516.tex`, `blueprint/src/chapter/1729.tex`, `blueprint/src/chapter/677.tex`, `blueprint/src/chapter/854.tex`, `blueprint/src/chapter/906.tex`, `blueprint/src/chapter/abstract_nonsense.tex`, `blueprint/src/chapter/all_small_magmas.tex`, `blueprint/src/chapter/cohomology.tex`, `blueprint/src/chapter/constant.tex`, `blueprint/src/chapter/counterexamples.tex`, `blueprint/src/chapter/egraphs.tex`, `blueprint/src/chapter/equation_search.tex`, `blueprint/src/chapter/equations.tex`, `blueprint/src/chapter/general_implications.tex`, `blueprint/src/chapter/hard.tex`, `blueprint/src/chapter/implications.tex`, `blueprint/src/chapter/infinite_magma_constructions.tex`, `blueprint/src/chapter/infinite_models.tex`, `blueprint/src/chapter/intro.tex`, `blueprint/src/chapter/metatheorems_from_invariants.tex`, `blueprint/src/chapter/order_5.tex`, `blueprint/src/chapter/rewriting.tex`, `blueprint/src/chapter/simple_rewrites.tex`, `blueprint/src/chapter/trivial_auto.tex`
```markdown
# Equational theories project
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![Code Style: Black](https://img.shields.io/badge/Code%20Style-Black-000000.svg)](https://github.com/psf/black)
[![Website](https://img.shields.io/badge/Website-Ready-green)](https://teorth.github.io/equational_theories/)
[![Documentation](https://img.shields.io/badge/Documentation-Passing-green)](https://teorth.github.io/equational_theories/docs/)
[![Blueprint](https://img.shields.io/badge/Blueprint-WIP-blue)](https://teorth.github.io/equational_theories/blueprint/)
[![Progress](https://teorth.github.io/equational_theories/dashboard/progress_badge.svg)](https://teorth.github.io/equational_theories/dashboard/)
[![Paper](https://img.shields.io/badge/Paper-WIP-blue)](https://teorth.github.io/equational_theories/paper.pdf)
[![Zulip Channel](https://img.shields.io/badge/Zulip_Channel-Join-blue)](https://leanprover.zulipchat.com/#narrow/stream/458659-Equational)
![Hasse diagram of selected equations](https://github.com/teorth/equational_theories/blob/main/images/subgraph.png?raw=true)
The purpose of this project, launched on Sep 25, 2024, is to explore the space of equational theories of [magmas](https://en.wikipedia.org/wiki/Magma_(algebra))
involving at most four magma operations, up to symmetry and relabeling (here is the list [in Lean](https://github.com/teorth/equational_theories/tree/main/equat
We will accumulate both "proven" and "conjectured" implications and anti-implications: proven assertions will be verified in the proof assistant language [Lean]
Some selected equations of interest are listed [here](https://github.com/teorth/equational_theories/tree/main/equational_theories/Equations/Basic.lean) (in Lean
- [Equation 1](https://teorth.github.io/equational_theories/implications/?1): `x = x`.  The trivial law.
- [Equation 2](https://teorth.github.io/equational_theories/implications/?2): `x = y`.  The singleton law.
- [Equation 43](https://teorth.github.io/equational_theories/implications/?43): `x ◇ y = y ◇ x`.  The commutative law.
- [Equation 46](https://teorth.github.io/equational_theories/implications/?46): `x ◇ y = z ◇ w`.  The constant law.
- [Equation 4512](https://teorth.github.io/equational_theories/implications/?4512): `x ◇ (y ◇ z) = (x ◇ y) ◇ z`.  The associative law.
[Here is a tour](https://github.com/teorth/equational_theories/wiki/Tour-of-selected-equations) of several selected equations, including the ones above.
Current statistics and data files, updated automatically:
- [dashboard](https://teorth.github.io/equational_theories/dashboard/)
Current visualizations, updated automatically:
- [Equation Explorer](https://teorth.github.io/equational_theories/implications) is a tool for exploring the graph of equation implications.
```

## `teorth/QED` (`66748025`, `-`, 11 files, 761 KiB, fork=False)
**Description:** Repository for the QED interactive text and possible extensions
**Key files (7 total, showing up to 25):** `docs/QED.html`, `docs/classes.txt`, `docs/index.html`, `docs/js/gui.js`, `docs/js/logic.js`, `docs/js/main.js`, `docs/main.css`
```markdown
# QED
Repository for the QED interactive text and possible extensions
Try the latest version at: <https://teorth.github.io/QED/>
This project was initially created by Terence Tao and released on July 28,
2018 at http://www.math.ucla.edu/~tao/QED/QED.html (old version). On Aug 21,
2018, the project was uploaded to GitHub in order to open up the project to
other coders.
## File Structure
The source code is stored in the [`docs`](docs) folder (to permit
[auto-deploying the code using GitHub Pages][github-publishing]). It consists
of these main files:
1. [`index.html`](docs/index.html) - the web page for the text.
2. [`main.css`](docs/main.css) - CSS stylesheet.
3. JavaScript ([`docs/js`](docs/js) folder)
   * [`logic.js`](docs/js/logic.js) - the code for the logical elements of the
     text (terms, operators, sentences, contexts, etc.). The most complex
     portion of the code is probably the matching algorithms that look for
     all the possible deductions that can be made from selected sentences
     given the laws available.
   * [`gui.js`](docs/js/gui.js) - code for buttons, boxes, and other GUI
     elements.
   * [`main.js`](docs/js/main.js) - mainly loads the content (exercises, notes,
     solutions, etc) into the HTML document.
In addition there is a text file at [`classes.txt`](docs/classes.txt) that
```

## `teorth/pfr` (`e41b4816`, `Lean`, 125 files, 6070 KiB, fork=False)
**Description:** Repository for formalization of the Polynomial Freiman Ruzsa conjecture (and related results)
**Key files (96 total, showing up to 25):** `PFR.lean`, `PFR/ApproxHomPFR.lean`, `PFR/BoundingMutual.lean`, `PFR/Endgame.lean`, `PFR/EntropyPFR.lean`, `PFR/Examples.lean`, `PFR/Fibring.lean`, `PFR/FirstEstimate.lean`, `PFR/ForMathlib/AffineSpaceDim.lean`, `PFR/ForMathlib/ConditionalIndependence.lean`, `PFR/ForMathlib/Entropy/Basic.lean`, `PFR/ForMathlib/Entropy/Group.lean`, `PFR/ForMathlib/Entropy/Kernel/Basic.lean`, `PFR/ForMathlib/Entropy/Kernel/Group.lean`, `PFR/ForMathlib/Entropy/Kernel/MutualInfo.lean`, `PFR/ForMathlib/Entropy/Kernel/RuzsaDist.lean`, `PFR/ForMathlib/Entropy/Measure.lean`, `PFR/ForMathlib/Entropy/RuzsaDist.lean`, `PFR/ForMathlib/Entropy/RuzsaSetDist.lean`, `PFR/ForMathlib/FiniteRange/ConditionalProbability.lean`, `PFR/ForMathlib/FiniteRange/Defs.lean`, `PFR/ForMathlib/FiniteRange/IdentDistrib.lean`, `PFR/ForMathlib/FourVariables.lean`, `PFR/ForMathlib/Pair.lean`, `PFR/ForMathlib/ThreeVariables.lean`
```markdown
# The Polynomial Freiman-Ruzsa Conjecture
[![GitHub CI](https://github.com/teorth/pfr/actions/workflows/push.yml/badge.svg)](https://github.com/teorth/pfr/actions/workflows/push.yml)
[![Gitpod Ready-to-Code](https://img.shields.io/badge/Gitpod-ready--to--code-blue?logo=gitpod)](https://gitpod.io/#https://github.com/teorth/pfr)
The original purpose of this repository is to hold a Lean4 formalization of [the proof of the Polynomial Freiman-Ruzsa (PFR) conjecture](https://arxiv.org/abs/2
After the primary purpose of the project was completed, a second stage of the project developed several consequences of PFR, as well as an argument of Jyun-Jie 
Currently, the project is obtaining an extension of PFR to other bounded torsion groups, as well as formalizing a further refinement of Jyun-Jie Liao that impro
* [Discussion of the project on Zulip](https://leanprover.zulipchat.com/#narrow/stream/412902-Polynomial-Freiman-Ruzsa-conjecture)
* [Blueprint of the proof](https://teorth.github.io/pfr/blueprint)
* [Documentation of the methods](https://teorth.github.io/pfr/docs)
* [A quick "tour" of the project](https://terrytao.wordpress.com/2023/11/18/formalizing-the-proof-of-pfr-in-lean4-using-blueprint-a-short-tour)
* [Some example Lean code to illustrate the results in the project](https://github.com/teorth/pfr/blob/master/PFR/Examples.lean)
## Build the Lean files
To build the Lean files of this project, you need to have a working version of Lean.
See [the installation instructions](https://leanprover-community.github.io/get_started.html) (under Regular install).
To build the project, run `lake exe cache get` and then `lake build`.
## Build the blueprint
See instructions at <https://github.com/PatrickMassot/leanblueprint/>.
## Moving material to mathlib
As the first two phases of the project are completed, we are currently working towards stabilising the new results and contributing them to mathlib.
## Palomar registration
[`PFRPalomar/Challenge.lean`](PFRPalomar/Challenge.lean) states, in Lean-core-and-Mathlib
terms only, the six headline theorems of the three source papers, and
[`PFRPalomar/Solution.lean`](PFRPalomar/Solution.lean) proves each of them from the
corresponding result in `PFR/`. The pair is the [Palomar](https://palomar-registry.org)
```

## `teorth/teorth.github.io` (`23ef7492`, `HTML`, 3 files, 1 KiB, fork=False)
**Description:** Web page for exponent pair database
```markdown
# teorth.github.io
Web page for exponent pair database
```

## `teorth/mathlib4` (`71a80585`, `Lean`, 9240 files, 445772 KiB, fork=True)
**Description:** The math library of Lean 4
**Non-default branches:** `Archived-Riemann-Stieltjes, Stieltjes, chebyshev-abel-sum-inequality, contdiff-smooth-urysohn, deriv-inv-log, digamma-real-asymptotics, fourierdecay, gamma-deriv-integral, lfunction-left-halfplane-nonvanishing, log-sum-bounds, mertens-construction, mertens-first-theorem, mertens-pnt, mertens-second-theorem, mertens-weight`
**Key files (9115 total, showing up to 25):** `.github/actions/get-mathlib-ci/README.md`, `.github/actions/get-mathlib-ci/action.yml`, `.github/workflows/validate_mathlib_ci_paths.yml`, `Archive.lean`, `Archive/Arithcc.lean`, `Archive/Examples/Eisenstein.lean`, `Archive/Examples/IfNormalization/Result.lean`, `Archive/Examples/IfNormalization/Statement.lean`, `Archive/Examples/IfNormalization/WithoutAesop.lean`, `Archive/Examples/Kuratowski.lean`, `Archive/Examples/MersennePrimes.lean`, `Archive/Examples/PropEncodable.lean`, `Archive/Hairer.lean`, `Archive/Imo/Imo1959Q1.lean`, `Archive/Imo/Imo1959Q2.lean`, `Archive/Imo/Imo1960Q1.lean`, `Archive/Imo/Imo1960Q2.lean`, `Archive/Imo/Imo1961Q3.lean`, `Archive/Imo/Imo1962Q1.lean`, `Archive/Imo/Imo1962Q4.lean`, `Archive/Imo/Imo1963Q5.lean`, `Archive/Imo/Imo1964Q1.lean`, `Archive/Imo/Imo1969Q1.lean`, `Archive/Imo/Imo1972Q5.lean`, `Archive/Imo/Imo1975Q1.lean`
```markdown
# mathlib4
![GitHub CI](https://github.com/leanprover-community/mathlib4/actions/workflows/build.yml/badge.svg?branch=master)
[![Bors enabled](https://raw.githubusercontent.com/bors-ng/bors-ng.github.io/refs/heads/master/images/badge_small.svg)](https://mathlib-bors-ca18eefec4cb.heroku
[![project chat](https://img.shields.io/badge/zulip-join_chat-brightgreen.svg)](https://leanprover.zulipchat.com)
[![Gitpod Ready-to-Code](https://img.shields.io/badge/Gitpod-ready--to--code-blue?logo=gitpod)](https://gitpod.io/#https://github.com/leanprover-community/mathl
[Mathlib](https://leanprover-community.github.io) is a user maintained library for the [Lean theorem prover](https://leanprover.github.io).
It contains both programming infrastructure and mathematics,
as well as tactics that use the former and allow to develop the latter.
## Installation
You can find detailed instructions to install Lean, mathlib, and supporting tools on [our website](https://leanprover-community.github.io/get_started.html).
Alternatively, click on one of the buttons below to open a GitHub Codespace or a Gitpod workspace containing the project.
[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/leanprover-community/mathlib4)
[![Open in Gitpod](https://gitpod.io/button/open-in-gitpod.svg)](https://gitpod.io/#https://github.com/leanprover-community/mathlib4)
## Using `mathlib4` as a dependency
Please refer to
[https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency](https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a
## Experimenting
Got everything installed? Why not start with the [tutorial project](https://leanprover-community.github.io/install/project.html)?
For more pointers, see [Learning Lean](https://leanprover-community.github.io/learn.html).
## Documentation
Besides the installation guides above and [Lean's general
documentation](https://docs.lean-lang.org/lean4/doc/), the documentation
of mathlib consists of:
- [The mathlib4 docs](https://leanprover-community.github.io/mathlib4_docs/index.html): documentation [generated
```

## `teorth/oai-math-revised` (`294a7fb1`, `-`, 57709 files, 817319 KiB, fork=True)
**Description:** Math is of the people, by the people, and for the people, and we will cite the people.
**Non-default branches:** `siegel-zero-expositions, siegel-zero-expositions-2, siegel-zero-expositions-3`
**Key files (57290 total, showing up to 25):** `lean/ComparatorChallenges/AbhyankarSathaye.lean`, `lean/ComparatorChallenges/AffineBernstein.lean`, `lean/ComparatorChallenges/AlgorithmicThinTrees.lean`, `lean/ComparatorChallenges/AmplitudeDamping.lean`, `lean/ComparatorChallenges/ArnoldCounterexample.lean`, `lean/ComparatorChallenges/ArtinCAT0.lean`, `lean/ComparatorChallenges/ArtinParabolicIntersections.lean`, `lean/ComparatorChallenges/AsymptoticallyMinimalLittlewood.lean`, `lean/ComparatorChallenges/AtomicGaussian.lean`, `lean/ComparatorChallenges/AuslanderReiten.lean`, `lean/ComparatorChallenges/BackwardIntertwiners.lean`, `lean/ComparatorChallenges/BalancedBoxRouting.lean`, `lean/ComparatorChallenges/BalancedRyser.lean`, `lean/ComparatorChallenges/BalancedThreeStack.lean`, `lean/ComparatorChallenges/BallPacking.lean`, `lean/ComparatorChallenges/BallPackingNecessity.lean`, `lean/ComparatorChallenges/BarnetteHamiltonian.lean`, `lean/ComparatorChallenges/BassTorsionFree.lean`, `lean/ComparatorChallenges/BassTrace.lean`, `lean/ComparatorChallenges/BenjaminiSchramm.lean`, `lean/ComparatorChallenges/BernoulliNonflatInSeven.lean`, `lean/ComparatorChallenges/BiholderTransport.lean`, `lean/ComparatorChallenges/BinPackingGap.lean`, `lean/ComparatorChallenges/BinaryEditLower.lean`, `lean/ComparatorChallenges/BinaryMatching.lean`
```markdown
# What this is and how to contribute
OpenAI's math write-ups can be difficult to understand and can have incomplete citations. This repo seeks to be an inclusive effort to improve these write-ups. 
To contribute:
1. [Fork](https://docs.github.com/en/pull-requests/how-tos/work-with-forks/fork-a-repo) this repo.
2. Make commits to your forked repo.
3. [Submit a pull request](https://docs.github.com/en/pull-requests/how-tos/create-pull-requests/creating-a-pull-request-from-a-fork?utm_source=chatgpt.com).
It is preferred you edit the TeX directly and compile it to `article.pdf` in subfolders of [`preprints/`](https://github.com/mathcommunity/oai-math-revised/tree
Note you do not have to doxx to contribute; you can sign up for an alt GitHub handle. All submissions will be reviewed.
## Original OAI readme
This repository contains mathematical manuscripts and supporting proof artifacts produced by an internal OpenAI model.
As part of model development, we evaluate our models on open research problems. We expanded these evaluations after performance on our existing mathematical eva
This collection includes results at different stages of verification. Not all have accompanying Lean formalizations. We will continue to update this repository 
Some of the unformalized results could have issues. We will endeavor to fix any such issues quickly.
We are also exploring community-hosted repositories for these materials.
### Navigating the collection
The current catalogue contains 719 manuscripts organized into 372 families. A family groups related papers, which may include a principal result, companion argu
- Start with the [overview](overview.pdf) for descriptions of the families.
- Use the [manuscript map](CONTENTS.md) to find individual papers and their supporting materials.
- The [`preprints/`](preprints/) directory contains PDFs, source files, and manuscript-specific citation and build instructions.
- The [Lean library](lean/README.md) and [formalization catalogue](lean/formalization.yaml) describe the available formal proofs, their associated papers, and v
- Updates to the repo are described in the [history](history.md).
#### Reasoning summaries
We are also releasing abridged summaries of the model's reasoning, covering the following results:
| Family | Subject |
```

## `teorth/PalomarWeb` (`67c04961`, `-`, 25 files, 933 KiB, fork=True)
**Description:** Static human-facing explorer for the Palomar database
**Non-default branches:** `about-ai-generated-submissions, about-axioms, about-comments, about-disagreeing-with-review, about-lean-mathlib-updates, about-not-a-repository, about-other-lean-efforts, about-repository-hosting, agent/challenge-surface, agent/classification-filter, agent/faq-pr, agent/issue-5-web, agent/issue-12-web, agent/statement-dependencies, agent/version-history-current`
**Open PRs:** `#1:fix: treat IPv4-mapped IPv6 addresses as loopback`
**Key files (2 total, showing up to 25):** `tests/fixture_server.py`, `tests/site.spec.js`
```markdown
# Palomar Web
The read-only human view of
[`kim-em/PalomarDatabase`](https://github.com/kim-em/PalomarDatabase).
The site is static and deployed with GitHub Pages. It fetches `index.json` and
entry records directly from the database repository at runtime, so publishing a
database PR does not require a coordinated website deployment or a server.
Registry cards display arXiv and MSC2020 classifications, and the toolbar can
filter the current records by either taxonomy.
Local preview:
```bash
python -m http.server 8000
```
Then open <http://localhost:8000>. Override the database endpoint for a fixture
served from that development origin with `?database=/fixtures/index.json`. The
matching render tree is resolved beside the fixture by default; use
`&render-base=/fixtures/render-root/` to override it. These overrides are
honored only when the site itself runs on localhost or another loopback address.
The deployed site always reads the canonical database and render origins.
Entry pages embed a rendered Challenge when the comparator names exactly one
declaration and `Challenge.lean` is at most 100 lines and 32 KiB. Larger
Challenges link to a dedicated rendered view. The pinned GitHub source link is
always present. Rendered HTML is loaded in a fixed-height iframe with
`sandbox="allow-scripts"` (deliberately without `allow-same-origin`) and no
referrer.
```

## `teorth/estimate_tools` (`5e96894c`, `Lean`, 52 files, 879 KiB, fork=False)
**Key files (28 total, showing up to 25):** `EstimateTools.lean`, `EstimateTools/Basic.lean`, `EstimateTools/Order.lean`, `EstimateTools/OrderOfMagnitude.lean`, `EstimateTools/analysis/Section_2_1.lean`, `EstimateTools/analysis/Section_2_2.lean`, `EstimateTools/analysis/Section_2_3.lean`, `EstimateTools/analysis/Section_2_epilogue.lean`, `EstimateTools/analysis/Section_3_1.lean`, `EstimateTools/analysis/Section_4_1.lean`, `EstimateTools/deprecated/OrderOfMagnitude.lean`, `EstimateTools/test/650_448.lean`, `EstimateTools/test/claude.lean`, `EstimateTools/test/equational.lean`, `EstimateTools/test/first informal proof.txt`, `EstimateTools/test/limits.lean`, `EstimateTools/test/o4-mini-high.lean`, `EstimateTools/test/second informal proof.txt`, `blueprint/src/chapter/intro.tex`, `blueprint/src/chapter/order_of_magnitude.tex`, `blueprint/src/content.tex`, `blueprint/src/macros/common.tex`, `blueprint/src/macros/print.tex`, `blueprint/src/macros/web.tex`, `blueprint/src/print.tex`
```markdown
# Lean formalization of asymptotic estimates
Will set up the theory of totally ordered real vector spaces, and the ultraproduct construction to correspond this with asymptotic estimates.  Then, develop met
- [Web page](https://teorth.github.io/estimate_tools/)
    - [Blueprint](https://teorth.github.io/estimate_tools/blueprint/)
    - [Documentation](https://teorth.github.io/estimate_tools/docs/)
- [Blog post](https://terrytao.wordpress.com/2025/05/01/a-proof-of-concept-tool-to-verify-estimates/)
```

## `teorth/erdos-guy-selfridge` (`978e4802`, `TeX`, 1626 files, 54518 KiB, fork=False)
**Description:** Project to verify the Guy-Selfridge conjectures
**Non-default branches:** `Sec-4-5-etc, SmallOpts, contrib-uhrm, dual-weights, fix-tbl-3, kevinventullo-patch-1, linprog-edits, lp-floor, lp-large, lp-large-ub, lp-low-range, lp-res-40k, mojo-code, revert-105-patch-3, revert-106-logfix`
**Key files (48 total, showing up to 25):** `LaTeX/notes.tex`, `LaTeX/original paper/erdos-391_improv.tex`, `src/dnup/data.py`, `src/dnup/one_fourth.py`, `src/dnup/two_sevenths.py`, `src/dnup/verify.py`, `src/from_medium_to_large/RangeOfValues.cpp`, `src/from_medium_to_large/RangeOfValuesNoMaps.cpp`, `src/from_medium_to_large/RangeOfValuesNoMapsUsingPi.cpp`, `src/from_medium_to_large/RangeOfValuesUsingPi.cpp`, `src/linprog/bound_crossover.py`, `src/linprog/bounding_data.py`, `src/linprog/facfac.py`, `src/linprog/find_crossover.py`, `src/linprog/mass_check.py`, `src/linprog/smoothfac.py`, `src/linprog/validate.py`, `src/mojo/smoothfac.tex`, `src/python/New paper figures/crossover_plot.py`, `src/python/New paper figures/distance_to_smooth.py`, `src/python/New paper figures/figure_3_variant.py`, `src/python/New paper figures/figure_5_new.py`, `src/python/New paper figures/histogram.py`, `src/python/New paper figures/lin_prog_bounds.py`, `src/python/New paper figures/longplot.py`
```markdown
# Verifying the Guy-Selfridge conjecture
For a natural number $N$, let $t(N)$ be the largest number such that $N!$ can be factored into $N$ integer factors, each of which is at least $t(N)$.  It is kno
where $c_0 := \frac{1}{e} \int_0^1 \left \lfloor \frac{1}{x} \right\rfloor \log \left( ex \left \lceil \frac{1}{ex} \right\rceil \right)\ dx = 0.304419010\dots,
answering a question of [Erdős and Graham](https://www.erdosproblems.com/391).  Here $c_1$ is the explicit constant $c_1 := c^\prime_1 + c_0 {c_1}^{\prime\prime
Here is a graph of the integral defining $c_0$:
![The integral determining $c_0$.](LaTeX/original%20paper/integ.png)
And here is a plot of $t(N)/N$ against some comparators for $N \leq 79$:
![Plot of $t(N)$ and comparators for $N \leq 79$](LaTeX/original%20paper/plot.png)
Here is an extension of that image to $N \leq 200$:
![Plot of $t(N)$ and comparators for $N \leq 200$](LaTeX/newplot_200.png)
A view of $80 \leq N \leq 599$:
![Plot of $t(N)$ and comparators for $80 \leq N \leq 599$](LaTeX/newplot_600_all.png)
An enlargement of the previous graph, also including the greedy algorithm lower bound:
![Plot of $t(N)$ and comparators for $80 \leq N \leq 599$](LaTeX/newplot_600.png)
This repository records the efforts to verify the [Guy-Selfridge conjectures](https://zbmath.org/0918.11013) concerning the sequence $t(N)$:
1. $t(N) \geq \lfloor 2N/7 \rfloor$ for all $N \neq 56$.
2. $t(N) \geq N/3$ for all $N \geq 3 \times 10^5$.  How small can the lower threshold $3 \times 10^5$ be?
(A further conjecture of Guy and Selfridge that $t(N) \leq N/e$ for $N \neq 1,2,4$ [has been solved](https://arxiv.org/abs/2503.20170).)
Secondary goals are
3.  Extend the values of $t(N)$ reported in the OEIS (which [are listed up to](https://oeis.org/A034258/b034258.txt))  $N \leq 79$, and which can be extended to
4.  Obtain more accurate values for $c_0$ and $c_1$.
## Current status
1. Conjecture 1 **has been fully verified**, as a consequence of Conjecture 2 for $N \geq 43632$, and either the greedy or linear programming method for $N < 43
2. Conjecture 2 **has been verified** for all $N \geq 43632$, and is known to fail for $N = 43631$.  For $N \leq 8 \times 10^4$; these facts can be obtained by 
```

## `teorth/MathBases` (`667be124`, `-`, 113 files, 198 KiB, fork=True)
**Non-default branches:** `Add-adjectives-project, add_equational, add-counterexamples-analysis, add-le-superficie-algebriche, data-fixes, jcd/jekyll-theme, katjabercic-code4math-link, live`
**Key files (3 total, showing up to 25):** `_databases/mathematical-functions-grimoire.md`, `_databases/ring-theory.md`, `split_data.py`
```markdown
# MathBases
To contribute dataset information, fill in `template.md`, rename based on the dataset title, place into `_databases`, and submit via a pull request.
## Directory/file structure
Files in the root directory:
* page not found file: `404.html`,
* configuration files: `Gemfile` (Gem dependencies), `Makefile`, `CNAME`, `.gitignore`, `_config.local.yml`, `_config.yml`,
* content: `board.md`, `create.md`, `index.md`, `info.md`, `policies.md`,
* database entry template: `template.md`,
* deprecated: `DATA.md` (MathDB data in Markdown) and `split_data.py` (a script converting old data to YAML).
### Directories
* `_data`: YAML files for navigation, badges and tags.
* `_databases`: the contents of the MathBases database, one file for each entry.
* `_includes` and `_layouts`: page templates.
* `_topics`: short expository articles about data in various areas of mathematics (currently just for algebraic geometry).
* `_assets`: currently just the css overrides.
## Installing
To generate web pages locally for preview, you need Jekyll, which needs Ruby (along with an extensive array of subordinate Ruby packages).
### Linux
1. Install Ruby (and possibly ruby-dev)
2. Bootstrap
```
gem install bundler --user-install
export GEM_HOME=$HOME/.gem
bundle install
```

## `teorth/dbn_upper_bound` (`74ddd64b`, `C`, 238 files, 55673 KiB, fork=True)
**Description:** Computational effort to upper bound the de Bruijn-Newman constant as part of a Polymath project
**Key files (71 total, showing up to 25):** `Writeup/Sharkfin/sharkfin.tex`, `Writeup/asymptotic.tex`, `Writeup/debruijn.tex`, `Writeup/dirichlet.tex`, `Writeup/dynamics.tex`, `Writeup/elementary.tex`, `Writeup/estimating.tex`, `Writeup/further.tex`, `Writeup/heatflow.tex`, `Writeup/initial.tex`, `Writeup/intro.tex`, `Writeup/lowx.tex`, `Writeup/zerofree.tex`, `dbn_upper_bound/__init__.py`, `dbn_upper_bound/python/__init__.py`, `dbn_upper_bound/python/constants.py`, `dbn_upper_bound/python/fast_zero_calc.py`, `dbn_upper_bound/python/first_1000_zeta.py`, `dbn_upper_bound/python/mputility.py`, `dbn_upper_bound/python/research/H_t_contour_plots.py`, `dbn_upper_bound/python/research/Ht_small_x_fixed_mesh_verification.py`, `dbn_upper_bound/python/research/__init__.py`, `dbn_upper_bound/python/research/ab_analysis.py`, `dbn_upper_bound/python/research/ddx_abbeff_bounds.py`, `dbn_upper_bound/python/research/habb_bound.py`
```markdown
# dbn_upper_bound
Computational effort to upper bound the de Bruijn-Newman constant as part of a Polymath project
-----------------------------------------------------------------------------------------------
As you may know, Prof. Terence Tao launched and has been moderating a Polymath project to upper bound the de Bruijn-Newman constant (dBN constant for brevity). 
This repo is meant to facilitate the computational aspect.
For general direction, theory, blogposts, discussions on latest results, etc. please head to [Prof. Tao's blog](https://terrytao.wordpress.com/)
For the Polymath proposal, please [check this link](https://terrytao.wordpress.com/2018/01/24/polymath-proposal-upper-bounding-the-de-bruijn-newman-constant/)
For the wiki, comprehensive list of papers, permanent record of results, please head to the [Polymath webpage](http://michaelnielsen.org/polymath1/index.php?tit
For an intuitive understanding on establishing dBN bounds, please check this <a href='https://github.com/km-git-acc/dbn_upper_bound/blob/master/De.Bruijn.Newman
Computational Libraries and Machine Requirements
--------------------------------------------------------------------------------------------
Most of the recent work has been done in the Pari/GP, Arb and Julia languages. For large scale runs, the Arb scripts are recommended, and for mathlike readabili
For Julia, please check the Julia fork https://github.com/km-git-acc/DBNUpperBound.jl, maintained by WilCrofter.
There was also a lot of work done in Python in the earlier phase of the project, which may be of interest.
Please refer to the README files in the respective folders on how to use the different scripts. A lot of interesting discussion has also taken place in the 'Iss
The scripts can likely run on any machine, but better configs will certainly help
Results
---------------------------------------------------------------------------------------------
Results can be checked on this wiki page,
http://michaelnielsen.org/polymath1/index.php?title=Zero-free_regions
(Currently, a dBN bound of 0.22 has been achieved unconditionally, and several tighter bounds conditional on RH verified to appropriate heights also demonstrate
A lot of the summarized output from the scripts is present in the Output folder, some in the python/research folder, and large files posted as links in comments
```

## `teorth/symmetric_project` (`10b21714`, `Lean`, 40 files, 751 KiB, fork=False)
**Key files (32 total, showing up to 25):** `LaTeX/symmetric.tex`, `SymmetricProject.lean`, `SymmetricProject/Tactic/Attr.lean`, `SymmetricProject/Tactic/RPowSimp.lean`, `SymmetricProject/Tactic/Rify.lean`, `SymmetricProject/Tactic/RwIneq.lean`, `SymmetricProject/attainable.lean`, `SymmetricProject/binomial.lean`, `SymmetricProject/esymm_basic.lean`, `SymmetricProject/esymm_generating.lean`, `SymmetricProject/jensen.lean`, `SymmetricProject/maclaurin.lean`, `SymmetricProject/main.lean`, `SymmetricProject/main_lemmas.lean`, `SymmetricProject/newton.lean`, `SymmetricProject/positivity_ext.lean`, `SymmetricProject/prev_bound.lean`, `SymmetricProject/roots_deriv.lean`, `SymmetricProject/stirling.lean`, `Test/EqModBigO.lean`, `Test/asymptotics_test.lean`, `Test/complicated_convexity.lean`, `Test/complicated_polynomial.lean`, `Test/complicated_roots_deriv.lean`, `Test/convert.lean`
```markdown
The primary purpose of this project was to formalize the results in https://arxiv.org/abs/2310.05328 , referred to in the project "the paper".  In particular, t
$$ |s_l|^{1/l} \leq C \max((l/k)^{1/2} |s_k|^{1/k}, (l/(k+1))^{1/2} |s_{k+1}|^{1/(k+1)})$$
for all $1 \leq k < l \leq n$ and some absolute constant $C$.  In fact this project achieves the value $C = 160 e^7$.
The secondary purpose of the project was to teach myself Lean.  I have journaled about this process on my Mastodon account https://mathstodon.xyz/@tao and have 
As a byproduct of this process, I have also formalized a proof of the classical Newton inequality https://en.wikipedia.org/wiki/Newton%27s_inequalities as well 
```

## `teorth/equational` (`9e68d204`, `Lean`, 10 files, 45 KiB, fork=False)
**Key files (5 total, showing up to 25):** `Equational.lean`, `Equational/Basic.lean`, `lakefile.lean`, `scripts/generate_eqs_list.py`, `scripts/process_implications.py`
```markdown
This project has moved to https://github.com/teorth/equational_theories .  The current repository will no longer be supported.
```

## `teorth/HelloThere` (`f0b385b6`, `-`, 1 files, 72 KiB, fork=True)
**Description:** Trying out collaboration on Git

## `teorth/newton` (`869643e1`, `Lean`, 24 files, 214 KiB, fork=False)
**Key files (4 total, showing up to 25):** `Newton.lean`, `Newton/newton.lean`, `Newton/reverse.lean`, `lakefile.lean`

## `teorth/explain-explain-xkcd` (`3700268e`, `Perl`, 6 files, 79 KiB, fork=False)
**Non-default branches:** `perl-scraper`
```markdown
# explain-explain-xkcd
```

## `teorth/test2` (`f32ca557`, `-`, 3 files, 0 KiB, fork=False)
**Description:** test2
```markdown
# test2
```

## `teorth/asymptotic` (`a4e2136e`, `C`, 19 files, 1722 KiB, fork=False)
**Key files (7 total, showing up to 25):** `Asymptotic.lean`, `Asymptotic/discretize.lean`, `Asymptotic/majorize.lean`, `Asymptotic/sum_approx_integral.lean`, `Temp/interval.lean`, `Temp/nonneg.lean`, `lakefile.lean`

## `teorth/test` (`?`, `-`, 0 files, 0 KiB, fork=False)
