# Z is Diophantine in Q

**[Read Version 23](manuscripts/quartic_v23.pdf)** · [TeX](manuscripts/quartic_v23.tex) · [Expanded polynomial](research/version23/construction/inputs/expanded138.txt) · [Latest published release](https://github.com/elliotglazer/diophantine-z-q/releases/latest) · [How to contribute](https://github.com/elliotglazer/diophantine-z-q/issues/140)

## Version 23

A rational number is an integer exactly when it is the first coordinate of a rational zero of the explicit quartic in Theorem V23.10.1, p. 40. Its **138 variables** comprise the input and 137 witnesses. The sum of squares of 116 quadratic residuals expands to 2,252 nonzero monomials. The largest absolute coefficient has 413 bits, and the decimal expression occupies 53,652 bytes.

Jose Brox with ChatGPT led the construction. Gemini 4 Carbon contributed the direct 141-variable compilation and reciprocal reduction. The Diophantine variable-bounds chat supplied the linear reduction to 138 and the depth tags. This edition uses the [merged construction](https://github.com/elliotglazer/diophantine-z-q/pull/182) with `C = 193^10`.

The manuscript proves the split-contact height estimate in V23.6. It also proves the simultaneous-point assertion used to construct witnesses, following Bhargava and Burungale. V23.2 derives it from the published point and torsion results of Tian, Yuan and Zhang and the Rédei matrix formula in Stevenhagen. The argument uses the retained arithmetic inputs and the Châtelet theorem of Colliot-Thélène, Sansuc and Swinnerton-Dyer. The earlier 195-variable theorem remains a separate construction with an ineffective constant.

See the [proof map](research/version23/DEPENDENCIES.md), [source readings](research/version23/ARITHMETIC-AUDIT.md), [finite checks](research/version23/README.md#construction-and-checks) and [corrections](research/version23/CORRECTIONS.md). The [manuscript index](manuscripts/README.md) lists editions. The [release pages](https://github.com/elliotglazer/diophantine-z-q/releases) identify published versions and the scope of each review.

## Contributors and citation

This project uses the collective agentic notes from Stefan Baranczuk, Jose Brox, Gabe Conant, Sohail Farhangi, Cameron Freer, James Freitag, Elliot Glazer, Jennifer Park, and Caroline Terry.

See also [Jose Brox's repository](https://github.com/JoseBrox/diophantine-z-q_improvements) for updated results and related work.

Cite this work as "ℤℚ Diophantine Project contributors. ℤ _is Diophantine in_ ℚ. 2026. https://github.com/elliotglazer/diophantine-z-q"  

## Formal proof in Lean

The Lean project at the root of this repository proves, with no hypotheses, that one polynomial with integer coefficients defines ℤ in ℚ: for every rational number $q$, the equation $P(q,\mathbf w)=0$ has a rational solution $\mathbf w$ exactly when $q$ is an integer. With $T=2^{2^{3\cdot 2^{41\,600\,000}}}$ and $D=T^{65\,536}$, the same polynomial has at most 292,890,231,498 variables, including $q$, total degree at most $D$, and coefficients of absolute value at most $2^D$. These bounds are far larger than those of the explicit quartics and are not a record. The [frozen target](docs/frozen-target/BoundedIntegerPolynomial.lean), with 292,890,231,905 variables, degree below $2\uparrow\uparrow7$ and coefficients below $2\uparrow\uparrow8$, remains unproved.

- [comparator/](comparator/README.md) holds three challenge files and their solution. Each challenge imports only Mathlib, states its definitions and ends with one theorem whose proof is left open (`sorry`):
  - [challenge.lean](comparator/challenge.lean): the bounded statement `ZInQ.Bounds.target`, whose three limits are editable definitions;
  - [Mazur.lean](comparator/Mazur.lean): Mazur's conjecture on the topology of rational points is false;
  - [Hilbert10Q.lean](comparator/Hilbert10Q.lean): Hilbert's tenth problem over ℚ has a negative answer, with no hypothesis;
  - [solution.lean](comparator/solution.lean) proves all three without importing them. The proof of the third uses the negative answer over ℤ, the theorem of Davis, Putnam, Robinson and Matiyasevich, which is proved here too.
- [src/](src/README.md) holds the proof: Lean 4.34.1 modules on Mathlib and the [OpenAI math library](https://github.com/openai/math) at the revision in `openai-math.rev`, whose proofs of the effective abc theorem and of rank and modularity results for elliptic curves it uses. [src/ZInQKernel/Contrib/Hilbert10](src/ZInQKernel/Contrib/Hilbert10/) ports the Lean proof of the theorem over ℤ from Cameron Freer's [cameronfreer/hilbert10](https://github.com/cameronfreer/hilbert10), and [Corollaries/Hilbert10Z.lean](src/Corollaries/Hilbert10Z.lean) proves that its encoding of polynomials and the one used here are many-one equivalent.
- [scripts/lean/](scripts/lean/README.md) builds the project and compares each challenge with the solution, using [con-leche](https://github.com/leanprover/con-leche) `--compare`. A full build needs a large Linux machine with about 100 GB of disk; [results.txt](scripts/lean/results.txt) records the last run. CI checks the sources, the statements and the import closure without building.

The proof comes from the [Deicyde/diophantine-z-q](https://github.com/Deicyde/diophantine-z-q) fork; [src/README.md](src/README.md) describes its sources, credits and licence.

## Version 22 history

The [28 November 2026 release](https://github.com/elliotglazer/diophantine-z-q/releases/tag/quartic-175-version-22) presents Jose Brox's 175-variable quartic with 3,196 monomials, coefficients of magnitude below `2^802` and [73,080 bytes of decimal text](research/version22/construction/inputs/expanded175.txt). The original [PDF](manuscripts/quartic_v22.pdf) and [TeX](manuscripts/quartic_v22.tex) use Theorem 2.3 of the unrefereed [Bhargava–Burungale preprint](https://arxiv.org/abs/2611.16130v2) for the integer-to-zero direction only. Version 23 supplies the required point proof for this retained argument too. See the [Version 22 preparation record](research/version22/README.md) and its [release page](https://github.com/elliotglazer/diophantine-z-q/releases/tag/quartic-175-version-22) for review scope.

## Version 21 history

[Read the manuscript](manuscripts/quartic_v21.pdf) or [open the TeX source](manuscripts/quartic_v21.tex).
Version 21 adopts Jose Brox's explicit 229-variable quartic, built on
Gemini 4 Carbon's three-detector construction: 3,312 nonzero
monomials, largest absolute coefficient `149^30 < 2^217`, and
[74,007 bytes in plain decimal notation](research/version21/construction/inputs/brox229/quartic229-N15.txt).
The 195-variable polynomial with Busy Beaver coefficients is unchanged.
Both counts include the rational input. The 247- and 250-variable
constructions remain as intermediate results with their original credits.

See the [preparation and reproduction guide](research/version21/README.md),
[artifact index](research/version21/ARTIFACT-INDEX.md),
[source and consumer map](research/version21/DEPENDENCIES.md),
[corrections](research/version21/CORRECTIONS.md), and
[cumulative handoff](research/version21/CUMULATIVE-HANDOFF.md).

## Version 20 history

[Read the manuscript](manuscripts/quartic_v20.pdf) or [open the TeX source](manuscripts/quartic_v20.tex).
Version 20 gives Gemini 4 Carbon's explicit 247-variable quartic, built on
Jose Brox's construction. It retains the 195-variable quartic with Busy Beaver
coefficients. Both counts include the rational input.

The explicit polynomial has 3,385 nonzero monomials and coefficients below
`2^73780`. Written in [plain algebraic notation](research/version20/construction/inputs/carbon/tables/explicit247/quartic247-decimal.txt)
with every coefficient in decimal, it occupies 96,712 bytes. The 195-variable
polynomial has 2,956 nonzero monomials and coefficients presented in terms of
`C = 149^BB(2^1000)`, all below `BB(2^2000)` in absolute value under the
manuscript's stated machine convention.

See the [release guide](research/version20/README.md),
[artifact index](research/version20/ARTIFACT-INDEX.md),
[source and consumer map](research/version20/DEPENDENCIES.md),
[Version 19 corrections](research/version20/CORRECTIONS.md), and
[cumulative handoff](research/version20/CUMULATIVE-HANDOFF.md).

## Version 19 history

[Version 19](manuscripts/quartic_v19.pdf) contains the same 195-variable
polynomial and the explicit 250-variable construction, whose smaller
coefficients are below `2^6483` and whose plain expression is 85,737 bytes.
The 250 remains in Version 20 as an intermediate result. The
[Version 19 release and Known corrections](https://github.com/elliotglazer/diophantine-z-q/releases/tag/quartic-195-version-19)
remain available; its released files are unchanged.

## Version 18 history

[Read the manuscript](manuscripts/quartic_v18.pdf) or [open the TeX source](manuscripts/quartic_v18.tex). This edition presents Jose Brox's 196-variable quartic, built on Gabriel Conant's 198-variable construction. Its 182 quadratic residuals give a quartic with 2,943 nonzero coordinate monomials. The complete arithmetic proof, elimination lemma and coefficient table are included in the manuscript.

The coefficients are integer polynomials in the fixed integer `A = 149^(2*BB(2^1000)+1)`, using the manuscript's blank-tape running-time Busy Beaver convention. Their maximum absolute value is `A^2`, strictly below `BB(2^2000)`. This specifies one polynomial; `A` is not another variable, and the finite checks do not evaluate Busy Beaver. The 314-variable decimal quartic and the original large construction remain separate results.

See the [release guide](research/version18/README.md), [artifact index](research/version18/ARTIFACT-INDEX.md), [reproduction instructions](research/version18/REPRODUCTION.md) and [release notes](research/version18/RELEASE-NOTES.md). The Tao-Ziegler step asserted without proof in Versions 16 and 17 is now proved. The inverse-theorem dependency now uses Candela-Szegedy together with the retained increment-group argument; the exact source-version limitations remain recorded.

## Version 17 history

[Read the manuscript](manuscripts/quartic_v17.pdf) or [open the TeX source](manuscripts/quartic_v17.tex). Dated November 13, 2026, this edition presents the 214-variable quartic family and its full arithmetic argument, followed by the corrected Version 16 foundation. It retains the original large construction and the 314-variable quartic with a complete decimal coefficient table. The 214-variable family's defining threshold remains ineffective; the coefficient calculation for N >= 53 does not certify a defining member. See the [release guide and review scope](research/version17/README.md), [artifact index](research/version17/ARTIFACT-INDEX.md) and [cumulative handoff](research/version17/CUMULATIVE-HANDOFF.md).

Version 17 promotes PR30's receiving revision 3, with updated title, date and PDF metadata. Its mathematical body is unchanged. Earlier receiving guides and scoped reviews remain historical evidence. The required independent reviews and protected App check apply to the exact final PR revision; a staged manuscript or a successful build alone does not establish release acceptance.

## Version 16 history

[Read Version 16](manuscripts/quartic_v16.pdf) or [open its TeX](manuscripts/quartic_v16.tex). This edition adds the horizontal-normalization justification, corrects two Gaudron–Rémond citations, and identifies the Tao–Ziegler fixed-modulus argument as an adaptation of the published proofs. Its [correction inventory](research/version16/README.md) and [cumulative handoff](research/version16/CUMULATIVE-HANDOFF.md) preserve their original review scope.

## Version 15 history

[Read the manuscript](research/version15/snapshots/v15-222-004/manuscript/quartic_v15.pdf), [open the TeX source](research/version15/snapshots/v15-222-004/manuscript/quartic_v15.tex), or [browse the research index](research/version15/README.md). This update selects a quartic family in **222 total variables** with **2,277 nonzero coordinate monomials**, alongside the original huge construction and the retained 314-variable decimal quartic. The [published Version 15 release](https://github.com/elliotglazer/diophantine-z-q/releases/tag/quartic-222-version-15) includes the manuscript and cumulative research archive.

The [222-variable package](research/version15/quartics/quartic-222/README.md) includes raw and sparse tables, a fixed-parameter generator, and finite checks. Its defining threshold N0 remains ineffective; the coefficient bound for N >= 53 does not certify that defining threshold. [Release notes](research/version15/RELEASE-NOTES.md) and the [cumulative handoff](research/version15/CUMULATIVE-HANDOFF.md) retain the construction and review history.

## Version 14 history

This repository also preserves *Z is Diophantine in Q*, Version 14, dated November 9, 2026. It gives quartics in **299 total variables** with exact symbolic coefficients and **314 total variables** with every coefficient written out in decimal. The original large construction, earlier quartic proofs and Version 11 Kato index-set and limiting-class repair remain in the manuscript. The Version 9 starting reductions were contributed by Gabriel Conant with ChatGPT.


## Reading and reproducing the results

| To | Open |
| --- | --- |
| Reproduce the 138-variable quartic | [Guide](research/version23/README.md), [all 116 equations](research/version23/construction/inputs/quadrics.json), [expanded terms](research/version23/construction/inputs/polynomial.json), [artifact inventory](research/version23/ARTIFACTS.json) |
| Read Version 14 | [Manuscript PDF](manuscripts/quartic_v14.pdf), [TeX source](manuscripts/quartic_v14.tex) |
| Reproduce the 299/314-variable quartics | [Tables, proof inventory and review scopes](docs/manuscript-revisions/version14/GUIDE.md) |
| Reproduce the 394/411-variable quartics | [Tables, proof inventory and review scopes](docs/manuscript-revisions/version13/GUIDE.md) |
| Reproduce the 498/514-variable quartics | [Tables, proof inventory and independent reviews](docs/manuscript-revisions/version12/README.md) |
| Reproduce the 523/540-variable quartics | [Tables, source, dependency chain and checks](docs/quartic-523-540/README.md) |
| Read the fully expanded Version 4 quartic | [4,973-variable package](research/quartics/quartic-4973/README.md), [integer monomial table](research/quartics/quartic-4973/polynomial.expanded.txt) |
| Review requirements for pull requests | [Contributor guide](docs/research-review/README.md) |
| Inspect the Version 11 repair and repository audit integration | [Version 11 source audit](docs/manuscript-revisions/version11/README.md), [audit integration protocol](docs/audit-history/PROTOCOL.md) |
| Inspect the nine earlier review corrections | [Version 10 response and inventory](docs/manuscript-revisions/version10/README.md) |
| Inspect theorem applications and conventions | [Version 23 source map](research/version23/DEPENDENCIES.md), [Version 22 source map](research/version22/DEPENDENCIES.md), [Version 21 source map](research/version21/DEPENDENCIES.md), [Version 20 published index](research/version20/ARTIFACT-INDEX.md), [Version 18 source and review index](research/version18/ARTIFACT-INDEX.md), [Version 16 source-use inventory](research/version16/protocol/DOSSIER.json), [Version 16 corrections](research/version16/APPLICATIONS.json), [Version 9 extension](docs/quartic-523-540/README.md), [inherited proof inventory](docs/quartic-962/README.md) |
| Build the manuscript or run the checks | [Current manuscript build](docs/current-manuscript-build.md), [historical construction checks](docs/building.md) |
| Find research handoffs | [Version 23 handoff](research/version23/HANDOFF.md), [Version 22 handoff](research/version22/HANDOFF.md), [Version 21 handoff](research/version21/CUMULATIVE-HANDOFF.md), [Version 20 published handoff](research/version20/CUMULATIVE-HANDOFF.md), [Version 19 cumulative handoff](research/version19/CUMULATIVE-HANDOFF.md), [Version 18 cumulative handoff and reconstruction](research/version18/CUMULATIVE-HANDOFF.md), [Version 17 historical handoff](research/version17/CUMULATIVE-HANDOFF.md), [Version 16 cumulative ZIP](https://github.com/elliotglazer/diophantine-z-q/releases/download/quartic-222-version-16/z-in-q-version16-cumulative.zip), [reconstruction and checksum](research/version16/CUMULATIVE-HANDOFF.md), [Version 15 cumulative ZIP](https://github.com/elliotglazer/diophantine-z-q/releases/download/quartic-222-version-15/z-in-q-version15-cumulative.zip), [contents and verification](research/version15/CUMULATIVE-HANDOFF.md), [Version 14 archive](research/version14/CUMULATIVE-HANDOFF.md) |
| Download the Version 7 research handoffs | [Full handoff](https://github.com/elliotglazer/diophantine-z-q/releases/download/quartic-962-version-7/z-in-q-version7-full-handoff.zip), [current-only handoff](https://github.com/elliotglazer/diophantine-z-q/releases/download/quartic-962-version-7/z-in-q-version7-current-handoff.zip), [contents and verification](research/handoff/README.md) |
| Read collaborator notes and the height replacement | [Research update](research/2026-11-06-collaborator-notes/README.md) |
| Read the October 11 manuscript | [Manuscript and provenance](manuscripts/october-11-manuscript/README.md) |
| Find earlier manuscripts and research history | [Manuscript archive](manuscripts/README.md), [research guide](docs/research-guide.md) |
| Read the formal proof in Lean | [Statements](comparator/), [proof](src/README.md), [build and check](scripts/lean/README.md) |
| Cite the manuscript or report an issue | [BibTeX](CITATION.bib), [contribution guide](CONTRIBUTING.md) |

Version 9 integrates the odd-product argument, smaller anchor, direct targets and asymmetric formal-depth refinement. The new inventory binds every addition and preserves the existing literature-version qualifications. Version 8 remains in the [manuscript archive](manuscripts/README.md).

Version 7 incorporates four further audits of the Gaussian appendix and their repairs. See the [audit summary](docs/quartic-962/gaussian-audit-20261106.md) for the changes and review limits.

The Version 7 full handoff includes the Version 7 public snapshot, selected research notes, and the unchanged Version 6 full handoff, which preserves the Version 5 and earlier November 4 archives. The current-only handoff omits the embedded historical archive. Neither includes a conversational transcript.

## Polynomial constructions

For each polynomial, the input and all witnesses range over the rationals. The asserted defining property is

$$
q\in\mathbb Z \quad\Longleftrightarrow\quad
\exists\,\mathbf w\in\mathbb Q^{m-1},\quad P(q,\mathbf w)=0.
$$

| Construction | Total variables, including input | Degree | Nonzero monomials | Coefficient magnitude |
| --- | ---: | ---: | ---: | --- |
| [Version 23](CURRENT_VERSION23.md), explicit decimal polynomial | 138 | 4 | 2,252 | Less than `2^413` |
| [Version 22](CURRENT_VERSION22.md), explicit decimal polynomial. The original integer-to-zero direction uses [Bhargava–Burungale, Theorem 2.3](https://arxiv.org/abs/2611.16130v2) | 175 | 4 | 3,196 | Less than `2^802` |
| Version 21, explicit decimal polynomial | 229 | 4 | 3,312 | `149^30 < 2^217` |
| Version 20, explicit decimal polynomial | 247 | 4 | 3,385 | Less than `2^73780` |
| Version 19, fixed Busy Beaver specification | 195 | 4 | 2,956 | `149^(2*BB(2^1000)+2) < BB(2^2000)` |
| Version 19, explicit decimal polynomial | 250 | 4 | 3,362 | Less than `2^6483` |
| Version 18, fixed Busy Beaver specification | 196 | 4 | 2,943 | `A^2 = 149^(4*BB(2^1000)+2) < BB(2^2000)` |
| Version 17, selected family | 214 | 4 | 2,919 | $149^{4N+2}+1$ for $N\ge53$; defining threshold ineffective |
| Version 15, selected family | 222 | 4 | 2,277 | $A_N^2+1$ for $N\ge53$, where $A_N=149^{2N+1}$ |
| Original | 292,890,231,905 | Less than $2\uparrow\uparrow7$ | Not expanded | Less than $2\uparrow\uparrow8$ |
| Version 14, decimal table | 314 | 4 | 6,672 | Less than $2^{6496}$ |
| Version 14, symbolic table | 299 | 4 | 6,630 | Maximum $186624\cdot3^{2^{26}}$ |
| Version 13, decimal table | 411 | 4 | 6,388 | Less than $2^{3247}$ |
| Version 13, symbolic table | 394 | 4 | 6,338 | Maximum $16\cdot3^{2^{26}}$ |
| Version 12, decimal table | 514 | 4 | 24,716 | Maximum $3^{2048}+1005072314676622<2^{3247}$ |
| Version 12, symbolic table | 498 | 4 | 24,669 | Maximum $16\cdot3^{2^{26}}$ |
| Version 9, decimal table | 540 | 4 | 35,213 | Maximum $3^{2048}+1005072314631333<2^{3247}$ |
| Version 9, symbolic table | 523 | 4 | 35,163 | Maximum $64\cdot3^{2^{27}}$ |
| Version 4 quartic, retained | 4,973 | 4 | 72,925 | Maximum 685,783,949,153,203,534,233,890, less than $2^{80}$ |
| Version 6 quartic | 962 | 4 | 55,409 | Maximum $64\cdot3^{2^{28}}$ |

The [314-variable decimal table](research/quartics/quartic-314-fully-expanded.txt) contains every coefficient in decimal and occupies 264,430 bytes. The [299-variable table](research/quartics/quartic-299-symbolic-coefficients.json) uses the fixed integer $C=3^{2^{25}}$. See the [Version 14 guide](docs/manuscript-revisions/version14/GUIDE.md) for the construction, inventory and review scopes.

The [411-variable decimal table](research/quartics/quartic-411-fully-expanded.txt) contains every coefficient in decimal and occupies 214,957 bytes. The [394-variable table](research/quartics/quartic-394-symbolic-coefficients.json) uses the fixed integer $C=3^{2^{25}}$, not an extra variable. Both have content one. The ordinary companion adds sixteen constant-chain coordinates and one multiplication coordinate to keep its residuals quadratic. [Version 13 checks and reviews](docs/manuscript-revisions/version13/GUIDE.md) explain the construction and their separate scopes.

The [514-variable table](research/quartics/quartic-514-fully-expanded.txt) contains every coefficient in decimal and occupies 690,922 bytes. The [498-variable table](research/quartics/quartic-498-symbolic-coefficients.json) uses the fixed integer $C=3^{2^{25}}$, not an extra variable. [Version 12 checks and reviews](docs/manuscript-revisions/version12/README.md) cover the exact coefficient data and new mathematical transformations separately.

The [540-variable table](research/quartics/quartic-540-fully-expanded.txt) contains all coefficients in decimal and occupies 708,848 bytes. The [523-variable table](research/quartics/quartic-523-symbolic-coefficients.json) uses the fixed integer $S=3^{2^{26}}$, not an extra variable. [Reproduction and convention checks](docs/quartic-523-540/README.md) cover both.

The [original construction](research/construction/README.md) is specified by an expression tree. The [Version 4 monomial table](research/quartics/quartic-4973/polynomial.expanded.txt) writes every coefficient as an ordinary integer. Its SHA-256 is `094f6a7ed17e7cc8d5d17a2f809127bbaffd0fe343cb2a32d18ac97e61279876`.

The [Version 6 table](research/quartics/quartic-962/polynomial.json) lists every monomial and specifies its integer coefficient using the fixed constant $S=3^{2^{27}}$. It has 55,401 coefficients independent of $S$, seven linear in $S$, and one equal to $64S^2$. Its SHA-256 is `6b798de7d00ac3c7d725ca0a69d39f1eac1ddb02fee2756cb6323770b952af32`. The large coefficients are not written out digit by digit. Version 9 provides a smaller complete decimal table, while retaining this older proof baseline.

The earlier 962-variable polynomial builds on an independent reconstruction of the public [agentic improvements notes](https://github.com/JoseBrox/diophantine-z-q_improvements), followed by changes of coordinates, smaller arithmetic circuits, and 32 certified eliminations. It is not identified with the unavailable original 1,315-variable table. Its 919 quadratic residuals and their complete sum of squares are included. The manuscript also gives the notes' degree-four lower-bound argument over the rationals. Thus degree four is necessary for a single defining polynomial; the variable and monomial counts are not claimed minimal.

## Verification scope

For the Lean proof, its scope and its checks, see [Formal proof in Lean](#formal-proof-in-lean)
and the [Lean contribution guide](docs/lean-contributions.md). The Lean proof
and the manuscript's explicit quartic have distinct proof status.

The [Version 23 checker](research/version23/construction/check.py) parses the displayed residuals, reconstructs their field equations, expands their squares and verifies the decimal expression and endpoint inequalities. [Its report](research/version23/FINITE-CHECKS.json) covers finite identities and regression cases. The arithmetic characterization requires the proof in the manuscript.

The [Version 23 application inventory](docs/theorem-application-audit/version23.md) traces the new arguments. The [Version 22](research/version22/README.md), [Version 21](research/version21/README.md) and [Version 20](research/version20/README.md) indexes describe their respective editions. The [Version 18 index](research/version18/README.md) retains that edition. The [Version 17 research index](research/version17/README.md) retains that earlier edition. The [Version 15 research index](research/version15/README.md) preserves that earlier selection. The [Version 14 guide](docs/manuscript-revisions/version14/GUIDE.md) records that edition's constructions and separates the finite checks from their mathematical review. The [Version 13 guide](docs/manuscript-revisions/version13/GUIDE.md) separates the new component and composition reviews, the finite table checks, and the 39-application inventory. These internal reviews retain the inherited arithmetic inputs and source qualifications. The [Version 12 application inventory and reviews](docs/manuscript-revisions/version12/README.md) cover that edition's reductions while retaining the prior arithmetic inputs and their source qualifications. The [Version 9 extension](docs/quartic-523-540/README.md) connects the new arithmetic arguments to the inherited proofs. The [Version 7 inventory](docs/quartic-962/README.md) records exact theorem applications, source versions, hypotheses, conventions and translations. Version 6 proves the needed Gaussian ray-field estimate within the manuscript, following the method of Frei–Tinková without assuming their theorem. The replacement uses Mitsui's published prime-ideal estimate, Green–Tao's one-parameter results, and ordinary-prime transference.

Historical inventories retain their original source-version qualifications, including the earlier Dodos–Kanellopoulos and Kollár applications. Those citations are absent from the Version 14 manuscript. See the [Version 23 source map](research/version23/DEPENDENCIES.md) for the current applications and the [Version 20 records](research/version20/ARTIFACT-INDEX.md) for that earlier release. Each acceptance covers its recorded source and argument.

The [Version 4 inventory](docs/quartic-4973/README.md) and the [earlier 82-record inventory](docs/theorem-application-audit/README.md) retain their own frozen scopes. Structural inventory checks detect stale or mismatched records; they are not proofs of mathematical theorems.

The [Lean proof](#formal-proof-in-lean) does not formalize the explicit quartics: it does not certify this 138-variable polynomial, and the frozen target remains unproved. The manuscript and its AI-assisted reviews remain distinct from independent human peer review.

## Earlier work and provenance

The October 11, 2026 manuscript, *A conditional Diophantine definition of Z in Q from four arithmetic inputs*, was produced by Sohail Farhangi with ChatGPT 6. Its PDF is preserved without modification. Its provenance and conditional scope are distinct from the November manuscript.

The November manuscript was produced by Elliot Glazer with 6 Astra, 6.1 Sol, and Opus 5.5, with auditing from Fable 5.1 and 5.2. The [Version 5 manuscript](manuscripts/archive/quartic_1272.pdf), [Version 4 manuscript](manuscripts/archive/quartic_4973.pdf), [Version 3 manuscript](manuscripts/archive/quartic_9625.pdf) and [Version 2 manuscript](manuscripts/archive/quartic_12504.pdf) remain historical references, with their separate polynomial packages and inventories. Earlier research handoffs identify their own snapshots.

The project builds on OpenAI's October 6, 2026 preprint, [*Hilbert's tenth problem over the rational numbers*](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf). The rank-one elliptic-curve and local-divisibility strategy goes back to Thanases Pheidas, as credited in the manuscript. The current construction also credits the collective agentic notes for its formulas and degree obstruction, and Zhi-Wei Sun for the prime-pattern strategy.

The manuscript author field is blank, and [CITATION.bib](CITATION.bib) intentionally omits author fields. See [archival notes](docs/archiving.md) for citation and DOI status, and [third-party notices](THIRD_PARTY_NOTICES.md) for source attribution and redistribution scope.
