# Erdős 142 · State of the frontier

[![Offline checks](https://github.com/0thernes/erdos-142-state-of-the-frontier/actions/workflows/verify.yml/badge.svg)](https://github.com/0thernes/erdos-142-state-of-the-frontier/actions/workflows/verify.yml)
[![Edition 1.4.0](docs/edition.svg)](https://github.com/0thernes/erdos-142-state-of-the-frontier/releases/tag/v1.4.0)
[![Apache 2.0](docs/license.svg)](LICENSE)

This atlas compares the 0thernes collaboration’s work on arithmetic progressions with the closest bounds we could document, and gives readers the examples, tests and sources needed to challenge the comparison.

**Five-term progressions · 17 December 2026.** The [Atlas study](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/README.md) proves a density of $38/63$ with one upper-digit count and the best uniform allowance $+1$ for the two-interval test. Its [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/concentration/SharpReal.lean) gives the factor $(\log_2 N)^{-1/3}$ in the earlier two-interval bound for $N\ge 2^{4096}$. The [three-term comparison](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/matching/README.md) still depends on analytic estimates. The asymptotic problem remains open.

**Triple counting · 17 December 2026 · paper-only.** The [Atlas manuscript](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Sharp.pdf) gives the sharp deletion factor $\sqrt{304/343}$ and classifies equality. [Lean](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Perfect.lean) proves the case of paired triples at maximum point degree two. The [general implication](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Accounting.lean) still assumes the decomposition for unmatched triples. The all-length counting question and Erdős #142 remain open.

**Active** · Research edition **1.4.0** · 15 December 2026 · Unrefereed · [Cross-Registry Index (ORCID · OpenAIRE · Zenodo · Palomar · SWH · Tao · DeepMind)](docs/CROSS_REGISTRY_SCHOLARLY_INDEX.md) · [22-Pillar Ledger](docs/HIGH_STRANGENESS_22_PILLAR_BREAKTHROUGHS_2026-12-15.md) · [Profile Hub (`0thernes/0thernes`)](https://github.com/0thernes/0thernes)

**Erdős #142 remains open.** The clearest candidate for a strict advance is a maximum of 70 in a finite space of 125 points. In intervals, the project proves that doubling the available length increases the maximum size by a definite factor. A formula asymptotic to that size still eludes us.

**Finite geometry · 17 December 2026.** Why do four sorted profiles need five searches? In (9,9,10,10,16), affine maps preserve whether the largest section lies at the midpoint of the two smallest ones. The [Atlas supplement](https://github.com/0thernes/erdos-142-atlas/releases/tag/h5-encoding-v1.0.0) proves this split and the abstract Boolean encoding in Lean. The [upper bound of 70](Finite.md) remains computer-assisted. [Remaining verification step](https://github.com/0thernes/erdos-142-atlas/issues/15).

**Five-term follow-up · 17 December 2026.** The [two-band theorem](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb069e343546966b4c772b2c654bf7449b5f78f8/lab/prefix_barrier) limits the passing alphabet to $3q/5+20$ digits, with sharp limiting density $3/5$. The [five-term construction](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb069e343546966b4c772b2c654bf7449b5f78f8/lab/five_uniform) gives the exact binary coefficient $6(\log_2(5/3))^{1/3}$ with polynomial factor $(\log_2 N)^{-2/3}$ for $N\ge 2^{4096}$. These results postdate the report below. Both concern a restricted construction. The fixed-length asymptotic remains open. [Papers and checked sources](https://github.com/0thernes/erdos-142-frontier-dossier/releases/tag/five-terms-v1.1.0).

[**Explore the atlas**](https://0thernes.github.io/erdos-142-state-of-the-frontier/) · [**Try the lab**](https://0thernes.github.io/erdos-142-state-of-the-frontier/Lab.html) · [**Download the offline edition**](https://github.com/0thernes/erdos-142-state-of-the-frontier/releases/download/v1.4.0/Erdos142-Frontier-v1.4.0.zip) · [**Quickstart**](#quickstart) · [**Usage**](#usage) · [**Limitations**](#limitations)

| Start with a question | Read or use |
|---|---|
| Can a 71st point be excluded? | [Seven-page white paper](WhitePaper.pdf) · [TeX source](paper) · [proofs](formal) · [finite audit](Finite.md) |
| Where are we ahead, level or behind? | [71-page comparative report](Report.pdf) · [Markdown](Report.md) · [literature](Literature.md) · [portfolio](Portfolio.md) |
| Which goals changed? | [14-page dossier](Dossier.pdf) · [Markdown](Dossier.md). Seven review questions and 21 research targets, also included in the report. |
| Can I inspect a specific claim? | [Atlas](https://0thernes.github.io/erdos-142-state-of-the-frontier/) with 25 collections, eight numerical comparisons, two finite witnesses and all 226 periodic words. [Lab](https://0thernes.github.io/erdos-142-state-of-the-frontier/Lab.html) with six investigations and 12 questions. |
| Can I work with the data? | [29-sheet workbook](Evidence.xlsx) · [registers](data) · [42 exact ratios](data/ratios.csv) · [file-by-file comparison](data/edition-audit.csv) |
| What could overturn the conclusions? | [Claims and tests](CLAIMS.md) · [prior corrections](Corrections.md) · [review record](docs/PAPER_REVIEW.md) · [replication](REPLICATION.md) |

## Who leads on which question?

[**Browse the 31 public GitHub records**](https://0thernes.github.io/erdos-142-state-of-the-frontier/#publicmap) · [Why each one counts or was excluded](docs/PUBLIC_MAP.md) · [Corrections and coverage limits](docs/PATCH_AUDIT.md) · [Glossary](docs/glossary.md)

The [interactive comparison](https://0thernes.github.io/erdos-142-state-of-the-frontier/#field) follows 22 records in five areas. Each gives the contributor, date, result, scope and source. The final four chapters cover [interval competitors](docs/INTERVAL_AUDIT.md), [finite records](docs/FINITE_AUDIT.md), [formalization and AI](docs/FORMAL_LANDSCAPE.md) and the [public repository index](docs/PUBLIC_MAP.md).

- **Intervals.** Outside groups supply the major general upper bounds. OpenAI’s manuscript claims a stronger rate than the quantitative Lean conclusion. The designated comparator tests the reciprocal-sum consequence. The project’s three-term coefficient changes the closest listed shared construction only in the seventh decimal place.
- **Finite geometry.** The 70-point example belongs to earlier work. The strongest proposed project contribution excludes 71. Two exhaustive computations rely on a common reduction. A missed class would reopen the argument.
- **Statement fidelity.** [Left to Solve](https://lefttosolve.com/p/Erdos142.erdos_142) records a checked submission against a mis-stated target. A formula that effectively enumerates the original search space leaves the mathematical question open.

The [30-tier repository review](REVIEW.md) groups all 90 supplied controls into reader questions. [Filter the evidence](https://0thernes.github.io/erdos-142-state-of-the-frontier/Atlas.html#tiers) and inspect the three criteria behind each status. The [latest audit](docs/PATCH_AUDIT.md) records 7 groups complete, 18 partial, 3 outstanding and 2 outside scope.

## The closest comparisons

| Question | Closest comparison used here | Result and evidence boundary |
|---|---|---|
| Maximum number of points avoiding a full line in AG(3,5) | [Published 70–73](https://link.springer.com/article/10.1007/s10998-024-00617-x), then [70–72 on 7 December](https://proofxiv.org/papers/b4736eac-1de6-4c3c-b3b6-1dc089ad0edd) | [70](Finite.md). The example was known. Two rerun searches exclude a blocker of size 54 under a shared reduction. The exact upper bound is computer-assisted and awaits outside review. |
| How much larger can a progression-free set be on twice the interval? | [Earlier uniform lower ratio of 15/14](https://github.com/0thernes/erdos-142-atlas/tree/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/uniform_doubling) | [At least 160/137 for all k ≥ 3, and 3/2 for k ≥ 4](Case-studies.md). The named Lean modules passed fresh checks. Convergence to two for fixed k remains open. |
| Five-term construction coefficient in base two | [O’Bryant’s 6](https://arxiv.org/abs/0811.3057v3), then 5.51744584 in the project | [5.419596929](Literature.md). A 9.67% reduction from 6 and 1.77% from the earlier project value at unchanged exponent 1/3. The optimization includes a written argument. |
| Three-term construction coefficient in base two | [Same witness, reported bound below 2.505367167](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7586641111) | [Proposed 2.50536707966](Literature.md). The incremental gain is about 0.00000348%. Prior work supplied the geometry and witness. The transfer to integers needs review. |
| Fourth strong power of the 29-cycle | [42,017 words in a published construction](https://combinatorialpress.com/article/ars/Volume%20066/volume-66-paper-19.pdf#page=11) | [42,050 words](Portfolio.md). An independent check inspected 3,364,000 directed neighbors. [MathWorld](https://mathworld.wolfram.com/ShannonCapacity.html) credits Donahue’s lower bounds for the 25- and 29-cycles. |

The [21 research decisions](Dossier.md) include three met milestones, one refuted proposal, nine partial results, two conditional comparisons, two draft arguments and four open targets. A refuted guess can be valuable. For example, the new interval lower bound 952/2475 exceeds 8/21.


For bounded steps, the 226 cells cover about 4.35 times the 52 entries in the matched printed table. Edition 1.0 checked 179 upper bounds. The [additional computations](finite-check/README.md) cover all 47 missing cases, with a periodic lower example for every cell. The coverage ratio counts table entries. It says nothing about priority or the size of an asymptotic gain.

## Quickstart

Open the [hosted atlas](https://0thernes.github.io/erdos-142-state-of-the-frontier/) or extract the [complete ZIP](https://github.com/0thernes/erdos-142-state-of-the-frontier/releases/download/v1.4.0/Erdos142-Frontier-v1.4.0.zip) and open **Atlas.html** in a browser with JavaScript enabled. Both the atlas and **Lab.html** run locally without a server or account. External references require an internet connection. GitHub’s file view displays source code.

![Interactive finite witness, line inspector, benchmark and step cutoff explorer](Preview.png)

### Usage

Start with **Who leads?**. Select **Browse GitHub** to check repository dates, scope and exclusions. Search for `=G08` to see exactly what a ProofMesh proof establishes. Select a research question, switch between contributors and choose **Inspect** to see the exact evidence row. On smaller screens use the Collection menu. Search **Cutoff values** for `=6/11` or **Repository review** for `=T30`.

1. Select **28 decisions**, search for `=21` and inspect the five planes. Switch witnesses and follow a line through the grid.
2. In **Restricted differences**, choose length 6 and cutoff 11 to see the density 58/89 and a period-89 example. Filter the register and export the selected rows.
3. In the [lab](https://0thernes.github.io/erdos-142-state-of-the-frontier/Lab.html), start with the period-27 word of density 8/27. Try the deliberately damaged example and look for the failure at step 1. Restore the word. Borrow the D = 12 triple witness, increase the cutoff to 13 and check why it fails.
4. Use **Clear**, select **Research ledger**, and enter `=R5` for the 29-cycle evidence. The retracted row B002 in the bound register records a change of evidence.

### Verify a download

From the extracted folder with Python 3.12, run the following offline check. It needs only the standard library.

~~~sh
python -B verify.py
~~~

Expect exit status zero and PASS messages for the registers, witnesses, recorded dependencies, finite calculations and portfolio checks. A changed byte should fail the manifest check. Preserve a failed download for comparison. [Replication](REPLICATION.md) describes optional browser, workbook, proof and search runs. [Architecture](docs/ARCHITECTURE.md) shows which inputs produce each artifact. [Examples](examples) include exact rational calculations.

### What do the counts mean?

The [three public source snapshots](data/corpus.json) contain 6,499 paths representing 5,014 distinct Git blobs, including 1,046 Lean file contents and 141 PDF contents. The 873 findings and 321 bounds include prior results, corrections and unresolved assertions. The [broader inventory](Portfolio.md) covers 89 public non-forks sampled before this repository was created, 127 archive records, 120 mathematics dossiers and 2,006 Mega-Atlas entries. The collections overlap. None of these counts measures original theorems.

### Why does a finite maximum leave the problem open?

Here rₖ(N) means the largest subset of N consecutive integers containing no arithmetic progression of length k with positive step. The [interval question](Literature.md) asks for an explicit function asymptotic to that maximum as N grows. A line problem in a finite field, a cutoff on allowed steps and a single exact interval value each have different quantifiers. The [case studies](Case-studies.md) explain the available implications.


## Scope of the formal result

The following six lines are the complete saved axiom reports for the three [included Lean files](formal/README.md), in the order Witness70, Chart5 and Pencil54. The files cover the example, coordinate change and specified implications about plane counts. The reduction and final exhaustive exclusion still require human and computational review.

~~~text
'FivePointWitness.lower_bound' depends on axioms: [propext, Quot.sound]
'FivePointChart.right_iff_line' depends on axioms: [propext, Quot.sound]
'Pencil54.excludeEight' depends on axioms: [propext, Quot.sound]
'Pencil54.largePlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pencil54.fromFlags' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pencil54.fourCases' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Limitations

This is a dated sample of public research. It does not measure a world ranking, a percentage solved or a time lead. The 21 selected replays do not verify every theorem in the archive. Both upper searches share a geometric reduction. An earlier release ran the portable checks on [Ubuntu 24.04 and Windows Server 2025](https://github.com/0thernes/erdos-142-state-of-the-frontier/actions/runs/48981922137). The reader interface is in English. The browser checks use Chromium at two widths. Native mobile browsers, Safari, Firefox and a full macOS build remain untested in this edition. [Limitations](LIMITATIONS.md), [errata](ERRATA.md) and the [scholarly review](docs/SCHOLARLY_REVIEW.md) describe the evidence still needed.

## Working with the project

[Changes](CHANGELOG.md) · [Versions](https://github.com/0thernes/erdos-142-state-of-the-frontier/releases) · [Activity](https://github.com/0thernes/erdos-142-state-of-the-frontier/activity) · [Review issues](https://github.com/0thernes/erdos-142-state-of-the-frontier/milestone/2) · [Roadmap](ROADMAP.md) · [Contributing](CONTRIBUTING.md) · [Support](SUPPORT.md) · [Privacy](docs/privacy.md) · [Threats and checks](docs/threat-model.md)

The [14 supplemental inputs](data/inputs.json) informed the lab, historical corrections and review process. The [90 repository checks](data/checklist.csv) and [43 research questions](data/release-review.json) record what was demonstrated and what remains pending. A check on a file is distinct from an expert endorsement.

## Credit, corrections and preservation

Research program directed by [Alexander Stephen Donahue](https://orcid.org/0009-0006-8168-9648) with the 0thernes collaboration. OpenAI Codex assisted the comparison, writing, programming and verification. This is an **unrefereed, dated research review**. The individual papers and [attribution notes](THIRD_PARTY_NOTICES.md) identify the prior authors and contributors. No claim of worldwide priority is made.

Use [CITATION.cff](CITATION.cff) for the edition and cite the original work for mathematical results. Offsite archival preservation: Software Heritage snapshot `swh:1:snp:124aeb07f9d0a3d58009f6edbae0ae9d192faa92` (Save Code Now request `2763761`, `accepted`/`succeeded`/`full`; companion SWHIDs recorded in [Audit.md](Audit.md)). To suggest a correction, [open an issue](https://github.com/0thernes/erdos-142-state-of-the-frontier/issues) with the edition, item ID, exact claim, counterexample or earlier source and the effect on the conclusion. Keep private material out of public issues. The tagged edition is a frozen observation. Corrections should have a new version and [change record](CHANGELOG.md). Original work is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE), [third-party terms](THIRD_PARTY_NOTICES.md) and [reporting guidance](SECURITY.md).
