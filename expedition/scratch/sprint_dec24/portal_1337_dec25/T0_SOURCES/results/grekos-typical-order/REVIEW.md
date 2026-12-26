# Sources, scope and review

## The question

[Grekos, *Extremal Problems About Asymptotic Bases*, Integers 7(2) (2007), A16, pp. 4–5](https://zenodo.org/records/8346384/files/a16int2005.pdf#page=5) defines $`S(h)`$ using the limit superior and asks for $`S(3)`$. He reports $`4\le S(3)\le6`$. See also the [book version](https://doi.org/10.1515/9783110925098.237) and his [1998 survey, printed p. 92](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7). The scan has $`S(3)\le6`$ even though some searchable text loses the lower stroke of that inequality.

This is the exact-sum convention, allowing repeated terms. The underlying basis itself is kept fixed when forming the limit superior. Its deletions are tested separately. When $`jB`$ is cofinite, so is $`(j+1)B`$ by adding any fixed member of $`B`$. Hence a gap sequence at order four excludes every smaller order.

## Predecessors and distinctions

* [Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7) obtained the general upper bound $`2h`$. [Lambert, Lê and Plagne, equations (4)–(7) and Sections 1 and 6](https://home.olemiss.edu/~leth/papers/additive_bases.pdf) distinguish $`X(3)=7`$, the maximum for a single regular deletion, from the undecided typical order. Their proof of Theorem 8 on order two uses a pair replacement and incompatibility of two bad elements. Our [upper bound](upper.md) compares the arrays of pair sums forced by two successive omissions. [Bienvenu, Girard and Lê, `1.4 and Theorem 9](https://arxiv.org/pdf/2002.03919) study the same typical order for translatable semigroups. The present proof at order three needs no invariant mean.
* [Plagne's exact-order question](https://doi.org/10.5802/aif.2064), tracked in [issue 1395](https://github.com/1337isnot1337/solved-conjectures/issues/1395), concerns the maximum $`X(h)`$. [Issue 1530](https://github.com/1337isnot1337/solved-conjectures/issues/1530) concerns simultaneous minimality, where every element is tested. Its [construction from order four up](https://github.com/1337isnot1337/solved-conjectures/tree/61caa87fb7107acc46becefc5ced671e540c3f3c/research/erdos-nathanson-simultaneous-orders) supplies the background on changing moduli, bounded-degree thinning and prescribed sums. It uses full Sidon uniqueness, which would preclude the supply of pairs needed here.
* [Erdős problem 881](https://www.erdosproblems.com/881) asks about infinite removal sets. [Guillabert and Camelo](https://arxiv.org/pdf/2612.07791v1) use residue restrictions and targeted repairs. [AAdityaisme's order-five argument](https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex) introduces auxiliary elements for repairs under pair constraints. [Xiao-Hui Yan, Theorem 1.1 and Lemma 3.1](https://arxiv.org/pdf/2612.11282v1) gives a construction starting at order three. In Yan's theorem the obstruction requires a triple in the deletion set. This does not give the individual deletion property needed here. Yan also uses individual new elements to replace lost representations.
* Our [lower bound](lower.md) singles out an increasing set of marks. The argument keeps uniqueness at those elements, allows abundant other pair representations, and uses [two modular exclusions in each direction](pairs.md#changing-the-modulus) when changing the ordinary class. The [assignment of auxiliary indices](gap.md) ensures that the new pairs created by the auxiliary elements themselves can be treated without further recursion.

The result determines $`S(3)`$. It does not determine the minimum or limit inferior of single-deletion orders in the extremal problem, the asymptotic constant for $`S(h)`$, or the existence of an integer basis minimal at both three and four.

## Bounded search on 11 December 2026

I screened the target before the claim and repeated the search before preparing publication. The initial record and the dated research links are on [issue 1575](https://github.com/1337isnot1337/solved-conjectures/issues/1575). Searches used Grekos, the S function, typical order, single deletions, exact order, asymptotic and additive bases, basis of order three, the survey identifiers, French variants, the bounds four, five and six and the names of the main follow-up authors.

* The searches included the two surveys and the associated publication lists, later papers on groups and semigroups, arXiv and DataCite records including Zenodo, figshare, ResearchGate and Valency Hub. I checked the Semantic Scholar forward results for the 2007 chapter, the 1998 minimal-basis paper, Cassaigne–Plagne, Plagne, Lambert–Lê–Plagne and Bienvenu–Girard–Lê. OpenAlex provided metadata but rate-limited the citation lists. The AMS PDF was unavailable through the direct link. The later sources above explicitly report the bound.
* I checked Omega issues, PRs, its research site and 2,902 problem files, 451 Principia Math statement and solution files, Lee Marshall's results and releases, formal-conjectures statements and PRs, Mathlib, Open Math Agents, Justin Sun Prize submissions, personal proof repositories, Hexagon and Palomar. The first scans used Principia revision `a1b337195`, Omega Problems tree `95712e4e4` and formal-conjectures revision `2fead132e`. Some checks used path, metadata or indexed searches. The large Open Math Agents tree was truncated, so I also searched its issues and PRs.
* The [881 discussion](https://www.erdosproblems.com/forum/thread/881), the associated proof claims, [336 discussion](https://www.erdosproblems.com/forum/thread/336), erdosproblemaday, aiXiv, OpenAI's manuscript index, mathdiscoveries.org, the two graph-theory-AI indexes, open-problems-catalog, count-ex-machina, Wikipedia updates and indexed social results were included. The direct Ulam URL for 881 returned 404. Social and text indexing can be incomplete.
* I compared both permanent branches, issue and PR history and recent project coordination. The adjacent results have the different quantifiers or orders described above. I found no prior determination of this exact value in the checked sources. This is a bounded search and cannot guarantee priority.

## Self-review

The written proof has had no independent review or journal refereeing. $`S(3)=5`$ for subsets of $`\mathbb N`$ is proved in Lean. See the [formalization scope](FORMALIZATION.md). The following are the critical checks in the written proof.

1. The upper bound uses only the replacement $`a+x=p+q`$ with all three other terms different from $`a`$. At most two appearances of $`a`$ need replacement for a sufficiently large target. The two missing sums are chosen in order. Nothing requires a common sequence of omissions.
2. In the thinning lemma, the number of protected vertices depends on $`L`$. Their deleted neighbors are above $`J`$. The threshold $`J`$ is therefore chosen after $`L`$, before the new labels. The difference exclusions remove only boundedly many pairs per sum. The infinitely many finer residue requirements use summable tail bounds separately.
3. The overlap step keeps the initial segment of the old class while excluding just a few classes from each new infinite part. The prime power is enlarged after the preliminary coverage threshold is known. The finite representatives for that modulus are taken from the old set, so introducing them costs no old uniqueness.
4. For the gap, the number of new labels is bounded in advance. A pair of mates is treated separately even when its sum is in the forbidden residue class. The prescribed singleton for every other eligible pair is positive at the larger scale. Coefficient comparison handles the two occurrences of a repeated auxiliary element and the possibility of using the same prescribed element twice. The argument for the second representative also allows a repeated old term.
5. Only the fixed segments pass to the limit. Nonnegativity protects both three-term coverage and the infinitely many required omissions through each cutoff.

## Finite checks

Run `python3 -I -B check.py` in this directory. The [script](check.py) tests actual integer values for the [finite part](finite.md) with two marks. It includes a full set of representatives modulo seven and smaller local configurations at three other moduli, with repeated old residues, a finite piece of the ordinary class and repeated summands. It assigns private indices only to pairs that use them. It examines all unordered pairs up to the largest relevant target, checks uniqueness at both marks, rules out forbidden four-term sums by complementary pairs, and checks the replacements when a second representative cannot supply an unrestricted pair sum.

| Modulus | Elements | Pair sums tested with multiplicity | Replacement cases |
| --- | --- | --- | --- |
| 7 | 13,151 | 2,353,652 | 12,992 |
| 11 | 3,709 | 366,586 | 3,702 |
| 13 | 2,189 | 172,296 | 2,179 |
| 25 | 1,163 | 70,351 | 1,147 |

These are finite tests of the local argument, independent of the proof. They do not construct the infinite basis, certify the probabilistic selection or establish an asymptotic assertion.
