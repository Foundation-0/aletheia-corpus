# SOP-27 · What the last place can tell us

BEDROCK_MARKER: YES

## Historical scope and prior work

I read the two reconstructed tables before choosing the finite-precision model. See [Rosenfeld and Hogendijk, pp. 40–49](https://www.jphogendijk.nl/publ/Rosenfeld.pdf#page=9), especially p. 42 and pp. 46–48, [Hogendijk on the lost treatise](https://www.jphogendijk.nl/samarkand.html) and [the translated circular lemma](https://www.davidboeno.org/GROEUVRE/CONIQUES/tusiII11.html). The local *Qānūn* text contains the quarter-degree directions at decoded lines 9088–9099 and 10332–10333. Its hash agrees with the repository’s mesh. The Kashi arithmetic and Tusi commentary files are catalogue evidence. I found no local text of the lost treatise, no basis for a decimal division attribution to al-Samawʾal, and no primary warrant for attributing every grid or the modern interpolant to Ibn Yūnus. The difference conventions and secondary sources are in [the study](study/README.md).

I inspected 27 heads, 9 unmerged heads and 8 open PRs before branching. The main-line zīj study already gives 18 and a floating-point route to 17. The open contraction work in #28 treats scaling, geometric defects and six leading digits. A search across [monotone approximations](https://link.springer.com/chapter/10.1007/978-3-031-98679-6_9) and [long accumulators](https://grouper.ieee.org/groups/1788/email/pdfhsP_kVVcoq.pdf) gives related precedents. The independent index interposition also returned tracks S90, S91, S138 and S140. Search relevance alone proves no transfer.

**N0** covers all historical methods, the algebra and analytic bounds, including the fold, finite order argument, width bound, interpolation remainder and rotation identity. **N1** is limited to a reproducible comparison in this repository, with quotient-by-quotient evidence, exact schedule minima, the specified grid counts and counterexamples. No claim of global priority.

## L0 to L5

**L0. Why inspect the last place?** Work backwards from a reliable ten-place table. A user needs the scale, the input, the decision rule and the intermediate values. A bare terminal numeral cannot distinguish them. The target was a reproducible certificate for all four.

**L1. Why can two answers be defensible?** The commentary’s chord halves to an exact tie ending 16,30. Rounding it upwards explains 17. The other input yields 19,16. The exact unit sine begins 0;01,02,49,43,11,14,44,16,26,18,28. A change of units moves a place. A change of input moves the root.

**L2. Why does one more place sometimes suffice?** A sum that falls on the wrong side of a grid boundary may still fall on the right side after division. At the unit scale the guarded quotient agrees for g=1, the full numerator for g=3. At radius 60 the corrected quotient before the place shift needs g=3. The shifted value already agrees at g=0. With the historical Table 2 input g=1 preserves all six columns relative to its own exact replay. The last two cases separate working error from input bias.

**L3. Why does this fail to scale uniformly towards the fold?** The secant factor tends to one. The exact robust radius inequality has maximum tolerable symmetric perturbation $(1-|c|)/3$. On the grid a fixed index occupies a half-open parameter interval of length $3u$. Overlaps change the number of locks. For 29° the fused ten-place counts are 17 and 16, and the staged floor iteration from zero loses 45 units at g=0. Order preservation forbids the proposed two-cycle. Multiplicity is real even with one final rounding.

**L4. Why distinguish low places from high places?** Nonnegative aligned summands can all attain their maxima, so a single upper endpoint fixes the required integer capacity. But discarding low places maps many remainders into one output, with different consequences for the next operation. No integer overflow theorem recovers a discarded residual. The binary case b=2,d=1,k=3 cannot attain the proposed two extra bits.

**L5. Why stop here?** A many-to-one observation does not determine a preimage. For a concrete proof, floor to step $u$ at inputs $u/4,3u/4$. Both return zero. Doubling before flooring gives zero and $u$ respectively. No function of the stored zero alone can return both correct next outputs. Equivalently a worst-case decoder of that observation has error at least $u/4$ on the pair, and the supremum over the entire cell is at least $u/2$. This is a finite information obstruction. It gives no physical dissipation estimate. Further causal attribution would require an additional witness, so there are zero further falsifiable consequences from this observation alone.

## U-1 to U-5

* **U-1 · Residual arithmetic.** The excess of successive cubes telescopes. Updating with the full cube on a retained remainder double-counts a term. Integer recomputation against the original constant catches this source mutation.
* **U-2 · Invariant intervals.** Checking both endpoint margins yields the exact cubic perturbation budget. `neighbors.py` checks 961 signed cases. The derivative bound alone loses this information.
* **U-3 · Shifted accumulation.** Compare all-aligned and widely separated coefficients. 6,258 parameter triples check the sharpness condition, and the padded and attainable maxima both need 31 sexagesimal places for the full ten-place input range.
* **U-4 · Table precision.** On data 1,0,1 the line, parabola and the Qānūn rule give 1/2, 1/4 and 0 at the midpoint. The analytic-plus-rounding advantage of the parabola starts at two, three and four base-60 places for 60, 15 and 1 arcminutes. These compare bounds, with no guarantee of pointwise dominance.
* **U-5 · Reflection.** Opposite components cancel exactly if the stored sine is negated. Separate flooring leaves a transverse displacement of $-Ru/2$ off the grid. The marking of the contact radius, the relative speed ratio of −2 and the absolute ratio of −1 are essential. A scalar matrix is generally full rank.

## Verification and failures retained

The initial three surviving guard deletions were hidden by downstream exceptions. Tests now isolate the precise rejection. Changing the final staged nearest numerator offset from 3 to 2 was equivalent because the remaining numerator is even and the divisor is 6. It is excluded from the kill total. Changing it to 1 crosses a reachable boundary. The distinct final suites are in `mutants.json` and `arithmetic.log`. No shared ledger was modified.

The optional offline index build wrote only scratch outputs. The combined build and second in-memory read hit the 96 MiB virtual limit. Separate fresh verification passed for 1,235 nodes and 6,660 connections. `interpose.json` also records the read-only run against the existing index. The mathematical verification ran with the same limit, no local Lake build, no GPU and no paid workload. The repository's own hosted heritage workflow includes a separate Lake job. `study/SHA256SUMS` covers the study, and `verify.log` records the isolated comparisons.

The final comparison rejected 23/23 generated source mutations and 20/20 selected arithmetic or source-digit changes, with successful baselines. The verifier has no AST Boolean conjunctions or disjunctions. The local vector sets generated 44 further rejections in three isolated modes. The private adapter in `zone_adapter.py` supplies the ancestor check for arbitrary path tests. The public checker accepts only its fixed sibling certificate and strict bytes, so these are adapter results. The public test suite exercises certificate substitution, link, file type, length, tie and signed-grid boundaries directly. No independent human review or proof-assistant verification of the new mathematics is claimed.
