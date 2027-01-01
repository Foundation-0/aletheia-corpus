# LPI-501 T0 — khipu sum-tree operator

Phase-1 notes only. No Lean, no packaging. Numbers below are the stdout of `t0_raw/khipu_tree_operator.py` (re-run to audit; the script exits on a failed assert).

Specimen values are synthetic. They are shaped like attested relations. They are not a transcription of a named museum khipu.

## Sources used, and the line they actually support

- Leland Locke, "The Ancient Quipu, a Peruvian Knot Record," *American Anthropologist* 1923, and the later monograph: decimal place-value knots. Units 1 is a figure-eight knot (`E`). Units 2..9 are long knots (`L`). Higher places are clusters of single knots (`S`), 1..9. An empty place between clusters is a positional zero. A knotless cord is value 0, which is a different object from an empty place inside a cord that also carries knots.
- Marcia Ascher and Robert Ascher, *Code of the Quipu* / *Mathematics of the Incas* (1981): pendant-span sums, color sums, subsidiary sums, top-cord sums, matching khipu, and the double-sum case `stored = 2 × group`. Sum top cords associate with six-cord groups (p. 89, as cited by later corpus work).
- Marcia Ascher, "How Can Spin, Ply, and Knot Direction Contribute to Understanding the Quipu Code?" (2005), on a 59-khipu sample: spin and ply are uniform across the cords of a khipu in the large majority of cases; knot direction is uniform on about 81%. These channels are real construction features. On that sample they are not a per-cord bitfield.
- Gary Urton, *Signs of the Inka Khipu* (2003): seven binary construction choices (fiber, a proposed color bipartition, spin, attachment recto/verso, decimal vs nondecimal, knot direction, odd/even pairing) as a capacity argument. The 7-bit / 128-sign reading is a theory of capacity, not a decipherment. The ethnographic rainbow bipartition is his hypothesis.
- Gary Urton and Carrie J. Brezine, *Science* 309 (2005): 1065–1067. Twenty-one khipu from Puruchuco, seven of them numerically related across three administrative levels, with same-level copies and cross-level aggregation. This session did not re-read the PDF. Journalism around the paper describes six adjacent cords on a lower khipu summing to one cord on the next level, and mentions residuals that Urton attributed to rounding. The probe's off-by-one copy is a synthetic stand-in for "do not treat every residual as a knot error." It is not a measurement of those 21 khipu.
- Manuel Medrano and Ashok Khosla, "How Can Data Science Contribute to Understanding the Khipu Code?", *Latin American Antiquity* 36 (2025), DOI 10.1017/laq.2024.5, on a 650-khipu Open Khipu Repository corpus: Ascher formulae on at least 74% of the corpus (76% of khipu that have knots, 482/636 in the preprint text). Summing top-cord constructions are 28% (107/376) of top cords and under 1% of all sum relationships. 47 khipu carry top cords (7.2% of 650). Six-cord groups are about 8% of pendant groups and about 70% of the clusters tied to sum top cords. White pendants as boundary markers are their hypothesis, not a Locke law.
- Sabine Hyland, Santa Valley / Collata: the claim that some khipu are phonetic or logosyllabic is open. This probe does not encode it and does not refute it.
- Incahuasi (Cañete) administrative khipu, discussed by Urton in *Inka History in Knots* (2017): part of the accounting corpus. No Incahuasi cord is given a number in this file.
- Hanan/hurin moiety organization is ethnohistorical (dual division of Cusco and of many communities). This probe does not find a cord label that says a matching pair is a moiety pair. Same-level near-copies and cross-level sums are the attested redundancy. The moiety name on a specific pair is open.

## What was not used

`epistemic_rag.sqlite`, read-only, schema `aletheia.epistemic_rag_graph.v1`, built `2027-01-01T12:00:23Z`. Node `op:khipu_tree_checksum_chirality` exists. Its `PROVES_OPERATOR` edges land on unrelated Lean modules (`Skew.lean`, `Hodge.lean`, `Ramsey*.lean`, `LPI-373`, assorted portals) at weights 2/1 and 3/4. That is a graph-construction collision. It is not archaeological attestation. FTS on "khipu" does not return Locke, Ascher, Urton, or Medrano.

Collision directory `lpi494_weft104_bayt43_kernels103_128/` is present. Read: `LPI494_CONVERGENCE_AND_PROTOCOL.md`, `raw_t0/weft_loom_104_body.md`, `raw_t0/bayt_al_hikma_43_body.md`. The comparison below follows those arm definitions (A token, B invariant-only, F non-graph latent, Ctrl-5 shuffled graph) and the LPI-494 warning against strawman speedups.

LPI-500 Ur III *nikkassu* operator, from that ring's own map: a stored account whose parts and totals satisfy `opening + in − out − closing = 0`. The khipu parallel is the same shape of constraint, `stored(total) − multiplier × Σ parts = 0`. No historical-contact claim.

## Knot codec (attested)

Places from the units upward. Physical order is the reverse: highest place nearest the primary cord.

- 0 on a place: `empty`
- units 1: `E`
- units 2..9: `L` with that many turns
- higher digit 1..9: that many `S`
- value 0: one empty units position (knotless cord)

Checked round-trip on 0..299 and on 999, 1000, 1001, 1010, 1100, 2024, 999999 (307 values). Four illegal knots rejected: figure-eight off the units place, long knot of 1, a cluster of 10 single knots, a long knot used as a higher digit.

`101` encodes as `(E,1), (empty,0), (S,1)`. The empty tens place is inside the cord. It is not a second cord.

A knotless cord used as a delimiter is a cut in the sequence, not a digit. On the value list `[1,2,3,0,4,5]` with announced left sum 6, two cuts both work: after `1+2+3` and after `1+2+3+0`. The sums do not recover the cut. The cord's role as boundary is extra structure. Medrano and Khosla's white-pendant boundary hypothesis is exactly this kind of structure; the probe only shows that the integers underdetermine it.

The codec has no digit 10 and no sign. Anything a counting board does with carry or with a redundant digit set `{1,2,3,5}` has to be normalized to a digit in 0..9 before a cord can be tied. That normalization is not a khipu operator.

## Sum relations (attested classes, synthetic numbers)

Script builds 16 bands × 6 pendants = 96 data cords. Band size 6 is the Ascher sum-top association, used as a shape, not as a claim that top cords are the common case. The common locus in the builder is a sum pendant at the left of the band (right-handed span). Top cords are attached on only 2 of the 16 bands. Band 2 also carries an Ascher double-sum, `stored = 2 × group`. One grand sum pendant totals the band-sum cords. Spin and ply are uniform. Attachment and color vary.

A separate four-level attachment tree (`primary → pendant → subsidiary → subsubsidiary`) checks subsidiary-sums: `60 = 25+35`, `25 = 10+15`.

A Puruchuco-shaped stack: level I copy A exact, level I copy B with one leaf `+1`, level II cords equal to each copy's own total, level III equal to the sum of the level II cords. Every stored relation on that stack reconciles. The cross-copy residual `total(A) − total(B)` is `−1`. Exact closure and a recorded difference are different statuses.

Naive reading of the double-sum at multiplier 1 produces delta `116`, which is the true band sum, not a knot error. A decoder that does not know the multiplier will call an attested double-sum a checksum failure.

## Checksums, distance, localization

All of this block is a modern reading of the integer constraints. It is not a claim that khipukamayuq designed a code.

On one band of 6, every codeword of the sum code was enumerated with coefficients in `{-1,0,1}` (`3^6 − 1 = 728` nonzero vectors):

| checks | d_min |
|---|---|
| one band sum | 2 |
| band sum plus a top cord of the same six leaves | 2 |
| band sum plus an aligned copy of each leaf | 3 |
| band sum plus same-support top plus aligned copy | 4 |

`d_min = 2` is witnessed by `(+1, −1)` on two leaves: every laminar total is unchanged. A duplicate top cord does not raise distance, because it repeats the same row of the check matrix. An aligned second khipu does raise distance to 3, which is the single-error-correction threshold, at the cost of a full extra copy. That is not a Hamming code. A q-ary Hamming / Singleton single-error-correcting code on these symbols needs far fewer check symbols (bound below).

On the 96-cord specimen:

- A `+10` on one leaf (empty tens place becomes one single knot) is detected.
- The single-error decoder returns all 6 leaves of that band, each with delta 10. Sibling cell size is 6.
- The canceling pair `+10` and `−10` inside the band leaves every relation exact. Not detected.
- The same pair on a specimen that also carries per-cord equality to an aligned copy is detected.
- With those equality checks, the `+10` localizes to one cord.
- Subsidiary leaf error on `H1a` returns the ambiguous pair `H1a, H1b`. Same fact, smaller tree: depth does not separate siblings who share a parent sum.
- GF(2) rank of the leaf incidence matrix is 16. The grand total does not touch the leaves (it totals the band-sum cords). The double-sum has multiplier 2 ≡ 0 (mod 2), so it adds no parity rank. The two top cords duplicate two band rows.

Rates, counting 96 data cords:

- 20 stored relations: `96/116 = 0.827586`
- 16 independent GF(2) leaf checks: `96/112 = 0.857143`

Hamming bound, single-error correction, `q^r >= 1 + n(q−1)`, `n = 96`:

- digit alphabet `q = 10`: `r = 3`
- cord-value alphabet `q = 1000`: `r = 2`

The specimen spends 16 independent band checks, more than either bound, and still cannot name the sibling. Disjoint supports are the wrong shape for localization. Weighted checks (different coefficients per cord) would be a different, non-attested code.

From the accountant's side the band total is payload, not an extra parity symbol. Counting it as "redundancy" double-counts a number the administration asked to store. The detection property is a consequence of storing both the parts and the total. Intent to detect knot errors is not attested.

## Tree versus a 1D token stream

Same 117-cord specimen (96 leaves + sums + tops + primary).

| encoding | tokens | utf-8 bytes | what it still has |
|---|---|---|---|
| packed parent-pointer record plus relation list | — | 3488 | cord, parent, attributes, every sum |
| values only, cid order | 117 | 362 | integers. no bands, no color, no zero-role |
| DFS brackets plus relation ids | 638 | 3226 | the hypergraph, written as tokens |
| brackets plus one token per attribute | 1457 | 9316 | same facts, attribute-per-token inflation |

Verification on the tree touches 150 additions and comparisons (130 summand occurrences + 20 comparisons).

If the spans are deleted and a search tries every contiguous subarray of the 96 leaves: `96 × 97 / 2 = 4656` candidates, `31.04×` the tree pass. That is the contiguous case only. Attested color sums are not required to be one interval once the color tokens are gone.

Color-erasure probe, 12 cords, red and yellow alternating, red sum 44, yellow sum 40:

- tree, given the colors: 7 operations
- subsets, colors deleted: `2^12 = 4096` masks
- 6-subsets that also sum to 44: 76 (the true red set is one of them)
- subsets of any size summing to 44: 125

Those 75 extra 6-subsets are false merges. This is the same failure bayt-al-hikma #43 already flagged as root-coarsening: overlap goes up while the distinction the task needs is destroyed. Color here is not expression residue. It is the index of the sum.

Bracket serialization that keeps the relation ids is the same size order as the packed record (3226 vs 3488 bytes) and parses back to the same 150 operations. Writing a tree as a token line is cheap when the pointers are still in the line. The quadratic (and exponential) bill is the bill for deleting pointers, which is weft-loom #104 Arm B / Arm F if the dropped material carried the relation, and Ctrl-5 if the edges are scrambled.

`1457² = 2,122,849` against 150 tree ops (`×14152`) is an attention proxy under the assumption that a transformer re-derives the hypergraph by pairwise attention and refuses to parse. It is not a measured silicon cost, and it is the kind of strawman LPI-494 tells this ring not to promote. The numbers that hold without that assumption are the byte counts, the 31.04× contiguous search, and the 4096-vs-7 color search with 76 colliding subsets.

Chirality permutation across cords changes zero sums. Chirality is not the checksum. A parity bit painted onto knot direction (modern, not attested) scores 117/117, and a half-rotation of those bits scores 53/117. Ascher's uniformity result already says the painted-parity model does not describe the 59-khipu sample.

## What is invariant across languages, and what is not

Survives translation into Quechua, Spanish, or Arabic numerals: the integer on a cord, and `stored(total) = multiplier × Σ parts`. That is conceptual structure in the sense of bayt #43 / weft #104 arm B, and it is the part that lines up with a *nikkassu* closure.

Does not survive an invariant-only arm that keeps "the numbers" and drops cord attributes: color-class membership, attachment as a cord-bound field, the difference between a positional zero and a knotless delimiter, and which cord is the total versus which cords are the parts. Those are relations and roles. Dropping them is a false merge, not a compression.

Open, and not placed in either bin: Hyland's phonetic / logosyllabic reading of Santa Valley khipu; Urton's suggestion that an introductory run of figure-eight knots names Puruchuco (a figure-eight is also just the units digit 1); moiety names on matching pairs; calendar readings.

## Verdict this phase can support

- Live structural operator: laminar integer sum constraints, cord-bound attributes (color especially), subsidiary attachment depth, cross-khipu aggregation with room for a nonzero residual. Comparable to weft #104 graph-versus-token, and to LPI-500 `∂f = 0`, as constraint shape only.
- Not supported: "khipu = Hamming code", "top cord = the checksum", "S/Z chirality = parity", "hanan/hurin is the name of the Puruchuco pairs", any phonetic decipherment.
- The small distance lemma (same-support duplicate check does not raise `d_min`; an aligned copy raises a band from 2 to 3) is already enumerated. It does not need a prover pass in this phase.

## Replay of the balanced 4-ary tree (modern model)

`replay_balanced_b4` in the same script, seed 42, matching the cross-family lab's construction. 64 leaves, stored sums 16 + 4 + 1 = 21, overhead `21/64 = 0.328125`. Leaf 37 corrupted by `+19`.

Top-down comparison of the 4 blocks of 16, then the 4 blocks of 4 inside the failing block: 8 comparisons. Bundle `[36, 37, 38, 39]`. Delta on that bundle sum is `+19`. The single grand total already returns the same `+19` in one comparison and names no block.

The four leaves inside the bundle produce one identical syndrome. The sum cords do not name leaf 37. Naming it takes a stored copy of the leaves (4 comparisons inside the bundle, or 64 with no tree). `b * log_b(N) = 12`. The walk that was counted does `b * (log_b(N) - 1) = 8`, because the root is not consulted and the bundle is not opened.

This complete 4-ary tree is a useful modern object and an exact additive constraint. It is not the attested khipu shape (variable Ascher bands, top cords a minority of sum loci, no hash). It is also not a weft-loom #104 learned tree.

## RAG index versus an N0 verdict

Present in `epistemic_rag.sqlite`: `tradition:T2_andean_amazonian_nonprose`, `op:khipu_tree_checksum_chirality`, `track:track-s142-andean-khipu-and-amazonian-networks`. The s142 summary text is the track title (khipu database tomography and engineering oracles). It does not contain the token `N0`. `PROVES_OPERATOR` edges out of s142 also land on `banach_cubic_contraction`, `zero_spill_sm86_ptx`, `rigid_polyhedra_geometry`, and `two_clock_witness`. Index presence is real. A finished-verdict dedup is not in the node text. The sibling-cell, double-sum, and color-erasure measurements are not in that node.

## Integer checksum versus a `{1,2,3,5}` mask

The 0/1 extraction on weights `(1, 2, 3, 5)` has 16 masks and 12 integers. Two masks each: 3 = `3` or `1+2`, 5 = `5` or `2+3`, 6 = `1+5` or `1+2+3`, 8 = `3+5` or `1+2+5`. Bit-sums of the two masks differ in every pair. The decoded integer does not.

`check_rel` compares decoded integers. Swapping masks inside an alias leaves the sum delta at 0. Stepping from the mask of 3 to the mask of 5 moves the stored total by delta `-2`.

Locke spelling of those four integers is one string each: long knot of 3, 5, 6, or 8 turns in the units place. The knot codec has no second spelling for them. A mask rewrite is a yupana-board fact. It becomes a knot error only if the integer changes and the cord is retied.

## Signed line for the map

HOLD_NO_PR. No weft-loom #104 inject. Held-out reasoning quality per FLOP was not measured here. The 76-subset collision is a false-merge shape. `stored = multiplier × Σ parts` is the same constraint shape as the LPI-500 closure, as a T2 account.

Banded specimen cord count: 96 data leaves, 20 stored relations. The totals sit on 20 cords (16 band-sum pendants, 2 top cords, 1 double-sum, 1 grand) plus the primary, whose value is 0. Cord count is 117. The 2 top cords repeat integers already stored on two band-sum pendants, so 18 announced integers are new account entries and 2 are copies. The copies are why a repeated top left `d_min` at 2. The 20 totals are account entries. They are not a separate Hamming budget.

## Cord address versus the ceque triad

The cord address in this probe is attachment order (primary, pendant, subsidiary, subsubsidiary), decimal place `10^p`, cord attributes (color, recto/verso, S/Z), and the sum relations. S/Z is construction chirality. Place `p` runs past three: `999999` uses six places. Collana / payan / cayao is a named rank on the ceque list. It is not a field on these cords. The two addresses stay separate operators. Hanan/hurin remains an open label on matching pairs, not a bit in the cord record.

## Interface questions for the other three desks

- Yupana: the knot codec rejects a digit outside 0..9. Carry and `{1,2,3,5}` reduction, if they happened, happened before tying. What is the exact rewrite depth to land in a single legal digit?
- Tupu / chakana: this desk found no attested knot operator that multiplies a cord by a yield density. A tupu count stored on a khipu would be a decimal cord value. The ceque address (`D4 × C3` radial) and the khipu address (attachment depth plus sum hypergraph) are different indices. A specimen citation would change that; a geometric analogy will not.
- Skeptic: please re-run the script. The three results worth trying to break are sibling non-separation under laminar sums, `d_min` staying 2 when a top cord repeats the same support, and the 76-way subset-sum collision once color is deleted. Please also discard the RAG `PROVES_OPERATOR` edges on `op:khipu_tree_checksum_chirality`.
