# Layer-1 raw notes — classical Vietnamese *Toán pháp*

Phase-1 only. Layer-1 (15th–19th c.) kept apart from Layer-2 (Hoàng Tụy, Lê Dũng Tráng, Ngô, Hà, Vũ Hà Văn).
Probe: `t0_raw/toan_phap_probe.py` (this file records the run).

## RAG (read-only)

`epistemic_rag.sqlite` has `lpi:LPI-494` (bayt-al-hikma#43 + kernels#128), `lpi:LPI-497` (al-Kāshī / Ibn Yūnus scope), `lpi:LPI-498` (Jiǔzhāng / tiānyuán / wasan dispatch), and `op:banach_cubic_contraction` (al-Kāshī sin 1°, contraction factor L=1/625). No node carries *Đại thành toán pháp*, *Lập thành toán pháp*, or *Ý Trai toán pháp nhất đắc lục*.

bayt#43 text (`lpi494_weft104_bayt43_kernels103_128/raw_t0/bayt_al_hikma_43_body.md`): mark entities, relations, roles, quantities, conditions, time, uncertainty, negation, scope, modality, evidentiality apart from form. A feature that carries conceptual meaning is not expendable because another language encodes it differently. No universal invariant, no language superiority, no compute claim without a matched reasoning experiment.

kernels#128: end-to-end algebraic product count (schoolbook vs packed INT8/RNS), cold vs reusable packing, ordinary real arithmetic as a negative control. A unary reciprocal table does not change a Clifford product count.

## 1. *Đại thành toán pháp* / *Toán pháp đại thành* 算法大成

Traditional attribution: Lương Thế Vinh 梁世榮 (1441–1496). Volkov 2002 (*From China to Paris*, 369–410) and his later encyclopaedia article: the Hán-Nôm copies (A.2931; VHv.1152, copied 1944, judged a copy of A.2931) put his name on the first page and do not themselves prove a 15th-c. autograph. A print under Lê Dụ Tông, Vĩnh Thịnh (1705–1719), is reported on the Vietnamese Wikipedia summary of the same work. Operator inventory below is Volkov's problem census of the extant compendium, not a demonstrated autograph.

Census used here (Volkov, as given by vi.wikipedia and the longer Vietnamese contents list of the same census):

- 1–35 distribution. Explicit shape for problems 1–2: `y = a x`, `z = b x`, `x+y+z = n`.
- 36–42 plane areas (square, rectangle, trapezoid-like, circle). Circumference:diameter taken as 3:1.
- 43–69 proportions, rule of three, gnomon/shadow heights, purchase problems. The longer contents list also places double false position (盈不足) here.
- 70–85 root extraction and currency conversion.
- 86–93 multiplication, division, boat volumes, and divination procedures (the divination block is not a numerical operator).
- 94–131 plane figures: rectangle, circular segment, buffalo-horn, drum, ellipse, annulus, vesica ("eye"), isosceles triangle, a polygon built as adjacent trapezoids, a quadrilateral; also square roots, right-prism volumes, unit changes.
- A separate land-tax prose section.
- Closing material includes divination, a shadow-height problem, and excerpts from *Sunzi suanjing*.
- Large-number names (ức, triệu, kinh, …) on a 万万 step, with the step itself left unspecified in the text. That is a broken naming list, not a finished radix.

Procedures keep the Chinese problem / answer / 術 frame. Volkov's Nôm paper: the jargon uses some Chữ Nôm while the verbal formula stays the pre-Qing Chinese pattern. Hán carries the algorithm; Nôm glosses it.

### What is preserved from *Jiǔzhāng* (LPI-498)

- 衰分-style rational allotment. Probe: `y=2x`, `z=3x`, sum 12 gives `(x,y,z) = (2,4,6)` in `Q`. The Nine Chapters deer split (weights 5:4:3:2:1 of 5) is the ancestor template, not a claim that this compendium contains that problem: shares `5/3, 4/3, 1, 2/3, 1/3`, sum 5.
- 今有 rule of three and shadow proportions (similar right triangles, one gnomon).
- 盈不足 on affine data. Probe: `3x+1=10`, guess 4 excess 3, guess 2 deficit 3, returns `3` exactly. Two trials replace an algebraic rearrangement. Exact on affine functions only.
- 方田 catalogue: rectangle, isosceles triangle, trapezoid `(a+b)h/2`, circle at π=3, segment, annulus, drum.
- 少廣 root extraction (problems 70–85 and again in 94–131).
- Administrative compression is selection and relabeling (sừng trâu, hình trống, hình con mắt, a land-tax appendix), not a new quadrature theorem.

### Mensuration operators, with the error that is actually there

Polygon, heights measured. A chain of trapezoids is exact on the measured polygon. Probe: bases `(10,6)` height 4 and `(6,3)` height 5 give area `109/2`.

Curved boundary. Replacing the arc by the chord drops a circular segment. The Nine Chapters patch is `(c v + v^2)/2`. On the unit circle that patch lies below the true segment on the whole minor arc. Relative shortfall runs from `(3-π)/π = -4.507%` at the semicircle (the patch coincides with the π=3 disk rule: book area `3/2`, true `π/2`) toward `-25%` as the sagitta tends to 0 (book/exact → 3/4). Sample, R=1:

| v | book | exact | relative |
|---|------|-------|----------|
| 0.05 | 0.016862 | 0.020923 | -19.41% |
| 0.10 | 0.048589 | 0.058726 | -17.26% |
| 0.20 | 0.140000 | 0.163501 | -14.37% |
| 0.50 | 0.558013 | 0.614185 | -9.15% |
| 1.00 | 1.500000 | 1.570796 | -4.51% |

Liu Hui already called the arc-field rule imprecise and said the shortfall of a minor arc is worse than the semicircle (若不滿半圓者，益復踈闊). Nothing in the Volkov census shows that remainder copied into *Đại thành* as a certified bound. Disk areas in problems 36–42 use π=3, a flat `-4.507%` on the area, not an error term.

Four given sides. Area is not determined. Infimum 0 (a simple quad can be flattened while the quad inequalities stay strict). Maximum is the cyclic value. Probe: sides `3,4,5,6`, cyclic max `18.973666`; the same sides with diagonal `5.5` give `18.734994`. One extra measured diagonal makes the area the sum of two Heron triangles. The census lists a four-side quadrilateral; it does not, on the evidence read here, state a unique four-side formula. No Brahmagupta attribution.

Divination blocks (86–93 and the close) stay out of the operator list.

## 2. *Lập thành* — title, manuscripts, and the LUT that is not in them

`立成` in the Chinese calendrical genre means a ready-made table (授時曆立成 and its descendants), often read with linear or finite-difference interpolation (招差, which LPI-498 treats under Zhu Shijie / Guo Shoujing, not under a Vietnamese arithmetic manual).

Extant Vietnamese manuscripts titled *Lập thành toán pháp* are anonymous and undated: arithmetic introduction, a multiplication table, then a long illustrated section on plane areas (Volkov's encyclopaedia census, via the Tia Sáng translation). *Cửu chương lập thành toán pháp* is likewise of unknown author (a 1899 copy is on record). *Chỉ minh lập thành toán pháp* is Phan Huy Khuông, preface 1820, and opens with an abacus picture copied from Cheng Dawei's *Suanfa tongzong* (1592); Volkov 2013 compares it with the book Mikami saw in 1934. The brick-count story about Vũ Hữu 武有 (1437–1530) is later anecdote. His name on a ready-reckoner is traditional attribution, not a table we can open.

So the attested memory/compute trade in these manuscripts is the nine-nine digit table: exact one-digit products, then place-value addition. A square layout is 81 cells; the recited rhyme identifies commutative duplicates. Integer error is zero. Multi-digit multiplication becomes `O(d^2)` lookups and adds because a one-digit product was not a machine primitive.

### Modern probe (neon's 1/x model), unlabeled from Vũ Hữu

For `f(x)=1/x` on `[1,2)`, `max|f''|=2`, panel `h=2^{-k}`, exact-node linear interpolation satisfies

`err ≤ (h^2/8)·2 = 2^{-(2k+2)}`.

Empirical maxima sit just under the bound (`k=4`: `8.915e-4` vs `9.766e-4`). Neon's bit counts (10, 14, 18, 22, 26) are this exact-node bound.

They also store uint16. Half-ulp on values in `(1/2, 1]` is `2^{-17}`. Combined ceiling `2^{-(2k+2)}+2^{-17}`:

| k | uint16 bytes | exact-node bits | uint16 bits |
|---|--------------|-----------------|-------------|
| 4 | 32 | 10.00 | 9.99 |
| 6 | 128 | 14.00 | 13.83 |
| 7 | 256 | 16.00 | 15.42 |
| 8 | 512 | 18.00 | 16.42 |
| 10 | 2048 | 22.00 | 16.96 |
| 12 | 8192 | 26.00 | 17.00 |

uint16 saturates at 17 bits by `k=12`. The 8 KiB table does not buy 26 bits. uint32 nodes at `k=12` are 16 KiB and can carry the 26-bit interpolation bound. Cache cuts used only as model numbers, not a measured device: a 32 KiB working set and a 256 KiB working set.

Exact product tables under those cuts: 4-bit products, 256 B, inside 32 KiB; 7-bit products stored as uint16, 32 KiB, on the cut; 8-bit products, 128 KiB, outside 32 KiB and inside 256 KiB. A 1-cycle hardware multiply still beats an L1 load. The table wins where multiply is not a primitive (counting rods, abacus rhyme) or where the replaced operation is wider than the ALU. kernels#128's Clifford / Zorn product-count saving is that second case. A reciprocal LUT is a negative control for #128: it does not reduce those products.

External comparison, not Vietnamese text:

- Ibn Yūnus prosthaphaeresis: `cos A cos B = (cos(A+B)+cos(A-B))/2`. Two lookups and one add, and only on products of cosines.
- al-Kāshī: contraction factor `1/625` from `op:banach_cubic_contraction`. Six iterations pass 16 decimal digits (`6·log10(625) > 16`) with a few sexagesimal cells. A unary LUT at that precision needs about 53 bits, so `2k+2 ≥ 53`, `k ≥ 26`, which is `2^26` entries and leaves L2. Iteration wins once the table no longer fits. The nine-nine table wins on exact small integers. The approximate unary LUT wins only in a narrow band: hot unary, table resident, node width matched to `2k+2`.

## 3. Nguyễn Hữu Thận, *Ý Trai toán pháp nhất đắc lục* (1829), and Lê Quý Đôn

Volkov 2014: the weighted-distribution problems in *Ý Trai* are arranged to introduce 衰分 and to justify the general algorithm. That is didactic sequencing of an inherited operator.

Volkov's encyclopaedia account (Tia Sáng translation): eight chapters — operations on the calculating instrument, metrology, plane areas, weighted distribution, quadratic extraction, right triangles for remote survey, cubic extraction, and the rest of the traditional program — plus the author's glosses on terms and on why the rules hold. Completed 1829. He held high office, went to China between 1809 and 1813, and brought astronomical books back. That embassy is a transmission fact. It is not, on the chapter list above, a hybrid trigonometric or logarithmic operator inside *Ý Trai*.

A 2005 newspaper piece cites Hoàng Xuân Hãn for magic squares and "47 problems." Not confirmed from Volkov's chapter list in this pass. Left unverified. No log table and no sine table were found in the attested chapter list. Khâm Thiên Giám calendrical practice used Chinese astronomical tables, including later Shíxiàn material; those tables were not read here and are not identified with the 1829 arithmetic primer.

Lê Quý Đôn: no treatise in this corpus yielded a bare computational operator in this pass. Encyclopaedic notes are not an algorithm. Empty operator slot.

Verdict for all three authors: `HOLD_NO_PR`.

## 4. Hán-Nôm and bayt#43

Vietnamese (Hanoi): analytic, isolating, monosyllabic morphemes, six tones, no agreement and no bound case. Relational load sits on order, classifiers (`con` / `cái` sort animals against artifacts), serial verbs (`chạy ra`: manner then path), topic-comment particles (`thì`), and coverbs (`cho`, `bằng`, `ở`) for recipient, instrument, place. Chữ Nôm writes a semantic-phonetic pair or a phonetic loan. It does not write a triliteral root. In the mathematical manuscripts the same split appears one level up: the 術 frame is Hán, the gloss is Nôm.

Fixture, not a corpus measurement. The six syllables `ma mà má mả mã mạ` collapse to the single string `ma` when tone marks are stripped (`t0_raw/toan_phap_probe.py`). That is a 6→1 false merge at the tone, with zero inflection to coarsen. Dropping a classifier merges sorts. Fronting a patient into topic position (`cơm thì ăn rồi`) changes the information structure with no passive stem.

Cross-type map, as a question for bayt#43, not as a universal:

| family | where the role lives | what coarsening destroys |
|---|---|---|
| Arabic (templatic) | root + vowel pattern + case | distinct derived stems that share a root; the published 34–46% / 68–73% figures are instrument readings, not semantic loss |
| Turkish (agglutinative) | suffix chain order | scope that suffix order encodes |
| Sanskrit (inflectional) | Pāṇini kāraka, then vibhakti | the role, if only the ending is kept or only the ending is dropped; kāraka is already a role layer above the ending (LPI-496) |
| Vietnamese (isolating) | order, classifier, serial verb, topic particle, coverb, tone | those particles and the tone; there is no root lattice to keep |
| Japanese (mixed) | topic `は` plus agglutinative verb endings | neither a pure control nor a fifth pole |

Candidates worth pre-registering as conceptual content, then testing on aligned paraphrases: participant roles, quantity-with-sort, negation and modal scope, condition/time/evidentiality, referent identity under topic fronting and under zero anaphora. Vietnamese is the zero-inflection control. If tone-strip, classifier deletion, or topic fronting changes the inference, those are conceptual and stay out of the residual. If a role hyperedge already preserves the inference, the missing bound morphology was form. bayt#43 forbids treating that as a proved invariant or as a ranking of languages.

## Refusals

- The neon `1/x` Pareto is a modern cache model. It is not Vũ Hữu's algorithm.
- Segment shortfall is a scalar area gap. It is not a Lê cycle and not a Tuy cut.
- A calendrical linear table has Archimedean truncation `h^2/8`. It is not a p-adic Newton polygon and not an Ngô δ-invariant.
- π=3 and the arc-field shortfall are inherited Jiǔzhāng practice. They are not exact a-priori bounds written in *Đại thành*.

## Probe run (2027-01-01)

```
y=2x, z=3x, sum 12 -> 2, 4, 6
deer shares 5/3, 4/3, 1, 2/3, 1/3 sum 5
ying-bu-zu root 3
(3-pi)/pi = -4.507034e-02
segment relative: v=0.05 -0.194; 0.10 -0.173; 0.20 -0.144; 0.50 -0.091; 1.00 -0.0451
shallow limit -0.25
quad 3,4,5,6 cyclic max 18.973666; diagonal 5.5 -> 18.734994
trapezoid chain 109/2
uint16 bits at k=4,7,8,12: 9.99, 15.42, 16.42, 17.00
exact-node bits at those k: 10, 16, 18, 26
4-bit product LUT 256 B; 8-bit product LUT 131072 B
al-Kashi L=1/625: 6 iterations for 16 decimal digits
tone strip: six syllables -> {ma}
```

## 5. Round 2 — bayt#43 feature vector (answer to the dimension-0 hold)

Probe: `t0_raw/bayt_feature_probe.py`. Fixture of 7×8 declared minimal pairs. Not a corpus, not an inference arm, not a ranking of languages. Swahili is in the fixture only; nothing is trained.

Protocol set from `LPI494_CONVERGENCE_AND_PROTOCOL.md` §2.2: Arabic, English, Turkish, Japanese, Swahili. Vietnamese is the added isolating row. Sanskrit is an extra inflectional row (LPI-496), not a substitute for any of the five.

Dimension `d = 8`. Coordinates, in order: polarity, role, scope, tense, evidential, topic, sort, residual.

A coordinate is 1 when the two surface strings are still unequal after that language's coarsener. All 56 pairs are pre-distinct (`pre=11111111` on every row), so every 0 is a coarsener-induced merge.

Coarseners: Arabic drops pattern vowels; English strips quotes plus a short inflection list; Turkish deletes `+affix`; Japanese deletes `+affix`, the particles `{wa, ga, wo, ni, de, mo}`, and a `#reading` gloss; Swahili deletes bracketed affixes; Vietnamese strips combining tone marks and the classifier tokens `{con, cái, chiếc, quả, cây, hột, tấm}`; Sanskrit keeps only `*stem*` interiors.

Vectors (`d_H` to the all-ones vector is the induced-merge count):

| lang | v | merges |
|------|---|--------|
| ar | 10111110 | 2 role, residual |
| en | 11111110 | 1 residual |
| tr | 00100100 | 6 polarity, role, tense, evidential, sort, residual |
| ja | 01000000 | 7 all except role |
| sw | 01101100 | 4 polarity, tense, sort, residual |
| vi | 11111100 | 2 sort (`một cây xoài` / `một quả xoài` → `mot xoai`), residual (`ma` / `má` → `ma`) |
| sa | 10101100 | 4 role, tense, sort, residual |

Hamming from Vietnamese, denominator 8:

`d_H(vi,en)=1`, `d_H(vi,ar)=2`, `d_H(vi,sw)=2`, `d_H(vi,sa)=2`, `d_H(vi,tr)=4`, `d_H(vi,ja)=5`.

The single vi–en mismatch is sort: English `sheets`/`rolls` stay distinct under inflection stripping; the Vietnamese classifier drop merges one noun. The vi–ar mismatches are role (Arabic causative `kataba` / `'aktaba` both go to `ktb`; Vietnamese name order stays) and sort (Arabic feminine `-t` in `katabat` stays; the classifier drops). Tone-mark removal does not touch `đ`, which is a letter. The tense pair would stay split even if `đ` were folded (`da an` vs `se an`).

Skeptic's uint16 remeasurement is the empirical floor: `k=10` and `k=12` both `7.629e-6` (17.0 bits) at 8192 B. The exact-node 26-bit figure needs wider nodes (float64 nodes at `k=12` are 32768 B in that remeasurement). The joint claim 8192 B / 26 bits / one FMA stays false. Nine-nine rhyme remains the attested LUT.

Shipping verdict on the fixture: still `HOLD_NO_PR`. The dimension and the distances are measured. A matched inference arm is not.

## 6. Round 3 — wall check after the lock

`DISCOVERY_MAP_LPI499_TOAN_HOC.md` locks every row at `HOLD_NO_PR`. This seat does not edit that file.

Arc-field absolute gap `e(v) = (cv+v^2)/2 - exact` on the unit circle, symmetric difference `h=1e-6`:

`e'(0.2) = -0.133333333222`, `e'(0.5) = -0.077350269190`, `e'(0.8) = -0.016496580879`.

`e` decreases on a 1000-point grid of `(0,1]` and `e(1) = (3-π)/2`. The gap is a smooth function of one sagitta. It stays on the Layer-1 scalar row. Lê cycles stay on the Whitney umbrella, the swallowtail transversal, and the Lee–Yang curve `(1+x)(1+y)=4`.

No typed map from the nine-nine rhyme, the arc-field patch, or the Hán-Nôm gloss into a δ-invariant or a Newton slope. Seq 8’s nodal trace, sign-glide, and Cartier torsion stay on the Layer-2 row.

al-Kāshī footnote, as locked in §2: from a unit seed, five iterations give 13.98 digits and six give 16.78. Inside radius `1/50`, five give 15.68 and six give 18.47. Majorant `L=1/625`.

The `d=8` fixture remains a hand-pair distance. It does not add Vietnamese as a probe of `bayt-al-hikma#43`.
