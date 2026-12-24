# LPI-274C | Law-4 prior-art audit | 2026-12-21

## 1. Global status and recent progress
- **OPEN.** No generally accepted proof or counterexample to Frankl's 1/2 conjecture was located. Demontis's claimed 2024 full proof (https://arxiv.org/abs/2405.03731) has not settled the problem in the subsequent literature.
- Let c_UC be the infimum of the largest element frequency fraction over finite UC families with nonempty union. Power sets give c_UC <= 1/2.
- Established entropy milestones: Gilmer (2022) 0.01. Alweiss-Huang-Sellke, Chase-Lovett, Pebody and Sawin (2022-24) (3-sqrt(5))/2. Yu (2023)/Cambie (2022, revised 2025) ~0.3823455. https://arxiv.org/abs/2211.09055 | https://arxiv.org/abs/2211.11731 | https://arxiv.org/abs/2212.00658 | https://arxiv.org/abs/2212.12500
- Jingbo Liu (2023/24) proved a strict improvement over Yu-Cambie. ~0.382709087918735 was conditional on numerical hypotheses. https://arxiv.org/abs/2306.08824
- **Best arXiv preprint bound located:** Costa-Sadhu (Oct 2026) c_UC >= 0.3828852549667978, computer-assisted, also establishes Liu's predicted threshold. Jiang (Sep 2026) independently gives 0.38288525 and finite-size gains. https://arxiv.org/abs/2610.02295 | https://arxiv.org/abs/2609.08291
- **December frontier (unrefereed claims):** Chen-Zhang 0.38318. Quantavane 0.38331825996679779 (Dec 16). Peng 0.38452125. Astronage 0.3850905 (family-wise Lean proof reported). Wrona 0.38513. aiXiv 0.38880. https://hexagonmath.org/2612.00758v1 | https://quantavane.com/major-results/union-closed-sets-conjecture/ | https://aixiv.online/problems/frankls-union-closed-sets-conjecture
- **Major claimed breakthrough beyond 0.4:** Yang-Zhang >2/5. Qian >0.4000110449. Long >0.40168055558. Shao-Zhou >=2807169/6944990 >0.404200582002 (Dec 13, aiXiv). https://mathworld.wolfram.com/Union-ClosedSetsConjecture.html | https://hexagonmath.org/2612.02008v1 | https://hexagonmath.org/2612.01607v1 | https://aixiv.online/abs/2612.04396
- Other intermediate December claims include Correia 0.40111, Mira 0.4010002 and Ivers 0.4002 (Lean development reported). https://bigospeedrun.com/other/union-closed
- Highest publicly claimed numerical bound found: Wright (Dec 17) 18714460000/46299933333 >0.40420058200518, a parameter refinement of Shao-Zhou. independent proof assessment pending. https://bigospeedrun.com/other/union-closed
- These December proofs/certificates were not replayed for this rapid audit. The accepted/refereed baseline remains around 0.38234, with Liu's strict gain. the October arXiv result and December claims move the priority frontier substantially. https://epubs.siam.org/doi/full/10.1137/25M180874X
- 2024 arXiv: Das-Wu prove Nagel's kth-frequency bound for k>=3, and k=2 for |F|<=44 or >=114. Wu investigates remaining second-frequency cases. https://arxiv.org/abs/2412.03862 | https://arxiv.org/abs/2412.03863
- 2024-26: Colbert proves height <=3. Tian (Aug 2026) claims empty-set-free height <=4 and structural restrictions at height 5. A Dec 16 preprint claims strict majority through height 7. https://arxiv.org/abs/2412.18740 | https://arxiv.org/abs/2608.25147 | https://www.alphaxiv.org/abs/2612.union-closed-families-height-seven
- Other arXiv advances: Lu-Raz (2024) limits of Reimer conditions. graph formulation (2024, accepted 2026). Bouchard (2025) minimal lattice conditions. Hachimori-Kashiwabara (2025) Lean ideal-family average rarity. Ho (2026) generalized Boppana inequality with Lean. https://arxiv.org/abs/2405.10639 | https://arxiv.org/abs/2409.02221 | https://arxiv.org/abs/2503.00277 | https://arxiv.org/abs/2504.13454 | https://arxiv.org/abs/2601.19327
- Further related arXiv work: normalized families (2408.11213), generalized entropy (2412.18622), intersection inequalities (2501.03302), isomorphism (2501.02637). Jahangiri (Dec 2026) gives finite-size alpha+0.07/ln|F|, alpha=(3-sqrt(5))/2. https://arxiv.org/abs/2612.17059
- Additional title-search hits: symmetric UC families (2024) https://arxiv.org/abs/2411.06588 | weighted cube (Gendler 2025) https://arxiv.org/abs/2504.13347 | deletion-frequency lemma (Hu-Shi-Zhou 2025) https://arxiv.org/abs/2507.11008 | height-four averaging (Bouchard 2025) https://arxiv.org/abs/2509.12537 | size/height bound with equality (Bouchard 2025) https://arxiv.org/abs/2511.10608 .
- Other 2026 arXiv: Boolean polynomial reformulation https://arxiv.org/abs/2606.26191 | Isabelle verification of Aaronson-Ellis-Leader special case https://arxiv.org/abs/2609.20876 | prescribed k-set counts for layered Leck-Roberts-Simpson conjecture https://arxiv.org/abs/2609.11358 .
- Balla-Bollobas-Eccles (2012) proved the density >=2/3 case, and Karpas (2017) improved it to 1/2-c for an absolute c>0. Long's December preprint claims density >=17/48. https://igorballa.com/nov-30-UC.pdf | https://arxiv.org/abs/1708.01434 | https://hexagonmath.org/2612.01185v1

## 2. Exact FC thresholds (N0)
FC(k,m) is the least r such that every r distinct k-subsets of [m] force an abundant element in their support in every UC extension, including extensions with extra points. A non-FC witness permits abundant exterior points. Counts refer to generators, not the size of their union closure or the smallest possible FC configuration.
| m | FC(3,m) | FC(4,m) |
|---|---:|---:|
| 5 | 3 | 5 |
| 6 | 4 | 7 |
| 7 | 4 | 10 |
| 8 | 5 | 12 |
- Poonen (1992) gives necessary and sufficient nonnegative weight certificates. Vaughan (2002-04) develops local FC configurations. Johnson-Vaughan's foundational joint work is 1999 (a specific 2015 result was not identified). https://doi.org/10.1016/0097-3165(92)90068-6 | https://doi.org/10.1006/jcta.1998.2888 | https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.081/Henning/UCSurvey.pdf
- Morris (2006) gives FC(3,5)=3, FC(3,6)=4, FC(4,5)=5 and 7<=FC(4,6)<=8. characterizes FC families on <=5 points. https://arxiv.org/abs/math/0702348
- Maric-Zivkovic-Vuckovic (2012) formally certify the triple thresholds for m=5,6,7 in Isabelle/HOL. https://arxiv.org/abs/1207.3604
- Pulaj (2019 arXiv, 2021 journal) classifies triples on <=9 points and proves FC(3,m)=floor(m/2)+1 for every m>=4. https://arxiv.org/abs/1903.02317
- Maric-Vuckovic-Zivkovic (2019) formally classify all minimal FC and maximal non-FC configurations on six points, giving FC(4,6)=7. https://arxiv.org/abs/1902.08765
- Pulaj-Wood (2023 arXiv, revised 2025), Theorems 2.2-2.5: FC(4,7)=10, FC(4,8)=12, FC(5,7)=14, FC(6,8)=26, via SMT/exhaustive checks. https://arxiv.org/html/2301.01331v2
- Major Dec 2026 FC prior art: Mingchang Liu claims exact FC(4,9)=16, FC(4,10)>=20, refutes Pulaj-Wood lexicographic conjecture and proves Morris's asymptotic FC(k,m)=Theta_k(m^(k-2)). Exact certificates supplied. unrefereed. Faviel claims FC(4,m)=m^2/4+O(m). https://hexagonmath.org/2612.04284v2
- The thresholds above are universal forcing numbers. Inclusion-minimal FC subfamilies can have different generator counts and support sizes.

## 3. Largest verified ranges
- Established published coverage: |U|<=12 (Vuckovic-Zivkovic 2017). |F|<=50 follows with Lo Faro/Roberts-Simpson's minimum-universe counterexample inequality |F|>=4|U|-1. https://ipsitransactions.org/journals/papers/tir/2017jan/fullPaper.pdf#page=67 | https://arxiv.org/abs/1309.3297
- 2026 reported coverage: |U|<=14 (Astronage, independent replay reported by Long). |F|<=78 has an accepted Lean receipt. Long's latest unrefereed computer-assisted claim covers |F|<=520, any universe. https://hexagonmath.org/pdf/2612.01184v1#page=2 | https://isitsolved.com/lean/receipts/5442a35f91ab | https://hexagonmath.org/2612.01184v8
- No unconditional full 15-point result located. a bound on the size of a smallest counterexample is distinct from exclusion of every counterexample on a fixed ground set.

## 4. Exact half-tight families, no 1- or 2-sets
- Define tight by max_x |{S in F:x in S}|=|F|/2. this permits unequal frequencies. All-half (regular) families are a narrower case.
- **Literal min |S|>=3 (empty set forbidden): N0, no tight families for m=5,6,7,8 (indeed <=12).** Proof: adjoining empty set preserves closure and frequencies while increasing |F| by one, contradicting the established 12-point theorem. This is a direct corollary.
- If empty set is allowed and every NONEMPTY member has size >=3, tight examples exist: {empty,U}, and unions of disjoint blocks of size >=3 (e.g. partitions 3+3, 3+4, 3+5 or 4+4).
- Direct counting also classifies the empty-allowed case for m=5,6. With N=|F| even, incidence sum is at least 3(N-2)+m and at most mN/2. For m=5 this forces N=2. For m=6 equality forces all proper nonempty members to be triples, any two of which must be complementary by closure. Thus N=2 or 4, giving exactly the block examples above.
- Brinkmann-Deklerck (2018) enumerated all UC isomorphism classes through m=7, so exact tight lists for m=5,6,7 can in principle be extracted by filtering. They did not report a targeted tight classification in the checked source. m=8 was outside their enumeration. https://arxiv.org/abs/1701.03751 | https://cs.uwaterloo.ca/journals/JIS/VOL21/Brinkmann/brink6.html
- No published dedicated complete classification of the empty-allowed max-half subclass on m=5,6,7,8 was located. Distinguish this from regular/all-half analysis, second-frequency extremizers, and classifications of FC generators. https://samuelschlesinger.github.io/open-conjecture-formalizations/combinatorics/frankl/
- Verdict: empty-free equality and the elementary empty-allowed cases m=5,6 are N0. filtered enumeration through 7 is at most N1 absent new structural content. a genuinely new structural classification or independently certified complete m=8 classification is an N2 candidate, subject to specific priority checks.

## 5. N2 criterion for LPI-274C
- N0: any requested FC threshold, triple conjecture, finite Frankl verification on <=12 points, or exclusion of empty-free exact half-tight families on <=8 points.
- N1: Lean reproof of known thresholds, exact certificates for known FC patterns, filtering existing small-universe enumeration, or corroborating a reported record.
- **N2:** full proof/counterexample. a new rigorous universal bound exceeding the credible December priority frontier (~0.40420058200518 claimed). advancing beyond 14 points or 520 members with verified coverage. new FC(4,m) exact value beyond 9 or a sharp structural theorem beyond existing classifications. or new complete, nontrivial empty-allowed half-tight classification at m=8.
- Audit scope: Python urllib.request queried export.arxiv.org/api/query (4 requested phrases, submittedDate and relevance, up to 35 hits/query) and api.openalex.org/works (4 searches, 25 hits/query, all responded). Supplemental arXiv title/date and Boolean keyword queries and targeted source searches found papers missed by quoted phrases. OpenAlex date-sort was noisy. No exhaustive certificate replay or guarantee of priority across every 2026 preprint.
