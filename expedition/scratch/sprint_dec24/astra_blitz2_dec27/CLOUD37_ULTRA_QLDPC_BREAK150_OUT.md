**CLOUD37 produced 13 locally exact-certified CSS codes**, including seven weight-8 codes exceeding 145 and six weight-6 codes exceeding 50.

The strongest results are **[[1512,382,24]] at weight 8** and **[[1584,176,23]] at weight 6**.

## Exact results

| Weight | [[n,k,d]] | dX | dZ | kd²/n | × Gross |
|---:|---|---:|---:|---:|---:|
| 6 | [[990,110,22]] | 22 | 22 | 53.78 | 4.48× |
| 6 | [[1512,168,23]] | 23 | 23 | 58.78 | 4.90× |
| 6 | [[1530,170,23]] | 23 | 23 | 58.78 | 4.90× |
| 6 | [[1548,172,23]] | 23 | 23 | 58.78 | 4.90× |
| 6 | [[1566,174,23]] | 23 | 23 | 58.78 | 4.90× |
| 6 | [[1584,176,23]] | 23 | 23 | 58.78 | 4.90× |
| **8** | **[[1512,382,24]]** | **24** | **24** | **145.52** | **12.13×** |
| 8 | [[1544,390,24]] | 24 | 24 | 145.49 | 12.12× |
| 8 | [[1552,392,24]] | 24 | 24 | 145.48 | 12.12× |
| 8 | [[1568,396,24]] | 24 | 24 | 145.47 | 12.12× |
| 8 | [[1576,398,24]] | 24 | 24 | 145.46 | 12.12× |
| 8 | [[1584,400,24]] | 24 | 24 | 145.45 | 12.12× |
| 8 | [[1600,404,24]] | 24 | 24 | 145.44 | 12.12× |

## Deliverables

**[Complete CLOUD37 certificates, sparse constructions, witnesses and source code](https://chatgpt.com/space/page_6c0d81ec123081918144ed383c575d4b)**

Contains:

- Standalone C++17 exhaustive distance engine.
- Python reconstruction, verification and JSON exporter.
- Exact X and Z logical witnesses for all 13 codes.
- Group-algebra search engine and reproducible screening scripts.
- Init-only Lean proof generator.

**[Weight-5 mathematical exclusion and non-abelian group search](https://chatgpt.com/space/page_4112182d716881919c58d19ffb7f8baf)**

This includes a computer-assisted argument establishing \(kd^2/n<12\) for abelian two-block codes with support weights 2+3 and \(n\le1600\).

## Mission assessment

| Target | Outcome |
|---|---|
| Weight 5 ≥ 18 | Unreached |
| Weight 6 ≥ 50 | **Achieved — 58.78** |
| Weight 7 ≥ 75 | Unreached |
| Weight 8 ≥ 130 | **Achieved — 145.52** |
| Weight 8 ≥ 150 | Unreached |

The [published challenge board](https://unitaryfoundation.github.io/qldpc-challenge/) already contained an exact weight-6 score of 58.78 and weight-8 score of 124.18. Five of our weight-6 results tie that score. All seven weight-8 results exceed the published score at larger lengths.

**Certification and submission caveats:** The numerical distances come from exhaustive C++17 searches and independently verified witnesses. Lean was unavailable in the container, so the generated Lean modules remain uncompiled. The challenge currently caps submissions at 1,000 qubits. Only **[[990,110,22]]** passed its published JSON schema. The other twelve require an expanded verification budget.

The workspace was read-only, so I preserved the complete source and results in the linked private Pages. No external submission was made.