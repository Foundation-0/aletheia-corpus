import ast
from pathlib import Path
cases=ast.literal_eval(Path('cases.txt').read_text())
s='''# Scope improvements on 27 December 2026

The twelve families below give 2,940 positive distances across twelve separate checks. Each family has its own distance list. The largest reduction is two units, attained in six cells.

The earlier column gives the smallest upper bound I located for each cell. The new column gives the maximum mark attained by the linked family. The last column counts positive differences, including those from zero.

| Rows n | Gaps k | Earlier | New | Reduction | Distances |
|---:|---:|---:|---:|---:|---:|
'''
for n,k,m,o in cases:
 s+=f'| {n} | {k} | {o} | [{m}](data/n{n}k{k}.txt) | {o-m} | {n*k*(k+1)//2} |\n'
s+='''
## Comparison sources

The comparison for every row comes from [Shehadeh, Kingsford and Kschischang, Table 1](https://doi.org/10.1002/jcd.22009). The upper entry in each cell is the authors’ result. The parenthesised number is an older bound. [Table I of the preprint](https://arxiv.org/pdf/2502.19517v2#page=3) gives the same values for these rows.

[Ten upper bounds for difference triangle sets, Table 1](https://aixiv.online/pdf/2612.07819) and the [live list of verified results](https://beatarxiv.org/) contain improvements for other parameters. For example, the entry for twelve seven-mark rulers fell from 298 to 297 and then to 292. None of the twelve cells claimed here appears in either update.

The [dated snapshot](sources.json) includes the relevant journal rows, the December results and every difference triangle set entry found on the live list. A missing entry contributes no bound. I also searched publication and repository indexes for later results under the singular and plural forms of the problem name.

These are strict improvements over the best published bounds located in that review. No claim of optimality, independent priority over unindexed work or acceptance by a table maintainer follows from the proofs.
'''
Path('deliverable/FINDINGS.md').write_text(s)
