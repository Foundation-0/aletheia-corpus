import csv
from pathlib import Path
R=list(csv.reader(Path('results/comparison.txt').read_text().split('score maxima')[0].splitlines()))[1:]
lines=['''# Capacity gains at four check weights

Seven codes score above 32 on `kd²/n`. The highest score here is `3751/115` for the 230-qubit code. The largest gain at 180 qubits or fewer is six logical qubits, from 24 to 30 at distance seven. At distance 13 the 142-qubit code raises the limit from 14 to 18.

In each table, the budget is at most `n` physical qubits, at least the stated distance and at most the section's check weight. Both error types have that distance. Each link gives the matrices and witnesses.

* **Single** is the largest listed capacity, including distances supported only by upper bounds.
* **Sum** allows unlimited copies of eligible entries and nine earlier results.
* **Others** also allows all the other codes in this collection.
* **Gain** subtracts Sum from the new capacity. The [comparison](results/comparison.txt) separates the board totals from the earlier results. They agree throughout.''']
for w in '5678':
 lines+=['## Checks of weight at most '+w]
 table=['| Exact code | Single | Sum | Others | Gain | kd²/n |','|:--|--:|--:|--:|--:|--:|']
 for n,k,d,W,score,single,total,prev,other,near in R:
  if W==w:
   table.append(f'| [{n}, {k}, {d}](data/codes/{n}-{k}-{d}.json) | {single} | {prev} | {other} | +{int(k)-int(prev)} | {score} |')
 lines+=['\n'.join(table)]
lines+=['''At 246 qubits and distance eight, comparing only single entries would give a gain of ten. Direct sums already store 78 logical qubits, so the gain is four. Allowing the other new results raises the comparison to 80. The 82-qubit payload still improves it by two.

## Limits on the claims

These are gains at fixed budgets. The full board lists much higher scores at larger sizes. Crediting upper bounds at face value, the maximum is `529/9` at weight six and `722/3` at weight eight. The highest score among the new weight-six codes is `338/31`, below `64/5`. The weight-six gains are at distances nine and thirteen.

The new weight-eight distances are seven, eight, eleven and thirteen. No claim is made for a new distance-ten, twelve or fourteen point. The search used no constraints on layout or error-correction circuits.''']
Path('FINDINGS.md').write_text('\n\n'.join(lines)+'\n')
