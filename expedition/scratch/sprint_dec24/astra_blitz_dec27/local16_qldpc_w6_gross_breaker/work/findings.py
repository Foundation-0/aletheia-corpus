from pathlib import Path
import csv
D=Path('deliverable')
rows=list(csv.DictReader((D/'results/comparison.csv').read_text().splitlines()))
text="""# Capacity gains at fixed length, distance and check size

Fifteen weight-six codes improve the comparison. Fourteen have `kd²/n > 15`. The largest score is `49/2` for `[[384,48,14]]`. At weight eight, sixteen scores exceed 36. The largest gain is 26 logical qubits, at both 334 and 336 physical qubits.

Each row sets a maximum length and check weight and a minimum distance. **Single** is the most logical qubits stored by one eligible board entry. **Prior** also allows the 44 earlier codes and any direct sum, including repeated blocks. **Gain** is the new capacity minus Prior. **Others** adds the rest of this collection to the available blocks.

The [comparison table](results/comparison.csv) also gives the best single entry labelled exact and a combination attaining each prior value. The comparison credits every upper bound at its listed distance. Every new code has `dX = dZ = d`.

"""
for w in '5678':
 text+=f"## Weight {w}\n\n"
 text+="| Code | Single | Prior | Gain | Others | kd²/n |\n|:--|--:|--:|--:|--:|--:|\n"
 for a in rows:
  if a['w']!=w:continue
  n,k,d=[a[key] for key in 'nkd']
  text+=f"| [`[[{n},{k},{d}]]`](data/codes/{n}-{k}-{d}.json) | {a['board_single']} | {a['prior_sum']} | +{a['gain']} | {a['other_sum']} | {a['score']} |\n"
 text+='\n'
text+="""## How the score changes with the budget

At weight six and a budget of 384, the previous maximum score was `616/27`. Raising the budget to 400 lets the listed `[[400,50,14]]` match `49/2`. No weight-six code here exceeds 25.

At weight eight and a budget of 336, the previous maximum was `324/7`. The new maximum is `154/3`. At 350 the board already lists a score of 54 for `[[348,58,18]]`, with distance labelled as an upper bound. The [score table](results/scores.csv) removes the minimum distance requirement and compares the two collections at each budget.
"""
(D/'FINDINGS.md').write_text(text)
