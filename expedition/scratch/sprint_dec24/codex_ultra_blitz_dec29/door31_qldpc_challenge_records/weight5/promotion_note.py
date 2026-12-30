import json
from pathlib import Path

doc=json.loads(Path('76-13-5.json').read_text())
layers={(r,q):str(k) for k,layer in enumerate(doc['edges']) for r,q in layer}
strings=[''.join(layers[r,q] for q in row) for r,row in enumerate(doc['X']+doc['Z'])]
def lines(seq):
    return '\n'.join(' '.join(seq[j:j+8])for j in range(0,len(seq),8))
Path("76-13-5.md").write_text(f"""# [[76,13,5]] by puncturing and promoting three Z logicals

## Direction & hypothesis

I targeted the CSS frontier at check weight five. The starting point is
codes/77-14-5.json by @enk100 and Eliya Nachmani, itself a derivative of
codes/80-18-5.json. The hypothesis was that removing a data qubit and
repairing the resulting short logicals with a small set of sparse checks
could save one qubit at the cost of just one logical qubit. The two
same-size points for comparison on the unrestricted board are
codes/76-13-4.json and codes/76-13-4-b.json.

## What was searched

For each of 77 qubits and both choices of CSS side, I punctured the checks
on that side, dropped the opposite checks touching that qubit and looked
for a repair retaining at least 12 logical qubits. I encoded each available
weight-five logical on the opposite side as the set of short logicals it
detects. I searched combinations of these sets, allowing any undetected
short logicals to be added as independent checks on the punctured side.
I set aside cases where short opposite-side logicals were already present.
Of 154 trials, 14 yielded k = 13 and 128 yielded k = 12 in this screen.
These counts describe search outputs before deduplication. I chose the
k = 13 result below for its maximum combined column weight of five.

## Evidence trail

Below weight five, the uncorrected child had 23 X logical supports and
no Z logicals. It had one X logical support of each weight from one
through three and 20 of weight four. The three added Z checks detected
9, 7 and 7 previously undetected supports, respectively.

For exact enumeration I matched syndromes of disjoint supports of sizes
floor(t/2) and ceil(t/2) for each t from one to five. Every support of
size t has such a split, and its syndrome vanishes exactly when both
halves have the same syndrome. I deduplicated the unions and reduced
them by a binary echelon basis of the check rows on their own side.
Any nonzero remainder gives a logical.

The repaired X and Z ranks are 31 and 32. There were no logicals below
weight five. At weight five I counted 39 X and 112 Z supports. Examples
are X on [11, 24, 27, 35, 41] and Z on [0, 2, 9, 17, 22]. This proves the
two distances locally. The entry uses witness-backed upper bounds pending
board certification.

## Dead ends

Simply puncturing the X side left distance one, despite retaining 16
logical qubits. The search found 115 possible weight-five Z logical
supports at that stage, but no pair detected all 23 short X logicals.

## Tools

GPT-6 with Codex. Python integer bit sets handled elimination, syndrome
matching and the cover search. NetworkX checked the routing graphs.
The CPU-only search over the parent ran on one core.

## Reproduction

Use zero-based indices and the original row order of codes/77-14-5.json.
Remove qubit 25 from the X supports. Drop Z rows 10, 27 and 31. Renumber
each remaining qubit above 25 down by one on both sides. Append three
Z rows, in this order and already in the new numbering.

```
16 23 31 44 55
10 40 44 51 65
 2  4  8 40 46
```

The geometric layout uses two copies of the 38 nearest sites to the origin
among (i + (j mod 2)/2, 0.866026 j) for integers i,j from -8 through 8.
Sort by squared radius with lexicographic tie breaking. Each layer takes
one copy. The largest check diameter is about 6.24500.

The following independent routing partition concerns the check-to-data
Tanner graph. Each digit gives the layer of the corresponding qubit in
the sorted support. Read one word per check in row order. Each layer has
154 edges. I shuffled the edge order using Python seed 76, then tried to
place each edge in the smaller graph while preserving planarity. The
first two shuffles failed after 290 and 288 edges. The third succeeded.

X checks

```
{lines(strings[:len(doc['X'])])}
```

Z checks

```
{lines(strings[len(doc['X']):])}
```
""")
