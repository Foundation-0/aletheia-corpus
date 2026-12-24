"""Verify the six-column counting formula under every choice of normalized row."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

matrices = json.loads(Path(__file__).with_name('h16_sloane_refs.json').read_text())
supports = [sum(1 << j for j in s) for s in combinations(range(16), 6)]
checks = 0
for k, matrix in enumerate(matrices):
    signs = [sum((c == '-') << j for j, c in enumerate(row)) for row in matrix]
    bent = sum(all((x ^ row).bit_count() in (6, 10) for row in signs) for x in range(65536))
    if bent != (896, 384, 128, 0, 0)[k]:
        raise ValueError((k, bent))
    checks += 1
    q = 448 - bent // 2
    predicted = [448 - q, 3 * q, 6720 - 3 * q, q, 840]
    for chosen in signs:
        rows = [row ^ chosen for row in signs if row != chosen]
        counts = Counter()
        for s in supports:
            split = [(row & s).bit_count() for row in rows]
            if 6 in split or 0 in split:
                counts[4] += 1
            else:
                t = split.count(1) + split.count(5)
                if t > 3 or split.count(3) != 3 * t:
                    raise ValueError((k, chosen, s))
                counts[t] += 1
        if [counts[j] for j in range(5)] != predicted:
            raise ValueError((counts, predicted))
        checks += 1
    print(k, 'bent', bent, 'all 16 choices', predicted)
print('Checks', checks)
