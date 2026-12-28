import hashlib,csv
from pathlib import Path
from fractions import Fraction
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
cnt = len(Path('deliverable/SHA256SUMS').read_text().splitlines())
peak = Path('work/formalrc').read_text().split('peak rss KiB ')[1].split()[0]
rows = list(csv.DictReader(Path('deliverable/results/comparison.csv').read_text().splitlines()))
summary = '\n'.join(f"| [[{r['n']},{r['k']},{r['d']}]] | {r['w']} | {r['prior_sums']} | +{r['gain']} | +{r['strict_gain']} | {float(Fraction(r['score'])):.2f} |" for r in rows)
body=f"""# Fourteen exact CSS capacity improvements

The [study](deliverable/README.md) compares the 8,910 CSS entries on the [QEC Challenge](https://qecchallenge.com/) on 27 December 2026, 107 earlier codes and unrestricted direct sums. Each gain survives adding the other thirteen codes. Neither the (n,k,d) nor the (n,w,d) triples recur in the inputs.

| Code | w | Earlier k | Gain | Gain with peers | kd²/n |
|:--|--:|--:|--:|--:|--:|
{summary}

Thirteen codes fit within 640 qubits. Weight five reaches 144/11 there and 169/12 at 720. Both weight-eight scores exceed 83. These are capacity comparisons at fixed budgets.

The [family study](deliverable/WHY_PEEL.md) bounds distance by 12 for 7,074,620 weight-five shift tuples through length 640. The smaller windows gave no gain among 33,044 square lattice choices at weight four or 1,226,035 shift tuples at weight six.

C++17 at `-O3` and independent Python searches used odd checks, disjoint supports and cyclic symmetry. Each [matrix file](deliverable/data/codes/) includes minimum X and Z witnesses. Both distances equal d. All three Python modes agreed. Both programs rejected 174 corruptions per mode.

Lean 4.37.1 with Init alone checked commutation, weights, ranks, dimension, witnesses, exact fractions and search rules. The executables proved the numerical lower bounds. Of 268 theorems, 14 use no axioms. The rest use subsets of propext, Classical.choice and Quot.sound.

Both `lake build --wfail` and fresh verbose kernel replay of CyclicChecks returned 0. Formal peak sampled resident memory was {int(peak):,} KiB. The strict duplicate check in `verify_apros_gate.py` gave zero failures and zero warnings.

All {cnt} files passed in place and after extraction. The [challenge archive](challenge-codes.zip) holds fourteen schema-valid files with anonymous attribution. No submission was made.

* [SHA256SUMS](deliverable/SHA256SUMS) has digest `{sha('deliverable/SHA256SUMS')}`.
* [Study archive](deliverable.tar.gz) has digest `{sha('deliverable.tar.gz')}`.
* The challenge archive has digest `{sha('challenge-codes.zip')}`.
"""
if len(body.splitlines())>40:raise ValueError(len(body.splitlines()))
Path('ASTRA_LOCAL32_RECEIPT.md').write_text(body)
