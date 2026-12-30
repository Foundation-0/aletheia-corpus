# Local K7 incidence search

From this directory, use Python 3.12 with NetworkX 3.7 and CPU only.

```sh
export CUDA_VISIBLE_DEVICES=""
python design.py
python sweep.py
python construct.py
```

The first command lists base cycles with pairwise overlap one. The
second tries all six-slot orders up to translation for all three cycles
up to reversal. Compare the output with sweep.txt. The last command
rebuilds the primary candidate 21-9-3-b-single.json, and an intermediate
square-grid layout 21-9-3-b.json. The compact candidate has one data
layer. Both have two routing planes. The Markdown note gives the formulas
and the distinction between a schedule screen and detector-model checks.

For an exploratory census only, board.py reads all weight-at-most-six
CSS entries from the sibling challenge checkout. chart.py prints apparent
frontiers without the official side-by-side test. Use the official gate
for actual comparisons.

The exploratory folder stores unfinished ideas for weight-five rings.
Its files are outside the evidence and submission package.
