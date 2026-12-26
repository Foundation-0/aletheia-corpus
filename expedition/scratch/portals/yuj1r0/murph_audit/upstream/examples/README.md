# Reproducing the finite examples

Use Python 3.9 or newer. The scripts use only the standard library. From the repository root run

```sh
python3 examples/run.py
python3 -m unittest discover -s examples -v
```

All probabilities are exact fractions. Only the printed percentages are rounded. These examples use complete enumeration without random sampling.

## What to look for

- **The watch.** The [four possible runs](../docs/at-arrival.md) leave one bit each about timely delivery and TARS’s method before receipt. The three citations settle delivery. The later log settles the method. The two proofs are in [Watch.lean](Watch.lean) and the minimum submission times in [Deadline.lean](Deadline.lean). Run `make check` to check both examples with Lean.
- **Note II, page 2.** The 32 weighted instrument trials give the same initial posterior of 9/10 after a positive reading. After the audit, the answer is 1/2 for the left instrument, 9/10 for the right and 7/10 if only the number survived.
- **Note III, pages 3–6.** A monitor entry identifies the matching bytes under the receiver assumptions. Erasing the sender log makes a real check and a display test indistinguishable. The proof event is stipulated in one history. The Bayesian table uses the note’s illustrative rates. Its crash example uses rates of 1/2 and 1/10 among matching runs.
- **Note IV, pages 7–8.** Four routing choices times 1,024 assignments give 4,096 cases. Removing only the premise that the dog is blue leaves 2, 0, 0 and 2 countermodels to the first goal. Grouping successful histories by each participant’s visible record leaves both dependence values possible. Pooling the two machines’ records determines the value.
- **Note VI, page 5.** Assuming at most one red lamp, every admissible Boolean row has a green pair. No fixed pair is green across all rows. Rows with a red lamp represent propositional cases, not observed failures of a consistent theory.

[evidence.py](evidence.py) contains the probability and record models. [relay.py](relay.py) contains the truth tables. [test_examples.py](test_examples.py) checks the results against independent expected values.

The code checks finite examples only. It establishes no theorem about arithmetic consistency, proof lengths or complexity classes.
