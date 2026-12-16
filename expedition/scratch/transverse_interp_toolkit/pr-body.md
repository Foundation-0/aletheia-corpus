Right projection keeps a part of an edit that two-sided masking throws away, even though both edits agree on every protected input. The package makes that distinction executable. It also keeps the sign of an answer's coefficient separate from the slope of its probability: one can be zero while the other is positive.

The other guards work on the operator being tested. The loop guard compares the largest singular value of the damped step plus the error budget against a rational target, including equality. The storage guard distinguishes crossing the positive-definiteness floor from recovering the right inverse quadratic form. The tropical guard asks how far the slope and intercept can move before a label loses *every* strict win, rather than whether it keeps winning at a particular query.

`exact_stability` needs only the standard library and runs on CPU in well under a second. [The usage notes](docs/exact-stability.md) give the input conventions, return types and scope. From the checkout root:

```sh
python3 -B -m unittest discover -s tests -p test_exact_stability.py
python3 -I -B verify_exact_stability.py
```

The suite collects 44 tests, and the replay prints one line per family. A path-scoped workflow runs the suite, replays the verifier in three isolated Python modes, and then runs the repository hygiene gate, so no Lean package is rebuilt. The verifier checks the hull radius against a direct distance minimization and the signed Walsh variance against all sixteen sign patterns in dimension four. These are small exact operator checks, not measurements on a trained network.
