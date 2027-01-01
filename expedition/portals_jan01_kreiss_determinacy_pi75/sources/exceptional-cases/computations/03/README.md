# Reproducing the character calculations

[Paper 03 (PDF)](../../papers/03-Modular-Springer.pdf) · [All computations](../README.md)

The full calculation uses Python 3.12.3 and GAP3/CHEVIE. The calculations here use Jean Michel's [GAP3 distribution at revision 64365f30757f5374c86511b377d7d98eb15c1e02](https://github.com/jmichel7/gap3-jm/tree/64365f30757f5374c86511b377d7d98eb15c1e02). The GAP version string reports the library of 7 January 2024 and source of 4 June 2021. Rows are one-based. The inputs are the character, ordinary Springer and class-fusion tables supplied with this revision. No modular decomposition matrix is used as input.

Set `GAP3` to the absolute path of a launcher configured for that distribution. Run the following command from this directory.

```sh
GAP3=/absolute/path/to/gap3 sh verify.sh
```

The launcher must accept `-b -q` and load CHEVIE. The check runs in a fresh directory, verifies both GAP success messages, recomputes integer residuals, and compares regenerated material with the archived output. If the GAP output format differs, inspect row names, systems, column labels and entries before comparing row numbers across versions. Python assertions must be enabled.

| File | Role |
|---|---|
| `characters.g`, `characters.txt` | Input choices, assertions and full GAP output for the two elliptic tests, the interval checks, the D7 column and branching to E6, E7 and E6 + A1. |
| `elliptic3.tsv` | The ordinary E8 values on the twenty elliptic classes with order divisible by three. Each of the sixteen rows contributes to at least one of (6) and (7) in Theorem 17. The header gives the Carter labels in the order of Section 8.1. |
| `check_relations.py`, `relations.log` | A second evaluation by integer linear combinations. The two residuals are printed for every class. This calculation shares the ordinary table with the GAP check. |
| `relative.g`, `relative.log` | The two F4 relative characters in the E7 case, evaluated at the identity and both classes of three-cycles. |

The source of the ordinary labels and the numerical identities is separate from the geometric arguments. These checks verify the table operations only. In particular, they do not test hyperbolic localization, the slice argument, the assignment of modular composition factors, or the construction of the ordinary tables themselves.
