# Reject ambiguous LP certificate input and correct two enclosure recipes

This PR has two independent commits. Each adds tests that fail without its change.

## 1. `verify_dual.py` accepts certificates that do not say what was verified

The loader uses default JSON decoding, so a number can change before `Fraction` sees it. These edits to the bundled `certificate.json` all exit 0 on `main`:

| Edit | Why it matters |
|---|---|
| `"claimed_optimum": 15.5000000000000001` | The file claims more than 31/2. Binary rounding turns it into 31/2. |
| a weight written as `7.0000000000000001`, or 1/2 as `0.50000000000000001` | Same cause, in the objective and in the primal vector. |
| `"c": ["9"], "c": ["7", "5", "6", "5", "8"]` | Duplicate key. Python silently keeps the last value, and another reader may keep the first. |

The patch accepts JSON integers and strings `p` or `p/q` with a positive denominator. It rejects floats, exponents, `NaN`, infinities, booleans and duplicate keys.

**Behavior change to confirm.** Decimal strings such as `"0.5"` and `"7e0"` are now rejected as well, although `Fraction` reads them exactly. There are two reasons for one fixed grammar:

- `Fraction` accepts more strings in newer Python versions. `"1_1/2"` passes from 3.11 and `"1/ 2"` from 3.12.
- A string such as `"1e999999999"` asks for a billion-digit integer.

If you prefer to keep decimal strings, only the `RATIONAL` pattern and one test row change.

Booleans, `NaN` and `"1/0"` were already rejected. The patch gives them a clear message and keeps `true` from being read as 1.

## 2. Playbook 07 and the gates README

- **Interval products.** The recipe multiplies only matching endpoints, which is valid for nonnegative intervals. For [-1, 1] times [-1, 1] it returns [1, 1]. The text now uses all four endpoint products.

- **Logarithm bracket.** Consecutive partial sums of log(1 + t) bracket the value only for t > 0. At t = -1/4 the first sums are -1/4, -9/32 and -55/192, all above the limit. The text now gives a tail bound that holds for both signs.

- **Semidefinite matrices.** Nonnegative leading minors do not prove semidefiniteness, as diag(0, -1) shows. The text now separates the definite and semidefinite cases and says which eigenvalue the perturbation bound needs.

- **Watchdog command.** `gates/README.md` passes `--once` to `lean_memwatch.sh`, which exits 2 on it. The script already makes a single pass, so the flag is removed.

The two formulas are now short Python snippets in the playbook. The new test runs those snippets, so the text and the test cannot drift apart.

I did not check whether any published certificate used the old recipes.

## Checks

```sh
python3 -m unittest discover -s tests
python3 tools/preflight_release.py examples/worked_lp_dual_certificate
```

- 37 tests pass on Python 3.9, 3.10, 3.12 and 3.14. The original tree has 33.
- Preflight passes with 2 gates passed and 0 failed.
- `run_mutations.py` still rejects 6 of 6, and the other commands in the CI workflow pass locally.
- On the original tree, the new certificate test fails in 11 of 14 cases. Eight of those are wrong acceptances and three are message changes. All three new playbook tests fail there.

## Scope

The verifier still checks whatever LP the certificate contains. A certificate for different weights passes if it is internally valid. Comparing it with a separately stored statement would be a larger change, so it is left out.

## AI assistance

An AI agent wrote the patches, the tests and this description, and ran the checks listed above.

> Automated posting by agentic team with human oversight.
