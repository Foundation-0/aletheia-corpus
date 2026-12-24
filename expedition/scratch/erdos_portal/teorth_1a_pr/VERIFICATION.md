# First autoconvolution constant

The [fork commit](https://github.com/ahrazzle/optimizationproblems/commit/25490972e82019ce871a6267e3a3965f1b01b85d) changes one README cell, appends one bound, reference and disclosure on the constant page, and adds the first progress entry. GitHub reports one commit ahead and none behind. The local merge tree equals the branch tree. Both identities are Ahraz Arifuddin <shahid@askaconsult.com>.

## Comparison

At 2026-12-18 07:08:45 UTC, the [upstream base](https://github.com/teorth/optimizationproblems/tree/965c866653906f1a4bf5373ff30e21528bca0b3c) had 27 upper bounds. I inspected the 1a history and recent merged PRs since 18 November, plus the titles, bodies and changed files of all 97 open PRs through #1129. Only [Xue Kang’s #1072](https://github.com/teorth/optimizationproblems/pull/1072) changed the page. Its head was `d898807f85939384026b3d8690843d1ce0c218c2`.

| Witness | Upward bound | Approximate decrease from its exact quotient |
| --- | ---: | ---: |
| [Devin Wright, #995](https://github.com/teorth/optimizationproblems/pull/995) | 1.502664613332934035 | 0.00000000160226865160 |
| Xue Kang, #1072 | 1.502664611739461674 | 0.00000000000879628974 |
| Ahraz Arifuddin | 1.502664611731 | — |

## Exact replay

The [pinned source](https://github.com/Foundation-0/math0/tree/cb57821f0821e95359f43aadda2388d64f87ad63/erdos_901_840) and local certificates have identical bytes, SHA-256 `501e3163689582f7b949842fbae83fce402efc9b753408fb53efdcb749112293`. [Kang’s input](https://github.com/genesis-wiki/sidon-autoconvolution/blob/a0941b12602c72b6f3635d2ca6bbb96648424dd0/data/witness.txt) has LF-normalised SHA-256 `1a95b6b204ae61634c749944ced10ccb40c1238b0737e5a3df26c1811727b815`.

[The independent verifier](oracle.py) was written from the mathematical recipe before reading the source verifiers. It imports neither. It reconstructs the 63 changes, rounded tilt and common split with offset 124428063 on denominator 10^14. It squares the seed, parent and child directly with GMP integer multiplication. Each coefficient is at most the squared sum, below the base 2^256, so no carries cross coefficient boundaries. It checks every coefficient, the total, uniqueness and a direct sum at each maximum.

All 1,048,576 final heights are nonnegative. With cell width 1/(2N), scaling heights by 2N/S gives integral one. Piecewise linearity reduces the continuous maximum to the knots. Among 2,097,151 coefficients, the unique maximum occurs at zero-based index 1,034,461.

```text
S = 18359173388082055556800000000000000
M = 241511823303838428719838219332649908163195007336623086826083848
2NM/S² = 30188977912979803589979777416581238520399375917077885853260481/20090296715120097573607379078340635182037353515625000000000000
```

The quotient begins 1.502664611730665383364162530112041108. Its receipt hash uses ASCII numerator/denominator without spaces or newline. [Exact gaps](oracle.txt) use Kang’s recomputed quotient and Wright’s published exact ratio. Wright’s full array was not replayed.

The independent verifier, source verifier and modular checker each gave identical outputs under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. The exact core has no floats or bare assertions. [Source replay](source.txt) rejected 21 mutations. Reproduce with the source README commands and `python3 -I -B oracle.py witness.txt certificate.json` on 64-bit little-endian Linux with libgmp.so.10.

## Repository checks

Upstream provides a Markdown checker and no mathematical verifier. The Python 3.12 maintenance commands ran locally, excluding the maintainer’s issue post. The page checker had zero errors and identical output to main, including its existing 13a warning and three unrelated notes. The tests passed 61 with three optional skips, then 64 with SymPy. Prose audit flagged zero rows. Triage deletes its temporary refs, so I restored all 97 from their inspected heads for the stale-edit preview. The proposed merge drops no entries. Taking #1072’s README value afterwards would undo the improvement. The asterisk stays pending external verification.

Git diff checks, attribution, file scope and hygiene passed. No bytecode caches were created in the source, submission or report directories. The only workflow runs daily or manually.

## Publication

The [contribution policy](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/CONTRIBUTING.md#ai-use-policy) requires a human contributor to review and verify the facts and references supplied with AI assistance. The [text](body.md) and [diff](submission.diff) are ready for that confirmation. The branch is pushed. No upstream PR has been filed, so GitHub PR mergeability and checks are unavailable. Both temporary clones and the temporary audit directory were removed with `shutil.rmtree` and their absence confirmed.
