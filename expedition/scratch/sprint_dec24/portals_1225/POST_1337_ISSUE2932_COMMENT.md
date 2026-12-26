Follow-up with verified Lean 4 tightenings from [Foundation-0/math0#343](https://github.com/Foundation-0/math0/pull/343) (commit `cca923908ad5ec732bb9d7e1f62cb3abb92819d9`), building directly on the Bapat-Gurvits, Erdős 36, and 32-state routing threads:

| Entry | Verified sharpening | Artifact and check |
| --- | --- | --- |
| Bapat-Gurvits stability | Margin sharpened from `1/48` to `1/38`; exponential factor tightened from `exp(V/50)` to `exp(V/40)` (mixed PSD) and `exp(V/39)` (diagonal and permanent) | `lean/Math0/BapatGurvitsSharpening.lean` |
| Erdős 36 | 34-cell partition achieving an explicit cubic `t^3` drop | `lean/Math0/BapatGurvitsSharpening.lean`, `studies/bapat-gurvits-sharpening/verify_certificates.py` |
| 32-state optimal routing | Exact value `217/2` with matching rational lower and upper certificates | `lean/Math0/BapatGurvitsSharpening.lean`, `studies/bapat-gurvits-sharpening/verify_certificates.py` |

All 186 named proofs in `lean/Math0/BapatGurvitsSharpening.lean` compile with `-DwarningAsError=true` and pass `leanchecker --fresh` with exit status `0`, paired with 698,006 exact rational checks in `verify_certificates.py`.
