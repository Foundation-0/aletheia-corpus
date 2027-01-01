> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.

The Lean study proves when a graph repeats after 8 or 16 steps and why every signed Tribonacci history of odd order `d >= 3` returns to its starting point.

- `Skew.universal` covers finite, non-empty graphs with skew-symmetric weights and no ties for any spin assignment. Once the spins settle into their eight-step pattern, the full state has least period 16 if a non-zero edge joins spins two steps apart in the pattern. Otherwise it has least period 8.

- `Signed.periodic` bounds the least period by `n * 2^n` for `n = d + 1`. At order 3 the history `(-1, -1, -1)` returns after 9 steps. Setting the newest entry to zero changes the least period to 16.

## Verification

Lean 4.37.1 compiled all 81 theorems with warnings treated as errors. A fresh kernel check passed. The Python verifier checked 68,744 unweighted graph states and 36 weighted cases. All three runs returned zero and produced identical output byte for byte.

```sh
cd studies/skew-majority-signed-tribonacci
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_skew_tribonacci.py
```
