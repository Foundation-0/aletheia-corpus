The step function gives $C_{1a} \le 2NM/S^2 < 1.502664611731$. Its exact quotient is

```
30188977912979803589979777416581238520399375917077885853260481 /
20090296715120097573607379078340635182037353515625000000000000
```

The starting heights are Xue Kang’s in #1072, the only open PR I found touching the 1a page. Kang refined [Bal2026b]. The new quotient is about $8.7963 \times 10^{-12}$ below Kang’s and $1.6023 \times 10^{-9}$ below Devin Wright’s cubic split and hat corrections in #995 [NW2026-1a2]. I’m happy for the two open submissions to be merged together with Kang’s row and credit intact.

After 63 integer changes and a rounded linear tilt on Kang’s 524,288 cells, each height $b_i$ becomes $(D+u)b_i$ and $(D-u)b_i$ on its two halves, with $D=10^{14}$. As the split grows in either direction, the largest odd coefficient decreases. The first even coefficient to catch it determines where to stop. Checking the two grid points around the first crossing in each direction gives $u=124428063$. Only this common split is optimised for the fixed parent.

An independent implementation squared the 1,048,576 final heights directly by carry-free integer multiplication. All 2,097,151 coefficients were checked, with a unique maximum at zero-based index 1,034,461. The continuous convolution is linear between knots.

[Construction](https://github.com/Foundation-0/math0/blob/cb57821f0821e95359f43aadda2388d64f87ad63/erdos_901_840/peak.md) · [Certificate and replay instructions](https://github.com/Foundation-0/math0/tree/cb57821f0821e95359f43aadda2388d64f87ad63/erdos_901_840)

AI assisted with the construction, verification and submission. These are automated checks on the submitter’s side.
