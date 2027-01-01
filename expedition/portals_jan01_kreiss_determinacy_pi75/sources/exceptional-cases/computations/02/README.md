# Optional arithmetic checks for symplectic resolutions

[Paper 02 (PDF)](../../papers/02-Symplectic-Resolutions.pdf) · [All computations](../README.md)

The article proves the classification without a computer calculation. This supplement gives separate exact checks of three numerical steps. Run `python3 verify.py` with assertions enabled. It needs only the standard library. The input lists and formulas are embedded in the program. The recorded results are in `verify.log`.

1. For the extension groups, the axis orders and the three twisted tests give 27 exclusions. The divisibility conditions leave six cases with a larger scalar group and three with equality. The two primitive series contribute three groups each.
2. For the pairs of binary labels in Section 4.2 the script compares the full and restricted Euler forms for all admissible exponents. The angles are given in units of one turn divided by 120. It multiplies by the common nonzero denominator and reduces the resulting integer polynomial modulo the 120th cyclotomic polynomial. The equality sets contain exactly the stated two labels in every case. The tests use the same lists of binary characters as the proof.
3. For the six primitive actions in Sections 6 and 7 the script enumerates their images on the five-dimensional orthogonal space. It computes Molien coefficients directly from traces, independently of the argument by invariant quadrics and cubics. If the traces on that space of a group element and its square are u and v, let a = 1 + u. For either spin lift the trace x satisfies x² = a + (u² − v)/2. This follows by decomposing the tensor square of the four-dimensional symplectic space into its symmetric and exterior squares. The generating function of symmetric-power traces is the reciprocal of 1 − xt + at² − xt³ + t⁴. Its even coefficients depend only on x². Averaging them on the orthogonal image gives the numbers below.

| Group order | Degree 2 | Degree 4 | Degree 6 |
|---:|---:|---:|---:|
|120|0|2|1|
|720|0|0|0|
|1440|0|0|0|
|320|0|1|0|
|1920|0|0|0|
|3840|0|0|0|

These checks assume the classification inputs, the listed representations and the geometric reductions. They do not verify the existence or properties of the terminalization.
