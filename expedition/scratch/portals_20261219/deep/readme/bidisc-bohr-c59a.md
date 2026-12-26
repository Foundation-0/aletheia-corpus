# Bidisc Bohr Radius Upper Bound: C_59a < 0.302825279490987594821834194063173855725667276911722753225751

Exact zero-float Gaussian-integer Herglotz certificate proving

$$C_{59} = K_2 < 0.302825279490987594821834194063173855725667276911722753225751.$$

This strictly improves `[Feng2026g]` ($0.302825279490987594821834194063173855726^*$) by $3.32723 \times 10^{-40}$ and extends the certified upper bound by 21 additional decimal digits.

## Method

We refine the rational circle parameter $t$ in the symmetric two-state unitary Schur/Herglotz family (`[AF2026d]`, `[Jiu2026Bidisc]`, `[Feng2026g]`) to 42 decimal digits:

$$t = 0.355895445446440269777937050417265822438107,$$

with exact Pythagorean unitary matrix $U = D^{-1} \begin{pmatrix} c & i s \\ i s & c \end{pmatrix}$ ($c = q^2 - p^2$, $s = 2pq$, $D = p^2 + q^2$), test vector $v = (1, 1)$, and color partition $(0, 1)$. Truncating the exact Gaussian-integer Herglotz expansion at total degree $128$ ($8{,}384$ nonconstant terms) and bounding every $|c_{j,k}|$ strictly from below via exact integer square root (`exact_isqrt`) at scale $10^{80}$ yields a strictly positive surplus above $1$ (`surplus = 113949311518575326561 * 10^-80 > 0`), so a small positive Cayley parameter produces a Schur function on $\mathbb{D}^2$ violating the Bohr inequality at this radius.

## Verification

```sh
python3 -W error verify_c59a.py
```

- Pure Python 3 standard library (`fractions.Fraction` + arbitrary-precision `int`; zero `float`, zero `math`).
- Runtime: ~23s on Mac mini, RSS ~35 MB.
- Calibrates against `[Feng2026g]` (degree 94, 4,559 terms), certifies the 60-digit upper bound (degree 128, 8,384 terms), and rejects `6/6` planted-error negative controls.
