"""Integer certificate for all levels above 800, as in Proposition 5.3."""

from math import factorial

from flint import fmpz_poly as Poly

N = 188
B = 130000
ZERO = Poly([])
ONE = Poly([1])
z = Poly([0, 1])


def add(a, b, sign=1):
    """Pairs represent A + D Z, with Z squared equal to P in Lemma 5.1."""
    return a[0] + sign * b[0], a[1] + sign * b[1]


def e8_coefficients(stride):
    """Compute A_b(c) L_b(c) as polynomials in X, then encode X as z^stride."""
    c = 1 - z
    a = {1: ONE}
    for low in (1, 6, 10):
        for i in range(low, 15):
            factor = 2 * Poly.chebyshev_t(29 - 2 * i)(c)
            a = {
                b: factor * a.get(b, ZERO) - a.get(b - 1, ZERO) - a.get(b + 1, ZERO)
                for b in range(1, len(a) + 2)
            }
    assert len(a) == 29

    # Omit the b-th factor of L, so there is no polynomial division.
    coefficients = {}
    for b, value in a.items():
        for i in range(1, 30):
            if i != b:
                value = value.mul_low(Poly.chebyshev_u(i - 1)(c), N)
        coefficients[b] = value.truncate(N).inflate(stride)
    return coefficients


def entries(n, stride, mul, pairmul):
    """Construct the shifted end-vertex values f_k from Section 4."""
    Y = z

    def T(k):
        return Poly.chebyshev_t(abs(k))(1 - z).truncate(N).inflate(stride)

    def S(k):
        if k < 0:
            return -S(-k)
        if k == 0:
            return ZERO
        return Poly.chebyshev_u(k - 1)(1 - z).truncate(N).inflate(stride)

    if n == 7:
        for k in range(-4, 5):
            y = T(k) * Y, S(k)
            square = pairmul(y, y)
            f = y
            for d in [0, *range(1, 9), *range(1, 5)]:
                # Y_k^2 - sin^2(dt) = Y_k^2 + T_d(c)^2 - 1.
                f = pairmul(f, add(square, (T(d) ** 2 - 1, ZERO)))
            yield k, f
    else:
        coefficients = e8_coefficients(stride)
        V = 1 - 2 * Y
        for k in range(-5, 6):
            A = D = ZERO
            for b, coefficient in coefficients.items():
                A += mul(coefficient, T(28 * b) - T(2 * k * b) * Poly.chebyshev_t(b)(V))
                D += mul(coefficient, S(2 * k * b) * Poly.chebyshev_u(b - 1)(V))
            yield k, (A, D)


def certify(n, j, minor, stride, degree):
    """Verify (5.2) through the leading term and bound the relative error."""
    d = j * (j - 1) // 2
    if n == 7:
        s, C, w = 27, 1, 2
        M = 4**27
    else:
        s, C, w = 58, 2**57 * factorial(28), 4
        M = 2 * 9**28 * factorial(29) * 2**90
    p = 2 * j * (s - j + 1) // w
    H = C**j * 2**d
    for i in range(j):
        H *= factorial(i) * factorial(s) // factorial(s - i)

    F, odd = minor
    assert odd.is_zero()
    assert F.truncate((d + 1) * stride) == Poly([H]).left_shift(d * stride + p)

    V = 0
    for i in range(d + 1, N):
        row = sum(
            abs(int(F[i * stride + k])) * w ** max(0, p - k)
            for k in range(j * degree + 1)
        )
        V += row * B ** (N - i)
    tail = 2 * factorial(j) * M**j * w**p * 1000**N
    W = H * B ** (N - d)
    assert V + tail < W, (n, j)
    upper = 1 + 1000 * (V + tail) // W
    print("E", n, "j", j, "leading", p, "upper permille", upper, flush=True)


def run(n):
    J = n - 2
    degree = 27 if n == 7 else 29
    stride = J * degree + 1
    limit = stride * N
    X = z.left_shift(stride - 1)
    Y = z
    c = 1 - X
    P = (1 - c * c) * (1 - Y * Y if n == 7 else 4 * Y * (1 - Y))

    def mul(a, b):
        return a.mul_low(b, limit)

    def pairmul(left, right):
        A, D = left
        A1, D1 = right
        return mul(A, A1) + mul(mul(D, D1), P), mul(A, D1) + mul(D, A1)

    f = dict(entries(n, stride, mul, pairmul))
    print("leaf ready", n, flush=True)

    # A bit mask records the columns of the minor on the first i rows.
    # Inserting column b creates one inversion per earlier column > b.
    minors = {0: (ONE, ZERO)}
    for i in range(J):
        new = {}
        for mask, value in minors.items():
            for b in range(J):
                if (mask >> b) & 1:
                    continue
                key = mask | (1 << b)
                term = pairmul(value, f[i - b])
                sign = (-1) ** ((mask >> b).bit_count())
                new[key] = add(new.get(key, (ZERO, ZERO)), term, sign)
        minors = new
        j = i + 1
        certify(n, j, minors[(1 << j) - 1], stride, degree)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for rank in (7, 8):
        run(rank)
