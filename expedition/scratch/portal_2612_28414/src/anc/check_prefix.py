"""Optional exact evaluation of the four endpoint inequalities (D).

Names follow the paper: tau is the weight and ybar the upper bound for V_0
in the four inequalities of Section 8 (Lemma "Four sufficient inequalities")."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Please run without -O.")

R = [F(2), F(84, 37), F(60, 23), F(3)]


def W(r):
    return max(2 - 2*r/3, F(5, 6) - 11*r/72, r/6)


def prime(r, p):
    return sum(F(2)*max(0, 1 - i*r/(p-1))/p for i in range(p))


def P(r, x):
    D, u = 1-x, r-2
    return max(F(0), D-2*u/3, (6*D-3*u)/7)


def phi(z, A, b, exact):
    if not exact:
        return max(0, b-z*A/2)**2 / (2*A)
    n = max(0, b // (z*A))
    return z*sum(b-i*z*A for i in range(1, n+1))


def check(r, x, ybar, z, tau, t, H, W, exact):
    D, B = 1-x, P(r, x)
    q = (1+z)*(W-B)

    def U(A):
        return z*(x-B) + (phi(z, tau*A, x-(1-tau)*D, exact)
                          + phi(z, A, 2-x-2*B, exact))/2

    def M(A):
        loss = (t-z/2)*(1-r+A-ybar)-A*t*t/2 if t else 0
        return z*(ybar-B) + phi(z, A, 1-r+A-B, exact) - loss

    assert B <= ybar <= x and r <= H
    result = [q-2*U(H)-z*(ybar-x), q-U(r-1), q-U(r-1+ybar)-M(r-1+ybar),
              q-U(H)-M(H)]
    assert all(isinstance(g, F) and g >= 0 for g in result), (
        r, x, ybar, z, tau, t, H, W, exact, result)
    return result


def report(label, rows, floor):
    minima = [min(col) for col in zip(*rows)]
    assert min(minima) >= floor
    print(label, "endpoint minima", *minima)


def run():
    Z = (F(0), F(1, 10))
    L, M, H = F(1, 2), F(3, 5), F(2, 3)
    for X, tau in (([L, M], F(1, 4)), ([M, H], F(3, 4))):
        rows = [check(r, x, x, z, tau, F(1, 5), r+(1-x)/2, W(r), False)
                for r in R for x in X for z in Z]
        report(f"tau={tau}", rows, F(1, 200))
    rows = [check(r, H, H, z, 1, 0, r, W(r), False)
            for r in R for z in Z]
    report("x=2/3", rows, F(1, 1000))
    rows = [check(r, L, L, F(1, p-1), 1, 0, r, prime(r, p), True)
            for p in (5, 7) for r in [R[0], R[-1]]]
    report("p=5,7", rows, 0)
    rows = [check(r, x, 2-r/11-x, F(1, 10), 1, 0, r, W(r), True)
            for r in R for x in (1-r/22, F(1))]
    report("p=11", rows, F(1, 200))
    for r in R:
        assert W(r) >= prime(r, 13)


if __name__ == "__main__":
    run()
