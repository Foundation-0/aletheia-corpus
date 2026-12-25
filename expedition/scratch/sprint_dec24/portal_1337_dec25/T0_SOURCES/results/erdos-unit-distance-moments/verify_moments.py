"""Small exact regression checks for MOMENTS.md. Requires Python 3 and SymPy.

This does not evaluate the theorem's large cutoff or certify the proof.
"""
from itertools import product
from math import comb
import sympy as sp


def check_determinants():
    """Compute the perturbed face product in four examples with known values."""
    x, y, a, z, v = sp.symbols("x y a z v")
    examples = (
        ((x,), x, x**2, 1 / (4*a)),
        ((x,), x, 1-x, sp.Integer(1)),
        ((x, y), x+y, (x+y-1)**2, 1 + 1/(4*a)),
        ((x, y), (x-y)**2, (x-y)**2, sp.Integer(0)),
    )
    for variables, A, B, value in examples:
        d = 2
        steps = len(variables)*(d-1) + d + 1
        eta = (d+1)*z
        unrestricted = A - a*B
        perturbed = unrestricted + z*sum(t**(d+1) for t in variables)
        # Take the first nonzero coefficient separately in each determinant.
        # The first coefficient of a product is the product of the first ones.
        G = v
        for face in product((0, 1, None), repeat=len(variables)):
            fixed = {u: b for u, b in zip(variables, face) if b is not None}
            free = tuple(u for u in variables if u not in fixed)
            f = perturbed.subs(fixed)
            f0 = unrestricted.subs(fixed)
            if not free:
                det = eta**steps*(f-v)
            else:
                basis = tuple(product(range(d), repeat=len(free)))
                table = []
                for nu in basis:
                    h = sp.Poly(f*sp.prod(u**e for u, e in zip(free, nu)), *free)
                    for _ in range(steps):
                        reduced = 0
                        for alpha, coefficient in h.terms():
                            exponents = list(alpha)
                            factor = eta
                            for i, e in enumerate(exponents):
                                if e >= d:
                                    exponents[i] -= d
                                    factor = -sp.diff(f0, free[i])
                                    break
                            reduced += coefficient * factor * sp.prod(
                                u**e for u, e in zip(free, exponents))
                        h = sp.Poly(reduced, *free)
                    assert set(h.monoms()) <= set(basis)
                    table.append([h.coeff_monomial(k) for k in basis])
                mat = sp.Matrix(table) - eta**steps*v*sp.eye(len(basis))
                det = mat.det(method="domain-ge")
            dz = sp.Poly(det, z)
            assert not dz.is_zero
            G *= dz.terms()[-1][1]
        assert not sp.Poly(G, a, v).is_zero
        assert sp.cancel(G.subs(v, value)) == 0
    return len(examples)


def check_integration():
    """Compare four-coordinate integration with the law of two differences."""
    r, x, y, u, v = sp.symbols("r x y u v")
    # Two points on the theorem's square. Use small powers and short sums.
    side = 6
    W = (72*2**2+1)**2
    coordinate_r = side**2*((x-u)**2+(y-v)**2)
    P = sp.Integer(1)
    count = 0
    for length in range(1, 4):
        if length > 1:
            P = sp.expand(1 + (1-(r-1)**2/W)*P)
        assert sp.expand(P - sum((1-(r-1)**2/W)**j for j in range(length))) == 0
        for power in (1, 2):
            integrand = sp.Poly((r**2*P)**power, r)
            # For independent uniforms the 2k-th moment of their difference
            # is 2 / ((2k+1)(2k+2)). Expand the sum of two squares first.
            def moment(k):
                return sp.Rational(2, (2*k+1)*(2*k+2))
            via_difference = 0
            via_cube = 0
            for (i,), coefficient in integrand.terms():
                via_difference += coefficient*side**(2*i)*sum(
                    comb(i, j)*moment(j)*moment(i-j) for j in range(i+1))
                # Multinomial expansion of x^2, -2xu, u^2 and the y,v terms.
                poly = sp.Poly(coordinate_r, x, y, u, v)**i
                via_cube += coefficient*sum(
                    c/sp.prod(e+1 for e in alpha) for alpha, c in poly.terms())
            assert via_cube == via_difference and via_cube > 0
            count += 1
    return count


def check_contacts():
    """Check contact coefficients even when several labelled points coincide."""
    grid = tuple(product((0, 1), repeat=2))
    count = 0
    for z in product(grid, repeat=4):
        m = 6
        coefficients = [1]
        A = 1
        contacts = 0
        for i, p in enumerate(z):
            for q in z[:i]:
                r = sum((a-b)**2 for a, b in zip(p, q))
                A *= r
                contacts += r == 1
                old = coefficients
                coefficients = [c+(r-1)**2*d for c, d in zip(old+[0], [0]+old)]
        assert (A > 0) == (len(set(z)) == len(z))
        assert [k for k, c in enumerate(coefficients) if c] == list(range(m-contacts+1))
        count += 1
    return count


if __name__ == "__main__":
    print("SymPy", sp.__version__)
    print("face determinants", check_determinants())
    print("rational integrations", check_integration())
    print("ordered four-point samples with replacements", check_contacts())
