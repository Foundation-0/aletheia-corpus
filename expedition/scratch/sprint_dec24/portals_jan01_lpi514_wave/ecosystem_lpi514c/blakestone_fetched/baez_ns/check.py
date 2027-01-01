"""Exact cross-checks for the companion paper. Requires SymPy. No PDE solver."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re
import sympy as sp


def check(expr, what):
    if sp.expand(sp.factor_terms(expr)) != 0:
        raise ArithmeticError(what)


def check_moving_frame():
    # Work before pressure projection, in advective form. No divergence,
    # acceleration or pressure identities are needed for this cancellation.
    t, nu = sp.symbols("t nu")
    x, y = sp.symbols("x:3"), sp.symbols("y:3")
    X = [sp.Function(f"X{i}")(t) for i in range(3)]
    subst = dict(zip(x, [Y + a for Y, a in zip(y, X)]))

    def move(f):
        return f.subs(subst)

    def field(name):
        # Only first time and second space derivatives occur. Quadratic
        # polynomials with free time functions realize all such jets at
        # every point and avoid dummy-variable naming inside SymPy Subs.
        monomials = [1, *x] + [x[i]*x[j] for i in range(3) for j in range(i, 3)]
        return [sum(m * sp.Function(f"{name}{i}_{j}")(t)
                    for j, m in enumerate(monomials)) for i in range(3)]

    def adv(a, f, z):
        return sum(ai * f.diff(zi) for ai, zi in zip(a, z))

    def lap(f, z):
        return sum(f.diff(zi, 2) for zi in z)

    u, B = field("u"), field("B")
    v = [move(ui - bi) for ui, bi in zip(u, B)]
    d = [move(bi) - a.diff(t) for bi, a in zip(B, X)]
    for i in range(3):
        lab = u[i].diff(t) - nu*lap(u[i], x) + adv(u, u[i], x) - B[i].diff(t)
        error = nu*lap(B[i], x) - adv(B, B[i], x)
        frame = (v[i].diff(t) - nu*lap(v[i], y) + adv(v, v[i], y)
                 + adv(d, v[i], y) + adv(v, d[i], y))
        check(frame - move(error) - move(lab), f"moving frame, component {i}")
    print("PASS  Moving frame with general u, B, X and viscosity (3 components)")


def check_polynomial_rays():
    # Independent test of Abel inversion on f(t)=(1-t)_+^k, t>=0.
    # Cutoff J=sin(alpha) lies strictly between 0 and 1. Compute the
    # Cartesian strip by integration in sigma first and s=sin(beta)
    # second. For the angular remainder use u=cot(theta).
    J, C, alpha, pi = sp.symbols("J C alpha pi")
    I = alpha  # integral of cos(beta)^(2k) on [0,alpha] for k=0
    for k in range(1, 17):
        I = (J*C**(2*k-1) + (2*k-1)*I)/(2*k)
        beta = sum(Q((-1)**i*comb(k-1, i), 2*i+1) for i in range(k))
        cartesian_times_pi = 4*k*sp.Rational(beta.numerator, beta.denominator)*I
        angular = pi/2 - alpha
        for i in range(1, k+1):
            tail = sum(comb(i-1, j)*(C/J)**(2*j+1)/(2*j+1) for j in range(i))
            angular += comb(k, i)*(-J**2)**i*tail
        difference = sp.Poly(sp.expand(cartesian_times_pi - pi + 2*angular), C)
        remainder = difference.rem(sp.Poly(C**2 + J**2 - 1, C))
        check(remainder.as_expr(), f"polynomial ray k={k}")
    print("PASS  Cartesian vs angular Abel integral (16 rays, symbolic 0 < J < 1)")


def check_powers():
    n = 3
    L4, L2 = Q(n, 4), Q(n, 2)
    stress = Q(1, 2) + Q(n, 2)*(Q(1, 2) - Q(1, 4))
    powers = (1-stress, 1-L4, 3-L2, L4-2, L4-1, (1-L4)/2)
    if powers != (Q(1, 8), Q(1, 4), Q(3, 2), Q(-5, 4), Q(-1, 4), Q(1, 8)):
        raise ArithmeticError(powers)
    q = Q(1, 4)
    if not (Q(3, 4)/(1-q*q) < 1 and 1/(1-q) < 2):
        raise ArithmeticError("geometric budgets")
    print("PASS  Kernel, velocity, force, cutoff and time powers, geometric budgets")


def check_lean_transcript():
    root = Path(__file__).resolve().parent
    log = (root / "lean-run.txt").read_text(encoding="utf-8")
    declarations = []
    for name in ("Abel.lean", "StableReturns.lean"):
        source = (root / name).read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom)\b", source):
            raise ValueError(f"proof placeholder or axiom in {name}")
        declarations += re.findall(r"^#print axioms (\w+)", source, re.M)
    if len(set(declarations)) != 9 or log.splitlines().count("Exit 0") != 2:
        raise ValueError("unexpected transcript or declaration list")
    for decl in declarations:
        expected = (f"'StableReturns.{decl}' depends on axioms: "
                    "[propext, Classical.choice, Quot.sound]")
        if expected not in log:
            raise ValueError(f"missing dependency report for {decl}")
    print("PASS  Lean transcript consistency only (9 dependency reports, 2 exits)")


if __name__ == "__main__":
    print("SymPy", sp.__version__)
    check_moving_frame()
    check_polynomial_rays()
    check_powers()
    check_lean_transcript()
    print("Scope: algebra and transcript checks only. Replay Lean separately.")
