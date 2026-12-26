#!/usr/bin/env python3
"""W17-D. Deterministic source checks, exact algebra and separately labeled samples.

Run with the three flags in RECEIPT_W17D_DAZE_12_19.md. Stdout is the JSON record.
No network, GPU, randomness, extraction, or proof-status inference from source strings.
"""
import ast
from collections import Counter
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from math import comb, gcd
from pathlib import Path
import tarfile

import mpmath as mp
import sympy as sp


HERE = Path(__file__).resolve().parent
SHARE = Path.home() / "Documents/aletheia/share"
TAR = SHARE / "12-18/daze-core-2026-12-19.tar.gz"
mp.mp.dps = 90
TOL = mp.mpf("1e-60")
counts = Counter()
symbolic_names = []
errors = {}
data = {}
half = sp.S.Half


def check(category, condition, detail):
    if not condition:
        raise ArithmeticError(f"{category}: {detail}")
    counts[category] += 1


def zero(name, expr):
    residual = sp.simplify(expr)
    check("symbolic", residual == 0, (name, residual))
    symbolic_names.append(name)


def near(name, left, right):
    err = abs(left - right)
    check("numerical", mp.isfinite(err) and err < TOL, (name, mp.nstr(err, 10)))
    errors[name] = max(errors.get(name, 0), err)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_audit():
    files = [TAR, SHARE / "12-18/DAZE_Parallel_Contact_AR_20261125.pdf",
             SHARE / "12-18/3/image.jpg", SHARE / "12-19/image (1).jpg",
             SHARE / "12-19/image (2).jpg", HERE / "TRANSCRIPTION_12_19_IMAGES.md",
             HERE / "SOP19_W17D.json"]
    hashes = {f.name: digest(f) for f in files}
    check("source", hashes[TAR.name] ==
          "e2d4de138acc5447b6a61ef664445bc5c733d6bc952fcdf18950def735aa06d8", "archive changed")
    extracted = TAR.parent / TAR.name.removesuffix(".tar.gz")
    theorem = "off_line_bulk_and_meridional_kernels_trivial"
    with tarfile.open(TAR, "r:gz") as tf:
        items = tf.getmembers()
        payload = [m for m in items if m.isfile() and not Path(m.name).name.startswith("._")]
        lean = {}
        for member in payload:
            raw = tf.extractfile(member).read()
            check("source", raw == (extracted / member.name).read_bytes(), member.name)
            if member.name.endswith(".lean"):
                lean[Path(member.name).stem] = raw.decode().splitlines()
        check("source", (len(items), len(payload), len(lean)) == (236, 115, 101), "inventory")
        check("source", not any(m.name.lower().endswith(".tex") for m in items), "TeX inventory")
        check("source", "DAZEConcordanceMeridionalRestriction" not in lean, "named Lean file")
        check("source", not any(theorem in line for src in lean.values() for line in src), theorem)
    anchors = [
        ("RootCollisionAssembly", 125, "show ∃ eta"), ("RootCollisionAssembly", 129, "/--"),
        ("NativeABSelbergRoot", 126, "occupiedFrameAgreement_of_gateZero"),
        ("NativeABHamiltonian", 4053, "def nativeABPrimeCoordinate"),
        ("NativeABHamiltonian", 4505, "‖nativeABPrimeSection level s hs X‖ ^ 2 ≤ C"),
        ("CompletedLoadDecay", 92, "primeChronologicalReturn_eq_eulerRatio"),
        ("FirstWindingRadial", 1533, "a ^ 2 * m ^ 2 + 2 * a ^ 2 + m ^ 2 * r ^ 2 - r ^ 2"),
        ("FirstWindingRadial", 1534, "(4 * (a ^ 2 + r ^ 2) ^ 2)"),
        ("FirstWindingRadial", 1568, "(3 / 4 : ℝ) * helicoidGaussianCurvature"),
        ("SelbergFirstWinding", 810, "completedRiemannZeta s / Gammaℝ s"),
        ("ResolvedMeridionalGreen", 7493, "stateFirstQ"),
        ("NativeCompletedABCrossing", 451, "nativeAllPrimeSewnDomain_nonzero_re_eq_half"),
        ("CompleteFiniteCompositeInletBound", 710, "def finitePascalMoment"),
    ]
    for file, line, phrase in anchors:
        check("source", phrase in lean[file][line - 1], (file, line, phrase))
    portal = json.loads((HERE / "SOP19_W17D.json").read_text())
    check("source", (portal["pillars_hit"], portal["pillars_total"]) == (4, 7), "portal")
    data["source"] = dict(sha256=hashes, members=len(items), non_appledouble_files=len(payload),
                          lean_including_lakefile=len(lean), anchored_lines=len(anchors),
                          named_tex_and_lean="absent from pinned archive", lean_replay=False)


def exact_moments():
    rows = []
    p = b = w = F(1)
    fib, nxt = 1, 1
    for n in range(129):
        if n:
            p *= F(2*n-1, 2*n)             # Wallis integral recurrence
            b *= F(2*n, 2*n+1)             # moment of Beta(1, 1/2)
            w *= F(4*n*n, 4*n*n-1)
        m = F(1, 2*n+1)
        central = comb(2*n, n)
        check("rational", sum(comb(n, k)**2 for k in range(n+1)) == central, n)
        check("rational", sum(comb(n-k, k) for k in range(n//2+1)) == fib, n)
        fib, nxt = nxt, fib + nxt
        check("rational", p == F(central, 4**n), n)
        check("rational", p*b == m == w*p*p and (n == 0 or p > m), n)
        if n <= 12:
            # Integral of (1-u^2)^n from its finite polynomial.
            check("rational", b == sum(F((-1)**k * comb(n, k), 2*k+1)
                                       for k in range(n+1)), n)
            rows.append(dict(n=n, arc=str(p), square=str(m), gap=str(p-m),
                             independent_multiplier=str(b), wallis=str(w)))
    check("rational", rows[1]["gap"] == "1/6" and rows[2]["gap"] == "7/40", rows[:3])
    sphere = {}
    for d in (2, 3, 4, 16, 256):
        mean = F(1, d)
        var = F(3, d*(d+2)) - mean**2
        check("rational", var == F(2*(d-1), d*d*(d+2)), d)
        sphere[d] = [str(mean), str(var)]
    data["moments"] = dict(checked_n=[0, 128], sample=rows, sphere_mean_variance=sphere)
    n = sp.symbols("n", integer=True, positive=True)
    t, u, v = sp.symbols("t u v", positive=True)
    pn = sp.gamma(n+half)/(sp.sqrt(sp.pi)*sp.gamma(n+1))
    zero("arc moment gamma/binomial", pn-sp.binomial(2*n, n)/4**n)
    zero("uniform square moment", sp.integrate(u**(2*n), (u, 0, 1))-1/(2*n+1))
    zero("sqrt(n)*p limit", sp.limit(sp.sqrt(n)*pn, n, sp.oo)-1/sp.sqrt(sp.pi))
    zero("sqrt(n)*m/p limit", sp.limit(sp.sqrt(n)/((2*n+1)*pn), n, sp.oo)-sp.sqrt(sp.pi)/2)
    erf = sp.sqrt(sp.pi)*sp.erf(sp.sqrt(t))/(2*sp.sqrt(t))
    bessel = sp.exp(-t/2)*sp.besseli(0, t/2)
    zero("nu direct integral", sp.integrate(sp.exp(-t*v)/(2*sp.sqrt(v)), (v, 0, 1))-erf)
    zero("nu after substitution", sp.integrate(sp.exp(-t*u**2), (u, 0, 1))-erf)
    zero("arcsine beta exponential series", sp.hyperexpand(sp.hyper([half], [1], -t))-bessel)
    zero("removable erf value", sp.limit(erf, t, 0, dir="+")-1)
    zero("Bessel normalization", bessel.subs(t, 0)-1)
    zero("difference of slopes", sp.series(erf-bessel, t, 0, 3).coeff(t, 1)-sp.Rational(1, 6))
    zero("Gamma half", sp.gamma(half)-sp.sqrt(sp.pi))
    zero("Gaussian scaling", sp.integrate(sp.exp(-t*u**2), (u, 0, sp.oo))-sp.sqrt(sp.pi/t)/2)
    zero("unit disk area", sp.integrate(2*sp.pi*u, (u, 0, 1))-sp.pi)
    zero("area inversion", sp.sqrt(sp.pi*u**2)/sp.sqrt(sp.pi)-u)
    zero("polar separability", sp.exp(-sp.pi*(u*u+v*v))-sp.exp(-sp.pi*u*u)*sp.exp(-sp.pi*v*v))
    zero("theta Mellin poles", 1/(t-1)-1/t+1/t+1/(1-t))
    zero("Mellin substitution", (u**2)**(t/2-1)*2*u-2*u**(t-1))
    zero("theta inverted exponent", (1/u)**(t/2-1)*sp.sqrt(u)/u**2-u**((1-t)/2-1))
    zero("duplication at integer n", sp.gamma(n)-2**(n-1)*sp.gamma(n/2)*sp.gamma((n+1)/2)/sp.sqrt(sp.pi))
    zero("walk span two heat scaling", 2/sp.sqrt(4*sp.pi*t)-1/sp.sqrt(sp.pi*t))
    zero("periodic heat time", 4*sp.pi**2*n**2*(t/(4*sp.pi))-sp.pi*n**2*t)
    zero("PDF half-density", sp.exp(t)*sp.exp(-2*t)*(u*sp.exp(-2*t))**(-half)-u**(-half))
    zero("PDF generator on a power", sp.I*(half*u**(-t/2)+2*u*sp.diff(u**(-t/2), u))
         + sp.I*(t-half)*u**(-t/2))


def geometry():
    a, L, eps = sp.symbols("a L epsilon", positive=True)
    r, h, m, y, r0 = sp.symbols("r h m y r0", real=True)
    D = r**2+a**2
    G = sp.sqrt(D)
    K = -a**2/D**2
    for label, X in [
        ("helicoid", sp.Matrix([r*sp.cos(h), r*sp.sin(h), a*h])),
        ("catenoid", sp.Matrix([G*sp.cos(h), G*sp.sin(h), a*sp.asinh(r/a)]))]:
        Xr, Xh = X.diff(r), X.diff(h)
        zero(label+" rr", Xr.dot(Xr)-1)
        zero(label+" hh", Xh.dot(Xh)-D)
        zero(label+" rh", Xr.dot(Xh))
        N = Xr.cross(Xh)/G
        zero(label+" Gauss equation", (N.dot(Xr.diff(r))*N.dot(Xh.diff(h))
                                       -N.dot(Xr.diff(h))**2)/D-K)
    zero("intrinsic curvature", -G.diff(r, 2)/G-K)
    zero("curvature at neck", K.subs({r: 0, a: sp.exp(-sp.pi)})+sp.exp(2*sp.pi))
    zero("curvature area primitive", sp.diff(-r/G, r)-K*G)
    u = sp.Function("u")(r)
    factor = D**(-sp.Rational(1, 4))*sp.exp(sp.I*m*h)
    psi = factor*u
    Hpsi = -sp.diff(G*psi.diff(r), r)/G-psi.diff(h, 2)/D
    V = m**2/D+(2*a**2-r**2)/(4*D**2)
    lean = (a**2*m**2+2*a**2+m**2*r**2-r**2)/(4*D**2)
    zero("Liouville unitarity density", G*D**(-half)-1)
    zero("full free differential conjugation", Hpsi/factor+u.diff(r, 2)-V*u)
    zero("independent potential", V-m**2/D-G.diff(r, 2)/(2*G)+G.diff(r)**2/(4*D))
    zero("Lean winding convention", lean-V.subs(m, m/2))
    zero("frequency defect", V-lean-3*m**2/(4*D))
    zero("Lean first winding", lean.subs(m, 1)+3*K/4)
    zero("corrected potential", lean+3*K/4-(m**2-1)/(4*D))
    zero("flat cone at r != 0", lean.subs(a, 0)-(m**2-1)/(4*r**2))
    zero("ordinary m=1 corrected neck", (V+3*K/4).subs({r: 0, m: 1})-3/(4*a*a))
    zero("angle twist", sp.exp(sp.I*half*2*sp.pi)+1)
    phi1, phi3 = (sp.cos(j*y/2)/sp.sqrt(sp.pi) for j in (1, 3))
    zero("PDF Dirichlet eigenvalue", phi1.diff(y, 2)+phi1/4)
    zero("PDF trace normalization", sp.integrate(phi1**2, (y, -sp.pi, sp.pi))-1)
    zero("PDF third mode trace", sp.integrate(phi1*phi3, (y, -sp.pi, sp.pi)))
    zero("third mode point mixing", (phi1*phi3).subs(y, 0)-1/sp.pi)
    zero("shear mode mixing", sp.integrate(phi3*y*phi1.diff(y), (y, -sp.pi, sp.pi))
         -sp.Rational(3, 4))
    # theta=(r-r0)*y/G. D_r at fixed theta becomes the vector field below.
    rho = r-r0
    scale = rho/G
    alpha = 1/rho-r/D
    zero("aperture", G*scale*2*sp.pi-2*sp.pi*rho)
    zero("log-shear", scale.diff(r)/scale-alpha)
    zero("shear derivative", alpha.diff(r)+rho**-2-(r**2-a**2)/D**2)
    f = sp.Function("f")(r, y)

    def horizontal(g):
        return g.diff(r)-alpha*y*g.diff(y)

    jet = (-f.diff(r, 2)+2*alpha*y*f.diff(r, y)-(alpha**2*y**2+rho**-2)*f.diff(y, 2)
           -r/D*f.diff(r)+(alpha.diff(r)-alpha**2+r/D*alpha)*y*f.diff(y))
    zero("rectified full jet", -horizontal(horizontal(f))-r/D*horizontal(f)
         -f.diff(y, 2)/(scale**2*D)-jet)
    W = sp.symbols("W", positive=True)
    zero("moving aperture jet", sp.sqrt(W)*(jet+(rho**-2-(W*rho)**-2)*f.diff(y, 2))
         -sp.sqrt(W)*jet-(W**-2-1)*(-rho**-2)*sp.sqrt(W)*f.diff(y, 2))
    zero("moving aperture zero", W**-2-1+(W-1)*(W+1)/W**2)
    zero("moving energy rescale", W*rho+(W*rho)**-1-W*(rho+W**-2/rho))
    zero("point field rescale", (sp.sqrt(W))**2/W-1)
    # The Euclidean annulus has radii exp(-2L), exp(-L). Metric comparison is local.
    t = sp.symbols("t", positive=True)
    w = sp.log(sp.exp(-L)/t)/L
    zero("capacity energy", sp.integrate(2*sp.pi*t*w.diff(t)**2,
                                          (t, sp.exp(-2*L), sp.exp(-L)))-2*sp.pi/L)
    zero("capacity inner value", w.subs(t, sp.exp(-2*L))-1)
    zero("capacity outer value", w.subs(t, sp.exp(-L)))
    zero("capacity tends to zero", sp.limit(2*sp.pi/L+sp.pi*sp.exp(-2*L), L, sp.oo))
    zero("unit Green flux", -2*sp.pi*t*sp.diff(-sp.log(t)/(2*sp.pi), t)-1)
    # In 1D use 2||u|| ||u'|| and Young's inequality.
    X, Y = sp.symbols("X Y", nonnegative=True)
    zero("trace Young gap", eps*X**2+Y**2/eps-2*X*Y-(eps*X-Y)**2/eps)
    zero("mode mixing at theta0=-pi/2", sp.exp(sp.I*(-sp.pi/2))/(2*sp.pi*G)+sp.I/(2*sp.pi*G))
    data["geometry"] = dict(K=str(K), potential=str(V), lean=str(lean),
                            pitch=mp.nstr(mp.exp(-mp.pi), 30),
                            neck_K=mp.nstr(-mp.exp(2*mp.pi), 30))


def arithmetic_and_logic():
    x, y, r, k, u = sp.symbols("x y r k u", real=True)
    z = x+sp.I*y
    zero("Julia signed defect", (1-r*x)**2+(r*y)**2-(x-r)**2-y*y
         -(1-r*r)*(1-x*x-y*y))
    zero("Julia extremum", (x+r)**2*(1-2*r*x*u+r*r*x*x)
         -(1+r*x)**2*(x*x-2*r*x*u+r*r)-2*r*x*(1+u)*(1-r*r)*(1-x*x))
    zero("contact imaginary part", sp.im(sp.I*k*(z+1)/(z-1))
         -k*(x*x+y*y-1)/((x-1)**2+y*y))
    zero("on-line return phase norm", (2*r)**2+(1-r*r)**2-(1+r*r)**2)
    zero("two traces inverse", (z-r)/(1-r*z)*(1/z-r)/(1-r/z)-1)
    zero("right versus line", (z-r)/(1-r*z)-z-r*(z*z-1)/(1-r*z))
    zero("jump at z=-i", (-sp.I-r)/(1+r*sp.I)+sp.I+2*r/(1+r*sp.I))
    zero("Euler ratio", 1+r*z*(1-r*r)/(1-r*z)-(1-r*r*r*z)/(1-r*z))
    zero("log Euler derivative", sp.diff(-sp.log(1-x), x)-1/(1-x))
    zero("totient local series", 1+(1-r*r)*x/(1-x)-(1-r*r*x)/(1-x))
    zero("centered eigenvalue imag", sp.im(-sp.I*(z-half))+(x-half))
    zero("power exponent occupation", -(z-half)-sp.Rational(3, 2)+z+1)
    zero("adjacent completion factor", sp.pi**(-x/2)/sp.pi**(-(x+1)/2)-sp.sqrt(sp.pi))
    zero("projector determinant", (sp.eye(2)+(x-1)*sp.ones(2)/2).det()-x)
    zero("one-dimensional double zero", sp.diag(x**2, 1).det()-x**2)
    zero("product local log linear term", sp.diff(sp.log(1-r*r*x)-sp.log(1-x), x).subs(x, 0)
         -(1-r*r))
    t, b = sp.symbols("t b", positive=True)
    w = b-sp.I*y
    zero("PNT leading primitive derivative", sp.diff(sp.exp(w*t)/(w*t), t)
         -sp.exp(w*t)/t+sp.exp(w*t)/(w*t*t))
    zero("dimension d reflected exponent", (1/t)**(x/2-1)*t**(b/2)/t**2-t**((b-x)/2-1))
    zero("weighted dilation exponent", sp.exp(2*b*t)*sp.exp(-2*t)*
         sp.exp(-2*(b-1)*t)-1)
    A, B, C, E = sp.symbols("A B C E", nonzero=True)
    zero("two Schur faces", A*(E-C*B/A)-E*(A-B*C/E))
    zero("inlet inverse", (sp.Matrix([[A, B], [C, E]]).inv()[0, 0])*(A-B*C/E)-1)
    zero("omitted Schur term", A*(x*x*A+2*x*y*B+y*y*C)-(x*A+y*B)**2-y*y*(A*C-B*B))
    zero("Lagrange projection", (x*x+y*y)*(r*r+k*k)-(x*r+y*k)**2-(x*k-y*r)**2)
    zero("projection leaves a row", (sp.Matrix([[0, 1], [1, 0]])*sp.Matrix([1, 0])
                                     -sp.Matrix([0, 1])).norm())
    for n in range(1, 257):
        phi = sum(gcd(n, j) == 1 for j in range(1, n+1))
        check("rational", phi == sp.totient(n), n)
        check("rational", F(phi, n) == sum(F(int(sp.mobius(d)), d)
                                           for d in sp.divisors(n)), n)
    # Exact prefix values at s=2. No asymptotic inference from these finite values.
    prefix = F(1)
    raw_mass = F()
    for p in list(map(int, sp.primerange(2, 102))):
        cp2 = (1-F(1, p))*prefix**2/(1-F(1, p**2))**2
        check("rational", cp2 >= F(1, 2), p)
        raw_mass += cp2
        prefix *= (1-F(1, p**3))/(1-F(1, p**2))
    data["prefix_s2_mass_through_101"] = str(raw_mass)
    controls = []
    for Z, K, line in product((False, True), repeat=3):
        confined, produced = (not K or line), (not Z or K)
        check("logic", not (confined and produced and Z and not line), (Z, K, line))
        if confined and Z and not line:
            controls.append([Z, K, line])
    check("logic", controls == [[True, False, False]], controls)
    data["Z_K_line_countervaluation"] = controls
    for line, pairs in product(range(13), repeat=2):
        for sound in range(line+1):
            total = line + 2*pairs
            check("count", total-sound == 2*pairs+(line-sound)
                  and (total-sound > 1 or pairs == 0), (line, pairs, sound))
    zero("off-line pair on line", (sp.I*x-y)*(sp.I*x+y)+x*x+y*y)
    check("logic", 2*1+0-0 == 2, "sharp shortfall")


def completed(s):
    return mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)


def numerical():
    points = {}
    for t in map(mp.mpf, ("0.125", "1", "3.75", "16")):
        # Extra digits for the endpoint singularity in the unreduced integral.
        with mp.workdps(155):
            direct = mp.quad(lambda v: mp.exp(-t*v)/(2*mp.sqrt(v)), [0, 1])
        square = mp.quad(lambda u: mp.exp(-t*u*u), [0, 1])
        arc = 2/mp.pi*mp.quad(lambda h: mp.exp(-t*mp.sin(h)**2), [0, mp.pi/2])
        near("nu raw vs square", direct, square)
        near("nu vs erf", square, mp.sqrt(mp.pi/t)*mp.erf(mp.sqrt(t))/2)
        near("arc vs I0", arc, mp.exp(-t/2)*mp.besseli(0, t/2))
        near("Beta product repair", square, mp.quad(
            lambda u: mp.exp(-t*(1-u*u)/2)*mp.besseli(0, t*(1-u*u)/2), [0, 1]))
        check("sample_order", square > arc, t)
        points[str(t)] = [mp.nstr(square, 32), mp.nstr(arc, 32)]
        theta = lambda x: 1+2*mp.fsum(mp.exp(-mp.pi*n*n*x) for n in range(1, 45))
        near("direct theta sums", theta(1/t), mp.sqrt(t)*theta(t))
        time = t/(4*mp.pi)
        near("heat periodization", theta(t), mp.fsum(mp.exp(-n*n/(4*time))
             for n in range(-44, 45))/mp.sqrt(4*mp.pi*time))
    data["L_nu_L_arc"] = points
    near("Gamma half", mp.gamma(mp.mpf("0.5")), mp.sqrt(mp.pi))
    near("normalized Gaussian", mp.quad(lambda x: mp.exp(-mp.pi*x*x), [-mp.inf, mp.inf]), 1)
    near("archimedean beta at center", mp.gamma(mp.mpf("0.25"))*mp.gamma(mp.mpf("0.75")),
         mp.sqrt(2)*mp.pi)
    # For t>=1, the tail of sum_{n>=1} exp(-pi*n^2*t) after 9 is < 2 exp(-100*pi*t).
    def tail(t):
        q = mp.exp(-mp.pi*t)
        return sum(q**(j*j) for j in range(1, 10))

    def split(s):
        return 1/(s-1)-1/s + mp.quad(lambda t: tail(t)*(
            t**(s/2-1)+t**((1-s)/2-1)), [1, 2, 6, mp.inf])

    # Integrate both parts of the original kernel, without analytically removing poles.
    # Use theta inversion below 1 to evaluate the raw kernel stably.
    s = mp.mpc(4, 1)
    raw = mp.quad(lambda t: ((tail(1/t)+mp.mpf("0.5"))/mp.sqrt(t)-mp.mpf("0.5"))*
                  t**(s/2-1), [0, 1]) + mp.quad(lambda t: tail(t)*t**(s/2-1), [1, 2, 6, mp.inf])
    near("raw Mellin Re=4", raw, completed(s))
    for s in [s, mp.mpf("0.5"), mp.mpc("0.5", "7.25"), mp.mpc("0.71", "-1.2")]:
        value = split(s)
        near("split Mellin", value, completed(s))
        near("Mellin reflection", value, completed(1-s))
        near("duplication", mp.gamma(s), 2**(s-1)*mp.gamma(s/2)*mp.gamma((s+1)/2)/mp.sqrt(mp.pi))
        near("adjacent ratio", mp.zeta(s)/mp.zeta(s+1),
             mp.gamma((s+1)/2)/mp.gamma(s/2)*completed(s)/completed(s+1)/mp.sqrt(mp.pi))
        if s.real == mp.mpf("0.5"):
            near("pi modulus", abs(mp.pi**(-s/2)), mp.pi**mp.mpf("-0.25"))
        if s == mp.mpf("0.5"):
            data["Lambda_half"] = mp.nstr(value, 38)
            near("center pole correction", 1/(s-1)-1/s, -4)
            check("sample_order", value < 0 < value+4, "pole omission")
    for p, sigma in product((2, 3, 11), ("0.32", "0.5", "0.68")):
        s = mp.mpc(sigma, "2.25")
        z = mp.power(p, mp.mpf("0.5")-s)
        r = 1/mp.sqrt(p)
        near("prime modulus", abs(z), p**(mp.mpf("0.5")-s.real))
        near("r*z", r*z, p**(-s))
        near("frame separation", abs(z-p**(-mp.j*s.imag)), abs(1-abs(z)))
        near("Julia reflection", (z-r)/(1-r*z)*(1/z-r)/(1-r/z), 1)
        near("inverse Cayley", mp.im(mp.j*(z+1)/(z-1)), (abs(z)**2-1)/abs(z-1)**2)
        if sigma == "0.5":
            near("unitary pi phase", z, mp.expjpi(-s.imag*mp.log(p)/mp.pi))
    # Two independent finite checks for log zeta: repeated windings and product.
    s = mp.mpc("2.125", "1.75")
    for p in (2, 3, 5):
        q = p**(-s)
        near("local winding logarithm", mp.fsum(q**j/j for j in range(1, 140)), -mp.log(1-q))
        near("local derivative spike", mp.log(p)*mp.fsum(q**j for j in range(1, 140)),
             mp.log(p)*q/(1-q))
    for n in (100, 1000, 10000):
        p = mp.mpf(comb(2*n, n))/4**n
        check("sample_order", 1-1/mp.mpf(8*n) < mp.sqrt(mp.pi*n)*p < 1, n)
    data["numerical_scope"] = {"dps": mp.mp.dps, "required_abs_error": "1e-60",
                               "max_abs_error": {k: mp.nstr(v, 7) for k, v in sorted(errors.items())}}


def main():
    tree = ast.parse(Path(__file__).read_text())
    bare = sum(isinstance(item, ast.Assert) for item in ast.walk(tree))
    check("integrity", bare == 0, bare)
    source_audit()
    exact_moments()
    geometry()
    arithmetic_and_logic()
    numerical()
    data.update(bare_asserts=bare, counts=dict(counts), symbolic_checks=symbolic_names,
                status="PASS for enumerated tests only",
                scope="No infinite operator, RH, Lean build or missing-edition validation.",
                versions={"mpmath": mp.__version__, "sympy": sp.__version__})
    print(json.dumps(data, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
