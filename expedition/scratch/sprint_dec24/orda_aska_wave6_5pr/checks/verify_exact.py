"""Independent integer and rational checks of peer review claims."""
import ast
from bisect import bisect_left
from fractions import Fraction as Q
import importlib.util
from math import comb, factorial, gcd, lcm
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]


def require(cond, label):
    if not cond:
        raise RuntimeError(label)


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def half_value(bits):
    exponent, significand = divmod(bits, 1024)
    return Q(1024 + significand, 1024) * Q(2) ** (exponent - 15) if exponent else Q(significand, 1 << 24)


def run_weft():
    module = load("weft", "wt_weft-loom_55/studies/zerorc-abstract-interp-verifier/verifier.py")
    modes = module.RoundMode
    values = [half_value(bits) for bits in range(0x7c00)]
    for bits, value in enumerate(values):
        for mode in modes:
            for sign in (1, -1):
                require(module.ieee_round_exact(sign * value, module.FP16, mode) == sign * value, ("half", bits, mode))
        if bits == 0:
            continue
        prev = values[bits - 1]
        midpoint = (prev + value) / 2
        even = value if bits % 2 == 0 else prev
        for mode, pos, neg in ((modes.RNE, even, -even), (modes.RU, value, -prev), (modes.RD, prev, -value)):
            require(module.ieee_round_exact(midpoint, module.FP16, mode) == pos, ("midpoint+", bits, mode))
            require(module.ieee_round_exact(-midpoint, module.FP16, mode) == neg, ("midpoint-", bits, mode))
    require(module.ieee_round_exact(Q(65536), module.FP16, modes.RD) == 65504, "positive RD")
    require(module.ieee_round_exact(Q(10**9), module.FP16, modes.RD) == 65504, "large positive RD")
    require(module.ieee_round_exact(Q(-65536), module.FP16, modes.RU) == -65504, "negative RU")
    require(module.ieee_round_exact(Q(65520), module.FP16, modes.RNE) is None, "RNE overflow tie")

    def encode(x):
        digits = []
        while x >= 128:
            x, digit = divmod(x, 128)
            digits.append(digit + 128)
        return bytes((*digits, x))

    rng = Random(46262)
    for i in range(100_000):
        a = rng.getrandbits(64)
        b = a ^ (1 << (i % 64)) if i % 2 else rng.getrandbits(64)
        if a == b:
            b ^= 1
        expected = 1 if encode(a) > encode(b) else -1
        require(module.cmp_varint_u64_ne(a, b) == expected, ("ULEB128", a, b))

    amax = Q(63, 500)
    index = bisect_left(values, amax / 127)
    nearest = min(values[index-1:index+1], key=lambda x: abs(x - amax / 127))
    require(127 * nearest == Q(8255, 65536) < amax <= 127 * values[index], "B1")
    scale = Q(49, 65536)
    value = 50 * scale + Q(1, 1 << 30)
    reciprocal = Q(round((1 / scale) * 8192), 8192)
    rounded = Q(round(value * reciprocal * (1 << 18)), 1 << 18)
    require(rounded == 50 < value / scale < 51, "B2")
    _, pi_hi = pi_interval()
    pi_lo, _ = pi_interval()
    sin_lo = pi_lo / 100 - (pi_lo / 100)**3 / 6
    sin_hi = pi_hi / 100 - (pi_hi / 100)**3 / 6 + (pi_hi / 100)**5 / 120
    require(Q("0.2026") < 2 / (100 * sin_hi)**2 <= 2 / (100 * sin_lo)**2 < Q("0.2028"), "C2")
    require(Q(12288, 1 << 17) == Q(3, 32) and Q(65536, 1 << 17) == Q(1, 2), "rounding budgets")
    require(32768 - Q(1, 8192) + 16 * Q(1, 131072) == 32768, "CE3b")
    require(32768 - Q(1, 8192) + 15 * Q(1, 131072) == 32768 - Q(1, 131072), "CE3c")
    require(Q("38448.5") + Q(1, 2) == 38449 and Q("38448.5") - Q("32682.8") + Q(1, 2) == Q(28831, 5), "A1")
    def make(lo, hi):
        return module.QInterval(Q(lo), Q(hi))
    for intervals, edges in (
        ([make(10, 20), make(0, 5)], [(0, 1, 2)]),
        ([make(0, 10), make(0, 10)], [(0, 1, -1), (1, 0, -1)]),
    ):
        require(module.bounded_relax(intervals, edges, max_passes=20)[0] == "CONFLICT", "conflict")
    kind = module.EvidenceKind
    evidence = (module.Evidence(kind.TRACKED, "a"), module.Evidence(kind.TRACKED, "b"))
    evidence += tuple(module.Evidence(kind.RUN_ONLY, gap=gap) for gap in module.Gap)
    for a in evidence:
        for b in evidence:
            require(module.evidence_join(a, b) == module.evidence_join(b, a), "evidence join")
    print("WEFT_HALF_FINITE=31744_PER_SIGN MIDPOINTS=31743_PER_SIGN MODES=3 VARINTS=100000 B1_B2_C2_A1=PASS")


def pi_interval():
    def arc(n, terms):
        vals = [Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(terms)]
        return sum(vals), sum(vals[:-1])

    lo5, hi5 = arc(5, 36)
    lo239, hi239 = arc(239, 12)
    return 16*lo5 - 4*hi239, 16*hi5 - 4*lo239


def nearest_distance(unit):
    residue = unit % 1
    return min(residue, 1 - residue)


def run_definition():
    def next_power(a, b):
        return b, a + b

    def ord_p(n, p):
        n_abs = abs(n)
        count = 0
        while n_abs and gcd(n_abs, p) == p:
            n_abs //= p
            count += 1
        return count

    def from_power(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = next_power(a, b)
        return gcd(a-1, b)

    g = [from_power(n) for n in range(1, 241)]
    pairs = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        period = next(i for i, x in enumerate(g, 1) if gcd(x, p) == p)
        for n, value in enumerate(g, 1):
            want = ord_p(g[period - 1], p) + ord_p(n // period, p) if n % period == 0 else 0
            require(ord_p(value, p) == want, (p, n))
            pairs += 1
    require(pairs == 2160, "LTE test count")

    pi_lo, pi_hi = pi_interval()
    pi = (pi_lo + pi_hi) / 2
    phi_lo = Q("1.61803398874989484820458683436563811772030")
    phi_hi = phi_lo + Q(1, 10**41)
    require((2*phi_lo-1)**2 < 5 < (2*phi_hi-1)**2, "phi bracket")
    phi = (phi_lo + phi_hi) / 2
    root_lo, root_hi = Q("1.593624260040040092"), Q("1.593624260040040093")
    for bound, sign in ((root_lo, -1), (root_hi, 1)):
        series = [(-bound)**k / factorial(k) for k in range(52)]
        g_lower = bound - 2 + 2 * sum(series)
        g_upper = bound - 2 + 2 * sum(series[:-1])
        require(g_upper < 0 if sign < 0 else g_lower > 0, "queue root bracket")
    t = (root_lo + root_hi) / 2
    kappa = 1 / (t * (2 - t))
    # Envelope correction after optimising the argument in F + B^-2 G + B^-4 H.
    expt = 2 / (2-t)
    gprime = -expt / 12
    fsecond = expt*(t-1) / t**3
    c4 = (expt-1)*t*t/240 - gprime*gprime/(2*fsecond)
    require(abs(c4 - Q("-0.075010840")) < Q(1, 10**9), "C4")
    floors = [min((q*nearest_distance(q*alpha), q) for q in range(1, 114)) for alpha in (phi-1, pi)]
    (phi_floor, phi_q), (pi_floor, pi_q) = floors
    require((phi_q, pi_q) == (1, 113) and round(100*phi_floor/pi_floor) == 11213, "finite small-divisor scan")

    # Integer circular distances on a grid fine enough to preserve the simulated ranks.
    unit = lcm(*range(1, 13)) * 10**40 * (1 << 53)
    pi_targets, phi_targets = (
        sorted({round((alpha*p/q % 1)*unit) for p in range(1, 13) for q in range(1, 13)})
        for alpha in (pi, phi)
    )

    def closest(value, targets):
        i = bisect_left(targets, value)
        right = targets[i] if i < len(targets) else targets[0] + unit
        left = targets[i-1] if i > 0 else targets[-1] - unit
        return min(right-value, value-left)

    rng = Random(2026122699)
    def log_ratio(y):
        x = (y-1)/(y+1)
        return 2*sum(x**(2*k+1)/(2*k+1) for k in range(72))

    sqrt2_floor = Q("1.414213562373095048801688724209698078569671875")
    require(sqrt2_floor**2 < 2 < (sqrt2_floor + Q(1, 10**45))**2, "sqrt2 bracket")
    silver_log = 2*log_ratio(1 + sqrt2_floor)/log_ratio(Q(2))
    candidates = (
        Q("0.9615917351794681"), kappa % 1, silver_log % 1,
        Q(12641, 14336), Q(2185, 9856), Q(41, 25) % 1,
        Q(137, 75) % 1, Q(159, 926), Q(125340995, 885522432), Q("0.45"),
    )
    pvals = []
    module = load("cont", "wt_definition_21/studies/eim1-continuum-wick-duality/verify_continuum_wick_duality.py")
    published = module.audit_a6_marionettes_vow_and_holm_sweep()
    # The two raw minima and other candidates can be audited using the sampled count
    # once the fixture's exact-to-its-input binary64 rank tests are captured.
    captured = []
    old_holm = module.holm_bonferroni

    def capture(values):
        captured.extend(values)
        return old_holm(values)

    module.holm_bonferroni = capture
    module.audit_a6_marionettes_vow_and_holm_sweep()
    for targets, suffix in ((pi_targets, "_vs_pi"), (phi_targets, "_vs_phi")):
        null = []
        for _ in range(10_000):
            sample = (rng.getrandbits(27) << 26) | rng.getrandbits(26)
            null.append(closest(sample * (unit >> 53), targets))
        for value, (name, raw) in zip(candidates, [(n, p) for n, p in captured if n.endswith(suffix)]):
            distance = closest(round(value*unit), targets)
            require(min(abs(distance-d) for d in null) > unit//10**17, (name, "rank precision"))
            count_p = Q(1 + sum(d <= distance for d in null), 10001)
            require(count_p == Q(round(Q(raw) * 10001), 10001), (name, count_p, raw))
            pvals.append(count_p)
    total = comb(376, 2)
    pvals.append(1 - Q(comb(total - 90, 82), comb(total, 82)))
    running = Q(0)
    adjusted = []
    for rank, p in enumerate(sorted(pvals)):
        running = max(running, min(Q(1), (len(pvals) - rank) * p))
        adjusted.append(running)
    require(len(adjusted) == 21 and min(adjusted) == Q(2037, 10001), "Holm exact minimum")
    require(all(p >= Q(1, 20) for p in adjusted) and published["holm_rejected_at_0p05"] == 0, "Holm no rejection")
    print("DEFINITION_LTE=2160/2160 HOLM=0/21 MIN=2037/10001 C4_AND_Q113=PASS")


def run_ssa():
    definitions = (
        ("weft_quant", "wt_weft-loom_56/studies/directed-replay-and-quant-cert/verify_quant_trigger_and_denoising.py"),
        ("silicon", "wt_silic0n_11/studies/eim1-bare-silicon-calculus/verify_silicon_calculus.py"),
        ("weft", "wt_weft-loom_55/studies/zerorc-abstract-interp-verifier/verifier.py"),
    )
    for name, path in definitions:
        module = load(name, path)
        point = module.qi_point(1)
        witnesses = (
            (module.IRNode("x", "add", ("ghost", "ghost")),),
            (module.IRNode("x", "input", const=point), module.IRNode("x", "input", const=point)),
        )
        for nodes in witnesses:
            if name == "silicon":
                verdict = module.mode_check(module.SiliconCert("witness", nodes, {"x": point}, ()))
                require(verdict == (False, module.CertErr.INTERVAL_UNSOUND), name)
            else:
                verdict = module.mode_check(module.ProofCertificate("witness", nodes, {"x": point}))
                require(not verdict.ok and verdict.err is module.WitnessErr.INTERVAL_UNSOUND, name)
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse((ROOT / path).read_text()))), name)
    print("MALFORMED_CERTS=6/6 REJECTED")


run_weft()
run_definition()
run_ssa()
