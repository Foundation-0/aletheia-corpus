"""Exact summary quantities of a tube. All values are Fractions in metres."""
from fractions import Fraction


def summarise(spec, tube, cav):
    """Peak and trough enclosures over every node and every stored step."""
    S2 = 2 << spec["bits"]
    cavset = {(n, i) for n, i, _, _ in cav}
    h_lo, h_hi = spec["href"]
    N = spec["N"]
    pk_lo = pk_hi = tr_lo = tr_hi = pm_hi = None
    at = None
    for n, (Fl, Fh, Gl, Gh) in enumerate(tube):
        for i in range(N + 1):
            if (n, i) in cavset:
                lo = hi = 2 * (spec["z"][i] + spec["hvap"] - h_lo) * (S2 // 2)
                lo = hi = lo.numerator // lo.denominator
            else:
                lo, hi = Fl[i] + Gl[i], Fh[i] + Gh[i]
            if pk_lo is None or lo > pk_lo:
                pk_lo, at = lo, (n, i)
            if pk_hi is None or hi > pk_hi:
                pk_hi = hi
            z = spec["z"][i]
            a, b = Fraction(lo, S2) - z, Fraction(hi, S2) - z
            if pm_hi is None or b > pm_hi:
                pm_hi = b
            if tr_lo is None or a < tr_lo:
                tr_lo = a
            if tr_hi is None or b < tr_hi:
                tr_hi, tr_at = b, (n, i)
    last = tube[-1]
    norm = max(abs(x) for row in last for x in row)
    return {
        "rise_lo": Fraction(pk_lo, S2), "rise_hi": Fraction(pk_hi, S2), "rise_at": at,
        "pmax_hi": pm_hi + h_hi,
        "pmin_lo": tr_lo + h_lo, "pmin_hi": tr_hi + h_hi, "pmin_at": tr_at,
        "valve0_lo": Fraction(tube[0][0][N] + tube[0][2][N], S2),
        "valve0_hi": Fraction(tube[0][1][N] + tube[0][3][N], S2),
        "tail": Fraction(2 * norm, S2),
    }


def head_rise(spec, cavset, tube, n, i):
    """Enclosure of H - href at one node and step, as Fractions."""
    if (n, i) in cavset:
        v = spec["z"][i] + spec["hvap"] - spec["href"][0]
        return v, v
    S2 = 2 << spec["bits"]
    Fl, Fh, Gl, Gh = tube[n]
    return Fraction(Fl[i] + Gl[i], S2), Fraction(Fh[i] + Gh[i], S2)


def breach_step(spec, tube, cav, node, limit):
    """First step at which H > limit at `node` is certified, with proof that
    every earlier step is certified H <= limit there."""
    cavset = {(n, i) for n, i, _, _ in cav}
    for n in range(len(tube)):
        lo, hi = head_rise(spec, cavset, tube, n, node)
        if lo + spec["href"][0] > limit:
            return n
        if hi + spec["href"][1] > limit:
            raise ValueError("breach step undecided")
    raise ValueError("limit never exceeded")
