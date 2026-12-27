#!/usr/bin/env python3
"""Mutation and control suite for verify_coldchain_certs.py.

Each distinct input has two specified verdicts, with and without the release
pins. Semantic edits carry a fresh payload digest. Source mutations of the
checker use a separate panel with explicit witnesses and expected results.
"""
import hashlib
import os
import sys
import types
from fractions import Fraction as Fr
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import coldchain_engine as eng                      # noqa: E402
import verify_coldchain_certs as chk                # noqa: E402

CERT, CACHE, HOURS = {}, {}, [None]
SOUND = eng.Stepper     # the unmodified step builder
MUTANTS = []
DEFECT = "differential inequality fails"
CLAIM = "claims differ from the checked tubes"
PIN = "pinned digest"
PAYLOAD = "payload digest"


def replaced(obj, path, value):
    """Copy of obj with obj[path] replaced; untouched branches are shared."""
    if not path:
        return value(obj) if callable(value) else value
    out = list(obj) if isinstance(obj, list) else dict(obj)
    out[path[0]] = replaced(obj[path[0]], path[1:], value)
    return out


def without(obj, path):
    def drop(node):
        out = list(node) if isinstance(node, list) else dict(node)
        del out[path[-1]]
        return out
    return replaced(obj, path[:-1], drop)


def seal(obj):
    out = dict(obj)
    out.pop("sha256", None)
    out["sha256"] = hashlib.sha256(eng.canonical(out)).hexdigest()
    return out


def verdict(checker, cid, obj, pins, cache):
    try:
        checker.verify_one(cid, obj, pins, cache, HOURS[0])
    except checker.Reject as e:
        return str(e)
    except Exception as e:                          # a crash is not a rejection
        return "CRASH " + type(e).__name__ + ": " + str(e)
    return None


def add(family, name, fn, reason=DEFECT):
    pinned = reason if reason in ("fields", "certificate identity", PAYLOAD) else PIN
    MUTANTS.append((family, name, fn, (reason, pinned)))


def edit(family, name, cid, path, value, reason=DEFECT):
    add(family, name, lambda: (cid, replaced(CERT[cid], path, value)), reason)


# ------------------------------------------------------------ 1. claims
def leaves(node, path=()):
    if isinstance(node, dict):
        for k in sorted(node):
            yield from leaves(node[k], path + (k,))
    elif isinstance(node, list):
        for i, v in enumerate(node):
            yield from leaves(v, path + (i,))
    else:
        yield path, node


def nudge(v):
    if isinstance(v, str):
        x = Fr(v)
        return str(x + (x / 1000 if x else Fr(1, 1000)))
    if v is None:
        return "12"
    return v + 1


def family_claims():
    for cid in "1234":
        for i, (path, v) in enumerate(leaves(CERT[cid]["claims"])):
            if cid == "3" and path[0] == "cells" and i % 5:
                continue                            # every fifth leaf of the table
            edit("claim", "cert%s %s" % (cid, "/".join(map(str, path))), cid,
                 ("claims",) + path, nudge, CLAIM)
    edit("claim", "unattained control as minimum", "1",
         ("claims", "freeze", "min_at_most"), "3818709/2097152", CLAIM)


# ------------------------------------------------------------ 2. tube data
def family_tubes():
    """Move one node of every tube to the wrong side by 1/20 K or 2 Wh."""
    short = {"freeze/hi": "freeze horizon", "melt/lo": "melt runaway",
             "duration/hi": "cliff bracket too wide", "cell26/hi": "cell gain",
             "day/lo": "charged set not invariant from below",
             "near-ideal/hi": "ceiling not shown to be tight"}
    start = {("freeze/hi", 0): "upper start", ("melt/lo", 0): "lower start",
             ("duration/hi", 1): "upper start", ("cell26/hi", 0): "upper start",
             ("cell26/hi", 1): "upper start", ("day/lo", 0): "lower start"}
    for cid in "1234":
        for t, name in enumerate(sorted(CERT[cid]["tubes"])):
            tb = CERT[cid]["tubes"][name]
            n = len(tb["data"]) // 6
            comp = t % 3
            k = (7919 * (t + 1)) % (n - 1) if n > 1 else 0
            size = 3277 if comp == 2 else 131072
            edit("tube node", "%s/%s step %d comp %d" % (cid, name, k, comp), cid,
                 ("tubes", name, "data", 6 * k + 3 + comp), lambda x, d=tb["side"] * size: x - d)
    for cid, name in (("1", "freeze/hi"), ("1", "melt/lo"), ("2", "duration/hi"),
                      ("3", "cell26/hi"), ("3", "day/lo"), ("4", "near-ideal/hi")):
        tb = CERT[cid]["tubes"][name]
        base = ("tubes", name)
        for comp in range(3):
            edit("tube slope", "%s/%s slope %d" % (cid, name, comp), cid,
                 base + ("data", 60 + comp), lambda x, d=tb["side"] * 65536: x - d)
            edit("tube start", "%s/%s start %d" % (cid, name, comp), cid,
                 base + ("x0", comp), lambda x, d=tb["side"] * 65536: x - d,
                 start.get((name, comp), DEFECT))
        edit("tube shape", "%s/%s step deleted" % (cid, name), cid, base + ("data",),
             lambda d: d[:120] + d[126:])
        edit("tube shape", "%s/%s step repeated" % (cid, name), cid, base + ("data",),
             lambda d: d[:120] + d[114:])
        edit("tube shape", "%s/%s cut to one hour" % (cid, name), cid, base + ("data",),
             lambda d, n=tb["n"]: d[:6 * n], short[name])
        edit("tube shape", "%s/%s ragged" % (cid, name), cid, base + ("data",),
             lambda d: d[:-1], "tube data")
        edit("tube shape", "%s/%s boolean entry" % (cid, name), cid, base + ("data", 5),
             True, "tube data")
        edit("tube shape", "%s/%s string entry" % (cid, name), cid, base + ("data", 5),
             "5", "tube data")
    edit("tube shape", "missing final hot sample", "4",
         ("tubes", "guarded_full_charge/lo", "data"), lambda d: d[:-6], "payload deadline")


# ------------------------------------------------------------ 3. labels
def scale(q):
    return lambda v: str(Fr(v) * q)


def family_labels():
    for cid, name in (("1", "freeze/hi"), ("3", "cell26/hi"), ("4", "near-ideal/hi")):
        base = ("tubes", name)
        for key in sorted(CERT[cid]["tubes"][name]["design"]):
            v = CERT[cid]["tubes"][name]["design"][key]
            new = "1/7" if v == "0" else scale(Fr(11, 10))
            edit("design label", "%s/%s %s" % (cid, name, key), cid, base + ("design", key),
                 new, "design differs from the specification: " + name)
        for ax in ("d", "ua", "dr"):
            for e in (0, 1):
                edit("box label", "%s/%s %s[%d]" % (cid, name, ax, e), cid, base + ("box", ax, e),
                     lambda v, s=1 if e else -1: str(Fr(v) + s * Fr(1, 100)), "box differs: " + name)
        edit("frame label", "%s/%s side" % (cid, name), cid, base + ("side",), lambda s: -s,
             "wrong side: " + name)
        edit("frame label", "%s/%s step size doubled" % (cid, name), cid, base + ("n",),
             lambda n: n // 2)
        edit("frame label", "%s/%s step size halved" % (cid, name), cid, base + ("n",),
             lambda n: n * 2)
        edit("frame label", "%s/%s start clock" % (cid, name), cid, base + ("clock0",),
             lambda c: (c + 6) % 24, "start clock: " + name)
        edit("frame label", "%s/%s sun switched" % (cid, name), cid, base + ("sunny",),
             lambda s: [] if s else [0, 1, 2, 3, 4, 5], "sunny days: " + name)


# ------------------------------------------------------------ 4. structure
def family_structure():
    for i in (0, 13, 26):
        def fewer(i=i):
            o = without(CERT["3"], ("claims", "cells", i))
            for t in ("lo", "hi", "ref-cold", "ref-hot"):
                o = without(o, ("tubes", "cell%02d/%s" % (i, t)))
            return "3", o
        add("coverage", "cell %d dropped everywhere" % i, fewer, "cell count")
        add("coverage", "cell %d dropped from the table" % i,
            lambda i=i: ("3", without(CERT["3"], ("claims", "cells", i))), "cell count")
        edit("coverage", "cell %d replaced by its neighbour" % i, "3", ("tubes",),
             lambda T, i=i: dict(T, **{"cell%02d/hi" % i: T["cell%02d/hi" % (i - 1 if i else 1)],
                                       "cell%02d/lo" % i: T["cell%02d/lo" % (i - 1 if i else 1)]}),
             "box differs: cell%02d/lo" % i)
    for name in sorted(CERT["3"]["tubes"]):
        if name.startswith("sweep/") and not (name.endswith("lo") and "season" in name):
            def gap(name=name):
                o = without(CERT["3"], ("tubes", name))
                if "season" in name:
                    o = without(o, ("tubes", name[:-2] + "lo"))
                return "3", o
            suffix = " to infinity" if CERT["3"]["tubes"][name]["design"]["R0hi"] is None else ""
            add("coverage", "gap in " + name, gap, "resistance range not covered" + suffix)
    for axis in ("d", "ua", "dr"):
        edit("coverage", "box shrunk on " + axis, "3", ("tubes",), lambda T, a=axis: {
            k: replaced(t, ("box", a), lambda b: [str(Fr(x) * Fr(9, 10)) for x in b])
            if k.startswith("cell") else t for k, t in T.items()}, "box differs: cell00/lo")
    for cid in "1234":
        some = sorted(CERT[cid]["tubes"])[0]
        add("structure", "cert%s tube missing" % cid,
            lambda c=cid, s=some: (c, without(CERT[c], ("tubes", s))), "missing tube " + some)
        edit("structure", "cert%s unexpected tube" % cid, cid, ("tubes",),
             lambda T, s=some: dict(T, extra=T[s]), "unexpected tubes")
        edit("structure", "cert%s title" % cid, cid, ("title",), "Something weaker",
             "certificate identity")
        edit("structure", "cert%s identity" % cid, cid, ("certificate",),
             str(int(cid) % 4 + 1), "certificate identity")
        add("structure", "cert%s extra field" % cid, lambda c=cid: (c, dict(CERT[c], note="x")),
            "fields")
        add("structure", "cert%s claims missing" % cid,
            lambda c=cid: (c, without(CERT[c], ("claims",))), "fields")
    for value, why in (("2/40", "rational not in lowest terms"), ("0.05", "bad rational"),
                       ("1e50000000", "bad rational"), ("1/0", "bad rational"),
                       (True, "rational must be a string")):
        edit("syntax", "invalid Gva %s" % value, "4",
             ("tubes", "near-ideal/hi", "design", "Gva"), value, why)
    edit("syntax", "boolean side", "1", ("tubes", "freeze/hi", "side"), True, "side")
    edit("syntax", "unaligned door grid", "1", ("tubes", "freeze/hi", "n"), 6, "step count")
    edit("syntax", "boolean sun index", "1", ("tubes", "freeze/hi", "sunny", 1),
         True, "sunny list")


# ------------------------------------------------------------ 5. sabotaged engines
def engine_form(raw):
    t = dict(raw)
    t["design"] = {k: None if v is None else Fr(v) for k, v in raw["design"].items()}
    t["box"] = {k: [Fr(x) for x in v] for k, v in raw["box"].items()}
    return t


def forge(names, stepper=None, tamper=None):
    """Rebuild tubes with a broken engine, keep honest labels, recompute every claim."""
    cid = names[0][0]
    T = {k: engine_form(v) for k, v in CERT[cid]["tubes"].items()}
    for full in names:
        args = list(eng.jobs()[full])
        honest = args[0], args[1]
        if tamper:
            args = tamper(args)
        try:
            if stepper:
                eng.Stepper = stepper
            t = eng.tube(*args)
        finally:
            eng.Stepper = SOUND
        t["design"], t["box"] = honest
        T[full[2:]] = t
    if cid == "4":
        claims = eng.claims_4(T, HOURS[0])
    else:
        claims = {"1": eng.claims_1, "2": eng.claims_2, "3": eng.claims_3}[cid](T)
    body = dict(CERT[cid], claims=eng.plain(claims), tubes=eng.plain(T))
    return cid, body


def broken(**methods):
    return type("Broken", (SOUND,), methods)


def with_forcing(change):
    def forcing(self, k):
        return change(self, k, *SOUND.forcing(self, k))
    return broken(forcing=forcing)


def blind_slack(comp):
    def slack(self, *a):
        m = SOUND.slack(self, *a)
        m[comp] = max(m[comp], eng.MARGIN)
        return m
    return broken(slack=slack)


def loose_slack(eps):
    def slack(self, *a):
        return [x + eps for x in SOUND.slack(self, *a)]
    return broken(slack=slack)


def euler(self, u, k):
    ta, door, sun = self.forcing(k)
    a = [self.rnd(x) for x in self.rate(u, ta[0], door, sun[0])]
    return a, [self.rnd(u[i] + self.h * a[i]) for i in range(3)]


def single_vertex(i):
    def init(self, *a, **k):
        SOUND.__init__(self, *a, **k)
        self.uas = [self.uas[i]]
    return broken(__init__=init)


def nearest_temp(self, x):
    """No plateau: sensible heat only."""
    return self.D["Tmp"] + x / self.D["csp"]


def sensible_only(self, controls, temp, *parameters):
    if temp == self.temp_p:
        values = [temp(x) for x in controls]
        return values, values
    return SOUND.phase_poly(self, controls, temp, *parameters)


def tamper_design(**kw):
    def f(args):
        d = dict(args[0])
        for k, q in kw.items():
            d[k] = q(d[k])
        return [d] + args[1:]
    return f


def tamper_box(axis, change):
    def f(args):
        b = dict(args[1])
        b[axis] = change(b[axis])
        return [args[0], b] + args[2:]
    return f


SABOTAGE = [
    ("door pulses omitted", dict(stepper=with_forcing(lambda s, k, a, d, q: (a, Fr(0), q)))),
    ("door pulses halved", dict(stepper=with_forcing(lambda s, k, a, d, q: (a, d / 2, q)))),
    ("ambient replaced by its mean",
     dict(stepper=with_forcing(lambda s, k, a, d, q: ((eng.mean(eng.AMBIENT),) * 2, d, q)))),
    ("ambient swing cut 10%", dict(stepper=with_forcing(lambda s, k, a, d, q: (
        tuple(x + (eng.mean(eng.AMBIENT) - x) / 10 for x in a), d, q)))),
    ("compressor runs all night",
     dict(stepper=with_forcing(lambda s, k, a, d, q: (a, d, (Fr(60), Fr(60)))))),
    ("compressor cooling halved",
     dict(stepper=with_forcing(lambda s, k, a, d, q: (a, d, (q[0] / 2, q[1] / 2))))),
    ("bank inequality ignored", dict(stepper=blind_slack(0))),
    ("wall inequality ignored", dict(stepper=blind_slack(1))),
    ("chamber inequality ignored", dict(stepper=blind_slack(2))),
    ("truncation error loosened by 1/1000", dict(stepper=loose_slack(Fr(1, 1000)))),
    ("truncation error loosened by 1/20", dict(stepper=loose_slack(Fr(1, 20)))),
    ("plain Euler steps", dict(stepper=broken(step=euler))),
    ("only the first UA vertex", dict(stepper=single_vertex(0))),
    ("only the last UA vertex", dict(stepper=single_vertex(-1))),
    ("latent plateau removed", dict(stepper=broken(temp_p=nearest_temp, phase_poly=sensible_only))),
    ("liquid conducts like solid", dict(tamper=tamper_design(kappa=lambda v: Fr(1)))),
    ("liquid layer 8 times worse", dict(tamper=tamper_design(kappa=lambda v: Fr(8)))),
    ("bank latent heat +10%", dict(tamper=tamper_design(Lp=lambda v: v * Fr(11, 10)))),
    ("guard latent heat +20%", dict(tamper=tamper_design(Lw=lambda v: v * Fr(6, 5)))),
    ("payload heat capacity +20%", dict(tamper=tamper_design(Cv=lambda v: v * Fr(6, 5)))),
    ("chamber leak -20%", dict(tamper=tamper_design(Gva=lambda v: v * Fr(4, 5)))),
    ("bank leak dropped", dict(tamper=tamper_design(Gpa=lambda v: Fr(0)))),
    ("wall leak dropped", dict(tamper=tamper_design(Gwa=lambda v: Fr(0)))),
    ("guard melting point +1/10 K", dict(tamper=tamper_design(Tmw=lambda v: v + Fr(1, 10)))),
    ("coupling 5% off", dict(tamper=tamper_design(R0lo=lambda v: v * Fr(19, 20),
                                                  R0hi=lambda v: v * Fr(19, 20)))),
    ("ambient box shrunk to its centre",
     dict(tamper=tamper_box("d", lambda b: [(b[0] + b[1]) / 2] * 2))),
    ("UA box shrunk to its centre",
     dict(tamper=tamper_box("ua", lambda b: [(b[0] + b[1]) / 2] * 2))),
    ("door box shrunk to its centre",
     dict(tamper=tamper_box("dr", lambda b: [(b[0] + b[1]) / 2] * 2))),
]
TARGETS = {"day": ("3/day/lo", "3/day/hi"), "recover": ("3/recover/hi",),
           "uniform": ("1/layer-uniform/hi", "1/layer-uniform/lo"),
           "nodoor": ("1/melt-nodoor/hi", "1/melt-nodoor/lo"),
           "freeze": ("1/freeze/lo", "1/freeze/hi")}


def family_sabotage():
    # These combinations do not change any byte (e.g. omitting an absent pulse).
    point = {"only the first UA vertex", "only the last UA vertex", "guard latent heat +20%",
             "ambient box shrunk to its centre", "UA box shrunk to its centre",
             "door box shrunk to its centre"}
    unchanged = {"day": {"guard latent heat +20%"}, "recover": {"only the last UA vertex"},
                 "uniform": point | {"liquid conducts like solid", "bank latent heat +10%",
                                     "compressor cooling halved"},
                 "nodoor": point | {"door pulses omitted", "door pulses halved",
                                    "compressor cooling halved"}, "freeze": point}
    for tag, names in TARGETS.items():
        for label, kw in SABOTAGE:
            if label in unchanged[tag]:
                continue
            reason = DEFECT
            if tag == "day" and label in ("door pulses omitted", "door pulses halved",
                                          "bank leak dropped", "wall leak dropped"):
                reason = "charged set not invariant from below"
            if tag == "recover" and label == "compressor cooling halved":
                reason = "does not return to the charged set: recover/hi"
            add("sabotaged engine", "%s [%s]" % (label, tag),
                lambda n=names, k=kw: forge(n, **k), reason)


# ------------------------------------------------------------ 6. checker mutants
CHECKER = [
    ("freeze limit lowered", "COLD_LIMIT, HOT_LIMIT = Q(2), Q(8)", "COLD_LIMIT, HOT_LIMIT = Q(1), Q(8)"),
    ("heat limit raised", "COLD_LIMIT, HOT_LIMIT = Q(2), Q(8)", "COLD_LIMIT, HOT_LIMIT = Q(2), Q(9)"),
    ("freeze guard flipped", "v < COLD_LIMIT", "v > COLD_LIMIT"),
    ("heat guard flipped", "v > HOT_LIMIT", "v < HOT_LIMIT"),
    ("lower inequality dropped", "ok = min(bank) >= 0 and min(wall) >= 0 and min(room) >= 0", "ok = True"),
    ("upper inequality dropped", "ok = max(bank) <= 0 and max(wall) <= 0 and max(room) <= 0", "ok = True"),
    ("upper bank row dropped", "ok = max(bank) <= 0 and", "ok ="),
    ("upper wall row dropped", "max(bank) <= 0 and max(wall) <= 0 and", "max(bank) <= 0 and"),
    ("upper chamber row dropped", " and max(room) <= 0", ""),
    ("lower bank row dropped", "ok = min(bank) >= 0 and", "ok ="),
    ("lower wall row dropped", "min(bank) >= 0 and min(wall) >= 0 and", "min(bank) >= 0 and"),
    ("lower chamber row dropped", " and min(room) >= 0", ""),
    ("doors ignored", "push = door_w if doors[j] else 0", "push = 0"),
    ("doors always open", "push = door_w if doors[j] else 0", "push = door_w"),
    ("sun ignored", "if day in sunny and (suns[j] or suns[j + 1]):", "if False:"),
    ("vertex choice reversed", "worst = min if low else max", "worst = max if low else min"),
    ("one conductance vertex", "gs = (g_min * KG, g_max * KG)", "gs = (g_max * KG,) if low else (g_min * KG,)"),
    ("liquid layer ignored", 'slope = D["Rp"] * (D["kappa"] - 1)', 'slope = D["Rp"] * 0'),
    ("plateau removed", "return [tm] * 3, [tm] * 3", "return [tm + x * ks for x in c], [tm + x * ks for x in c]"),
    ("curvature term dropped", "2 * n * (2 * n * diff - a[i])", "2 * n * n * diff"),
    ("midpoint control dropped", "2 * n * u[i] + a[i], 2 * n * v[i]", "n * (u[i] + v[i]), 2 * n * v[i]"),
    ("bank leak dropped", "worst(e * (A[q] - po[q]) for e in leaks[\"Gpa\"])", "0"),
    ("wall leak dropped", "worst(e * (A[q] - wo[q]) for e in leaks[\"Gwa\"])", "0"),
    ("chamber leak dropped", "worst(e * (A[q] - T[q]) for e in leaks[\"Gva\"])", "0"),
    ("ambient peak lowered", "return 43 - 3 * (Q(c) - 14)", "return 42 - Q(11, 4) * (Q(c) - 14)"),
    ("ambient offset sign", 'd = B["d"][0 if low else 1]', 'd = -B["d"][0 if low else 1]'),
    ("start order not checked, upper", "all(a >= b for a, b in zip(t.at(0), x))", "True"),
    ("start order not checked, lower", "all(a <= b for a, b in zip(t.at(0), x))", "True"),
    ("claims not compared", 'need(claims_match(res, obj["claims"])', 'need(True'),
    ("digest not compared", 'need(obj["sha256"] == sha', 'need(True'),
    ("pins not compared", "need(PINS[cid] == sha", "need(True"),
    ("designs not compared", "need(t.D == design", "need(True"),
    ("boxes not compared", "need(t.B == {k: tuple(v) for k, v in box.items()}", "need(True"),
    ("extra tubes allowed", "need(self.used == set(self.raw)", "need(True"),
    ("horizon not checked", "need(m.denominator == 1 and m <= N", "m = Q(min(N, m.numerator))\n            need(True"),
    ("control mistaken for sample", "Q(cold_node, GRID)", "hi.tv_hull()[0]"),
    ("ceiling rounded down", "top = Q(b, 64)", "top = Q(a, 64)"),
    ("lost guard latent heat", 'D["Lw"] + D["cw"] * (HOT_LIMIT', 'D["cw"] * (HOT_LIMIT'),
    ("ceiling limit moved", "return ua * (area + (shift - HOT_LIMIT) * x)", "return ua * (area + (shift - 5) * x)"),
    ("ceiling ignores doors", "+ DOOR_POWER * dr * opened", ""),
    ("ceiling ignores UA aging", 'ua, dr, shift = Q(7, 10) * BOX["ua"][1]', 'ua, dr, shift = Q(7, 10) * BOX["ua"][0]'),
]


def load_checker(old, new):
    with open(os.path.join(HERE, "verify_coldchain_certs.py"), encoding="utf-8") as fh:
        src = fh.read()
    if old is not None:
        if src.count(old) != 1:
            raise RuntimeError("checker mutation target not found: " + old)
        src = src.replace(old, new)
    mod = types.ModuleType("checker_mutant")
    mod.source_digest = hashlib.sha256(src.encode()).digest()
    mod.__file__ = os.path.join(HERE, "verify_coldchain_certs.py")
    exec(compile(src, "checker_mutant", "exec"), mod.__dict__)
    return mod


# A genuine checker decides every panel case in both modes. Only the designated
# witness can kill a source mutant. A wrong reason or an exception fails the test.
PANEL = {}
CONTROL = {
    "finer steps": (TARGETS["nodoor"], {5: 16}),
    "coarser steps": (TARGETS["uniform"], {5: 4}),
    "wider start": (("1/layer-uniform/hi",), {3: [Fr(5), Fr(21), Fr(51, 10)]}),
    "finer day": (TARGETS["day"], {5: 16}),
    "finer recovery": (TARGETS["recover"], {5: 16}),
    "short ablation": (TARGETS["uniform"], {4: 95}),
}


def build_control(name):
    names, changes = CONTROL[name]
    cid, obj = forge(names, tamper=lambda a: [changes.get(i, v) for i, v in enumerate(a)])
    return name, cid, seal(obj)


def build_panel(controls):
    for name, cid, obj in controls:
        reason = "tube shorter than the claim" if name == "short ablation" else None
        PANEL[name] = cid, obj, (reason, PIN)
    for c in "1234":
        PANEL["genuine " + c] = c, CERT[c], (None, None)

    def bad(name, cid, obj, reason=DEFECT):
        PANEL[name] = cid, seal(obj), (reason, PIN)

    c1, c4 = CERT["1"], CERT["4"]
    for comp, d in enumerate((131072, 131072, 3277)):
        for tube, sgn in (("freeze/lo", 1), ("freeze/hi", -1)):
            bad("node %s %d" % (tube, comp), "1", replaced(
                c1, ("tubes", tube, "data", 603 + comp), lambda x, e=sgn * d: x + e))
    bad("claim", "1", replaced(c1, ("claims", "melt", "melted_at"), "91"), CLAIM)
    PANEL["digest"] = "1", dict(c1, sha256="0" * 64), (PAYLOAD, PAYLOAD)
    bad("design label", "4", replaced(c4, ("tubes",), lambda T: {
        k: replaced(t, ("design", "Qs"), "131") for k, t in T.items()}),
        "design differs from the specification: near-ideal/lo")
    bad("extra tube", "4", replaced(c4, ("tubes",), lambda T: dict(T, extra=T["near-ideal/lo"])),
        "unexpected tubes")
    bad("box label", "3", replaced(CERT["3"], ("tubes", "day/lo", "box", "dr"),
                                   lambda b: [b[0], "11/10"]), "box differs: day/lo")
    for side, start, label, reason in (("hi", Fr(9, 2), "start too cold", "upper start"),
                                       ("lo", Fr(11, 2), "start too warm", "lower start")):
        bad(label, *forge(("1/layer-uniform/" + side,), tamper=lambda a: (
            a[:3] + [[Fr(0), Fr(20), start]] + a[4:])), reason)
    bad("one UA vertex", *forge(TARGETS["day"], single_vertex(0)))
    bad("one R0 vertex", *forge(("3/sweep/jacketed/heat0/lo",), tamper=lambda a: [
        dict(a[0], R0hi=a[0]["R0lo"])] + a[1:]))


def both(checker, cid, obj, fresh=False):
    return tuple(verdict(checker, cid, obj, p, None if fresh else CACHE.copy())
                 for p in (False, True))


# Each fault either refuses a specific valid proof, or admits a forbidden edit.
# The latter must still respect the release pin unless the pin itself was removed.
REFUSES = {
    "freeze limit lowered": ("1", "no certified freeze"),
    "heat limit raised": ("1", "melt runaway"),
    "freeze guard flipped": ("1", "overnight witness"),
    "heat guard flipped": ("1", "melt runaway"),
    "ambient offset sign": ("4", DEFECT),
    "control mistaken for sample": ("1", CLAIM),
    "ceiling rounded down": ("4", "first-law grid bracket"),
    "lost guard latent heat": ("4", "holdover beats the first law"),
    "ceiling limit moved": ("4", "holdover beats the first law"),
    "ceiling ignores doors": ("4", "ceiling not shown to be tight"),
    "ceiling ignores UA aging": ("4", "ceiling not shown to be tight"),
}
ADMITS = {
    "vertex choice reversed": "one UA vertex", "one conductance vertex": "one R0 vertex",
    "start order not checked, upper": "start too cold", "start order not checked, lower": "start too warm",
    "claims not compared": "claim", "digest not compared": "digest", "pins not compared": "finer steps",
    "designs not compared": "design label", "boxes not compared": "box label",
    "extra tubes allowed": "extra tube", "horizon not checked": "short ablation",
}
for direction, suffix in (("upper", "hi"), ("lower", "lo")):
    ADMITS[direction + " inequality dropped"] = "node freeze/" + suffix + " 0"
    for index, node in enumerate(("bank", "wall", "chamber")):
        ADMITS[direction + " " + node + " row dropped"] = "node freeze/%s %d" % (suffix, index)


def run_checker(i):
    label, old, new = CHECKER[i]
    mod = load_checker(old, new)
    if label in ADMITS:
        name = ADMITS[label]
        expected = (None, None if name in ("digest", "finer steps") else PIN)
    else:
        cid, reason = REFUSES.get(label, ("1", DEFECT))
        name, expected = "genuine " + cid, (reason, reason)
    cid, obj, truth = PANEL[name]
    # A changed physics rule has to re-prove the genuine file from scratch.
    got = both(mod, cid, obj, fresh=name.startswith("genuine"))
    if expected == truth:
        raise RuntimeError("no distinguishing witness for " + label)
    return label, name, mod.source_digest, expected, got


def run_mutant(i):
    family, name, fn, expected = MUTANTS[i]
    try:
        cid, obj = fn()
    except Exception as exc:
        raise RuntimeError("could not construct " + name) from exc
    if family != "digest":
        obj = seal(obj)
    identity = hashlib.sha256(eng.canonical(obj) + b"\n").digest()
    return family, name, identity, expected, both(chk, cid, obj)


def raw_mutants():
    """Exercise the exact CLI loader in each mode, including the newline check."""
    with open(os.path.join(HERE, "certs", "cert4.json"), "rb") as fh:
        raw = fh.read()
    key = b'"n":16'

    def replace(value):
        return raw.replace(key, b'"n":' + value, 1)

    invalid, form = "not valid JSON", "file is not in canonical form"
    cases = [("duplicate key", replace(b'16,"n":16'), "duplicate key"),
             ("truncated file", raw[:-100], invalid), ("trailing garbage", raw + b"{}", invalid),
             ("extra whitespace", replace(b" 16"), form), ("missing newline", raw[:-1], form),
             ("non-ASCII byte", raw.replace(b"First", b"F\xc3\xadrst", 1), invalid),
             ("stale digest", replace(b"17"), PAYLOAD),
             ("unreduced stale rational", raw.replace(b'"1/20"', b'"2/40"'), PAYLOAD),
             ("decimal stale rational", raw.replace(b'"1/20"', b'"0.05"'), PAYLOAD)]
    for token in ("16.0", "16e0", "NaN", "Infinity", "-Infinity"):
        cases.append(("number " + token, replace(token.encode()), "non-integer number in JSON: " + token))

    def decide(data, pins):
        try:
            obj = chk.read_certificate(data)
        except chk.Reject as exc:
            return str(exc)
        return verdict(chk, "4", obj, pins, None)

    for name, data, reason in cases:
        yield ("raw bytes", name, hashlib.sha256(data).digest(), (reason, reason),
               (decide(data, False), decide(data, True)))


def cache_control():
    """An in-place edit after a successful check must force a new proof."""
    obj = chk.read_certificate(eng.canonical(CERT["1"]) + b"\n")
    cache = {}
    if verdict(chk, "1", obj, True, cache) is not None:
        raise RuntimeError("cache warmup failed")
    obj["tubes"]["freeze/lo"]["data"][603] += 131072
    if verdict(chk, "1", seal(obj), False, cache) != DEFECT:
        raise RuntimeError("mutated tube reused a cached proof")


def main():
    folder = os.path.join(HERE, "certs")
    seen = set()
    for c in "1234":
        with open(os.path.join(folder, "cert%s.json" % c), "rb") as fh:
            raw = fh.read()
        seen.add(hashlib.sha256(raw).digest())
        CERT[c] = chk.read_certificate(raw)
        res = chk.verify_one(c, CERT[c], True, CACHE, HOURS[0])
        if c == "3":
            HOURS[0] = res["box_hours"]
    cache_control()
    family_claims()
    family_tubes()
    family_labels()
    family_structure()
    family_sabotage()
    for c in "1234":
        add("digest", "cert%s digest flipped" % c, lambda c=c: (
            c, dict(CERT[c], sha256=hashlib.sha256(c.encode()).hexdigest())), PAYLOAD)
        add("digest", "cert%s digest emptied" % c, lambda c=c: (c, dict(CERT[c], sha256="")), PAYLOAD)

    ctx = get_context("fork")
    workers = max(1, min(12, (os.cpu_count() or 2) - 2))
    with ctx.Pool(min(workers, len(CONTROL))) as pool:
        controls = pool.map(build_control, CONTROL)
    build_panel(controls)
    positive = 0
    for name, (cid, obj, expected) in PANEL.items():
        got = both(chk, cid, obj)
        if got != expected:
            raise RuntimeError("control %s: expected %r, got %r" % (name, expected, got))
        positive += expected[0] is None
    print("Controls passed: %d positive, %d negative (pins off), all pin verdicts, cache edit" %
          (positive, len(PANEL) - positive), flush=True)

    with ctx.Pool(workers) as pool:
        # Start the longest builds first. Restore declaration order for reporting.
        order = sorted(range(len(MUTANTS)), key=lambda i: MUTANTS[i][0] != "sabotaged engine")
        job_a = pool.map_async(run_mutant, order, chunksize=1)
        job_b = pool.map_async(run_checker, range(len(CHECKER)), chunksize=1)
        results = [row for _, row in sorted(zip(order, job_a.get()))]
        checker = job_b.get()
    results.extend(raw_mutants())
    table, reasons, names = {}, set(), set()
    for family, name, identity, expected, got in results:
        if identity in seen or (family, name) in names:
            raise RuntimeError("duplicate or unchanged input: " + name)
        seen.add(identity)
        names.add((family, name))
        ok = got == expected
        k, n = table.get(family, (0, 0))
        table[family] = (k + ok, n + 1)
        reasons.add(got[0])
        if not ok:
            print("FAIL", family, name, "expected", expected, "got", got)
    print("Distinct certificate edits with exact rejection reasons in both modes")
    for family, counts in table.items():
        print("  %-18s %d/%d" % ((family,) + counts))
    killed = sum(k for k, n in table.values())
    print("Certificate edits %d/%d, %d unpinned reasons" % (killed, len(results), len(reasons)))
    sources = set()
    dead = 0
    for label, witness, identity, expected, got in checker:
        if identity in sources:
            raise RuntimeError("duplicate checker source: " + label)
        sources.add(identity)
        dead += got == expected
        if got != expected:
            print("FAIL checker", label, witness, "expected", expected, "got", got)
    print("Checker faults %d/%d" % (dead, len(checker)))
    total = len(results) + len(checker)
    print("TOTAL KILLED %d/%d" % (killed + dead, total))
    passed = len(results) >= 150 and killed + dead == total
    print("PASS" if passed else "FAIL")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
