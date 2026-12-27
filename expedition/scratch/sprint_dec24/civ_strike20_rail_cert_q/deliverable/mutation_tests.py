"""Re-sign distinct payloads. Original pins must reject the changed digest.
With pins removed and with updated pins the same substantive check must fire.
Digest corruption, parser probes and fault injection are separate controls."""
from fractions import Fraction as Q
import copy
import multiprocessing
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import rail_engine as E          # noqa: E402
import verify_rail_certs as V    # noqa: E402

N1, N2, N3, N4 = V.NAMES
GOOD = V.load(os.path.join(HERE, "certs"))
PINS = GOOD["pins"]
S = dict(E.SPEC)


def q(s):
    a, b = s.split("/")
    return Q(int(a), int(b))


def e(z):
    z = Q(z)
    return "%d/%d" % (z.numerator, z.denominator)


# ------------------------------------------------ consistent re-derivation of dependent fields
def rd1(c):
    o, b, reach = c["over_demand"], c["bounded"], q(c["gap"]) + q(c["lead_stop"])
    c["atp_margin"] = e(reach - q(c["atp_distance"]))
    o["clearance_hi"] = e(reach - q(o["stop_lo"]))
    b["clearance_lo"] = e(reach - q(b["stop_hi"]))
    pe = E.CORR["m"] * S["g"] * E.trig(E.CORR["q"])[0] / 1000
    b["potential_kj_lo"], b["potential_kj_hi"] = e(pe * q(b["stop_lo"])), e(pe * q(b["stop_hi"]))
    c["trap_penalty_lo"] = e(q(o["stop_lo"]) - q(b["stop_hi"]))


def rd2(c):
    for z in c["brackets"]:
        bad, good = q(z["fail"]), q(z["safe"])
        z["rel_width"] = e(abs(bad - good) / max(bad, good))
        h = z["axis"] == "initial_gap"
        z["fail_clearance_hi"] = e((bad if h else q(c["gap"])) + q(c["lead_stop"]) - q(z["fail_stop_lo"]))
        z["safe_clearance_lo"] = e((good if h else q(c["gap"])) + q(c["lead_stop"]) - q(z["safe_stop_hi"]))


def rd3(c):
    off = S["L"] + S["d_safe"]
    drag = S["c0"] + S["c1"] * S["v0"] + S["c2"] * S["v0"] ** 2
    et = E.trip_power(E.RBOX[0]) * S["t_build"] / 1000
    for z in c["cells"]:
        x = off + q(z["stop_hi"])
        z["trains_per_hour"] = e(3600 * S["v0"] / x)
        z["gain_vs_uniform"] = e((off + q(z["base_uniform_stop_lo"])) / x - 1)
        z["gain_vs_trip"] = e((off + q(z["base_trip_stop_lo"])) / x - 1)
        tr = (q(z["m"][1]) * S["rot"] * S["v0"] ** 2 / 2 + drag * S["X_acc"]) / S["eta_tr"] / 1000
        z["traction_kj"] = e(tr)
        eo = q(z["regen_mech_kj_lo"]) * S["eta"] * S["V0"] / S["Vmax"]
        z["net_energy_cut"] = e(1 - (tr - eo) / (tr - q(z["base_regen_mech_kj_hi"]) * S["eta"]))
        z["net_energy_cut_vs_trip"] = e((eo - et) / (tr - et))
    s = c["summary"]
    s["cells"] = e(len(c["cells"]))
    for k in ("gain_vs_uniform", "gain_vs_trip", "net_energy_cut", "net_energy_cut_vs_trip", "trains_per_hour"):
        s["min_" + k] = e(min(q(z[k]) for z in c["cells"]))
    s["max_stop_hi"] = e(max(q(z["stop_hi"]) for z in c["cells"]))


def rd4(c, c3):
    off = S["L"] + S["d_safe"]
    mates = {str((z["mu"], z["q"], z["m"])): z for z in c3["cells"]}
    for z in c["cells"]:
        x = off + q(z["floor_stop_lo"])
        z["headway_floor_s"] = e(x / S["v0"])
        w = mates.get(str((z["mu"], z["q"], z["m"])))
        if w:
            z["achieved_fraction"] = e(x / (off + q(w["stop_hi"])))
    s = c["summary"]
    s["cells"] = e(len(c["cells"]))
    for k in ("achieved_fraction", "headway_floor_s"):
        v = [q(z[k]) for z in c["cells"]]
        s["min_" + k], s["max_" + k] = e(min(v)), e(max(v))
    d = c["dissipation"]
    sn, cs = E.trig(q(d["q"]))
    m, ke = q(d["m"]), q(d["kinetic_kj"])
    for n in ("uncoordinated", "coordinated"):
        z = d[n]
        X, xl = q(z["within"]), q(z["floor_stop_lo"])
        z["drag_kj"] = e((S["c0"] + S["c1"] * 41 + S["c2"] * 41 * 41) * X / 1000)
        z["tail_kj"] = e(m * S["mu_dry"] * S["g"] * cs * (X - xl) / 1000)
        f = ke + m * S["g"] * sn * xl / 1000 - q(z["drag_kj"]) - q(z["tail_kj"]) - q(z["recoverable_env_kj_hi"])
        z["floor_kj"], z["floor_share_of_kinetic"] = e(f), e(f / ke)
    d["separation_kj"] = e(q(d["uncoordinated"]["floor_kj"]) - q(d["controller_dissipation_kj_hi"]))


def rederive(d, name):
    if name == N1:
        rd1(d[N1])
    elif name == N2:
        rd2(d[N2])
    elif name == N3:
        rd3(d[N3])
    else:
        rd4(d[N4], d[N3])


# ------------------------------------------------ mutant specification: (label, cert, path, op, arg, adaptive, cell)
def leafs(o, path=()):
    if isinstance(o, dict):
        for k in sorted(o):
            yield from leafs(o[k], path + (k,))
    elif isinstance(o, list):
        for i, a in enumerate(o):
            yield from leafs(a, path + (i,))
    else:
        yield path, o


def specs():
    out = []

    def add(cert, path, op, arg=None, adaptive=False, cell=None):
        label = "%s:%s:%s:%s%s" % (cert, ".".join(map(str, path)), op, arg, ":adaptive" if adaptive else "")
        out.append((label, cert, path, op, arg, adaptive, cell))
    up, down = "21/20", "19/20"
    # non-adaptive: every scalar leaf of every certificate outside the cell tables
    for n in V.NAMES:
        for path, val in leafs({k: v for k, v in GOOD[n].items() if k not in ("cells", "sha256")}):
            if isinstance(val, bool):
                add(n, path, "flip")
            elif "/" in val and path[0] != "title":
                add(n, path, "scale" if q(val) else "add", up if q(val) else "1/100")
            else:
                add(n, path, "text")
        add(n, ("cert",), "drop")
        add(n, ("spec",), "drop")
        add(n, ("unexpected",), "insert")
    # non-adaptive: every field of selected cells
    for n in (N3, N4):
        for i in (0, 77):
            for path, val in leafs(GOOD[n]["cells"][i]):
                add(n, ("cells", i) + path, "scale" if q(val) else "add", up if q(val) else "1/1000", cell=i)
        for op in ("delcell", "dupcell", "swapcell", "gapcell", "overlapcell", "thincell"):
            add(n, ("cells", 40), op, None, True)
    # adaptive: dynamic claims shifted either way, all algebra repaired
    for path in (("over_demand", "stop_lo"), ("over_demand", "stop_hi"), ("bounded", "stop_lo"), ("bounded", "stop_hi")):
        for a in ("-3/2", "3/2", "20/1", "-20/1"):
            add(N1, path, "add", a, True)
    for path in (("over_demand", "trip_t_lo"), ("over_demand", "trip_t_hi")):
        for a in ("-1/16", "1/16", "1/2"):
            add(N1, path, "add", a, True)
    for a in ("-3/1", "3/1"):
        add(N1, ("bounded", "min_separation_all_t"), "add", a, True)
    for k in ("regen", "drag", "friction"):
        for s_ in ("lo", "hi"):
            for a in (up, down):
                add(N1, ("bounded", "%s_kj_%s" % (k, s_)), "scale", "11/10" if a == up else a, True)
    for a in ("-60/1", "-30/1", "30/1", "60/1"):
        add(N1, ("gap",), "add", a, True)
    for i in range(3):
        for k in ("fail_stop_lo", "safe_stop_hi"):
            for a in ("-2/1", "2/1"):
                add(N2, ("brackets", i, k), "add", a, True)
        for k in ("fail", "safe"):
            for a in ("101/100", "99/100"):
                add(N2, ("brackets", i, k), "scale", a, True)
        add(N2, ("brackets", i), "swapsides", None, True)
        add(N2, ("brackets", i), "collapse", None, True)
    for i in (0, 31, 64, 127):
        for k, d in (("stop_hi", ("-3/1", "3/1")), ("base_uniform_stop_lo", ("6/1", "-6/1")),
                     ("base_trip_stop_lo", ("5/1", "-5/1"))):
            for a in d:
                add(N3, ("cells", i, k), "add", a, True, i)
        for k in ("regen_mech_kj_lo", "base_regen_mech_kj_hi"):
            for a in (up, down):
                add(N3, ("cells", i, k), "scale", a, True, i)
        for k in ("floor_stop_lo", "floor_stop_hi"):
            for a in ("-3/1", "3/1"):
                add(N4, ("cells", i, k), "add", a, True, i)
    for n in ("uncoordinated", "coordinated"):
        for k, a in (("floor_stop_lo", "2/1"), ("floor_stop_lo", "-2/1"), ("within", "10/1"), ("within", "-10/1")):
            add(N4, ("dissipation", n, k), "add", a, True)
        for a in (up, down):
            add(N4, ("dissipation", n, "recoverable_env_kj_hi"), "scale", a, True)
    # Tiny changes that repair all dependent fields. Test exact direction
    # at the proof boundary, including one unit of the verifier's grid.
    for grp in ("bounded", "over_demand"):
        for side in ("lo", "hi"):
            add(N1, (grp, "stop_" + side), "inward", side, True)
    add(N1, ("gap",), "add", "1/1024", True)
    for val in ("01/1", "2/2", "--1/1", "10/0", "1/01", "-0/1", "1/2/3", "1.0", True, None):
        add(N1, ("bounded", "regen_kj_lo"), "replace", val)
    for z in range(3):
        add(N2, ("brackets", z), "replace", None)
        add(N2, ("brackets", z, "fail_trips"), "replace", "false")
    for n in (N3, N4):
        for i in (0, 15, 63, 127):
            add(n, ("cells", i, "R", 1), "add", "-1/1000000000000", True, i)
            add(n, ("cells", i, "R", 0), "add", "-1/1000000000000", True, i)
        add(n, ("cells", 0), "shiftface", None, True, 0)
    for n in ("uncoordinated", "coordinated"):
        for a in ("-2/1", "2/1"):
            add(N4, ("dissipation", n, "floor_stop_hi"), "add", a, True)
    add(N4, ("dissipation", "coordinated", "within"), "shortclass", None, True)
    return out


def apply(d, spec):
    label, cert, path, op, arg, adaptive, cell = spec
    o = d[cert]
    for p in path[:-1]:
        o = o[p]
    k = path[-1]
    if op == "replace":
        o[k] = arg
    elif op == "inward":
        c = V.C
        trip = (c["R"], c["P_load"]) if path[0] == "over_demand" else None
        r = V.run(c["q"], c["m"], c["ps"], c["pe"], c["mu"], c["b"], Q(1), c["q"], 8, trip)
        o[k] = e(r[arg] + Q(1 if arg == "lo" else -1, V.U))
    elif op == "shortclass":
        o[k] = e(q(o["floor_stop_lo"]) * Q(21, 20))
    elif op == "shiftface":
        # Perfect volume and disjoint interiors, wrong grid.
        o[k]["m"][1] = o[k+1]["m"][0] = "189999/1"
    elif op == "scale":
        o[k] = e(q(o[k]) * q(arg))
    elif op == "add":
        o[k] = e(q(o[k]) + q(arg))
    elif op == "flip":
        o[k] = not o[k]
    elif op == "text":
        o[k] = o[k][:-1] + ("0" if o[k][-1] != "0" else "1")
    elif op == "drop":
        del o[k]
    elif op == "insert":
        o[k] = "1/1"
    elif op == "delcell":
        del o[k]
    elif op == "dupcell":
        o.append(copy.deepcopy(o[k]))
    elif op == "swapcell":
        o[k] = copy.deepcopy(o[k + 1])
    elif op == "gapcell":
        a, b = q(o[k]["mu"][0]), q(o[k]["mu"][1])
        o[k]["mu"][0] = e(a + (b - a) / 100)
    elif op == "overlapcell":
        a, b = q(o[k]["m"][0]), q(o[k]["m"][1])
        o[k]["m"][1] = e(b + (b - a) / 100)
    elif op == "thincell":
        a, b = q(o[k]["q"][0]), q(o[k]["q"][1])
        o[k]["q"][1] = e(b - (b - a) / 100)
    elif op == "swapsides":
        z = o[k]
        z["fail"], z["safe"] = z["safe"], z["fail"]
    elif op == "collapse":
        o[k]["fail"] = o[k]["safe"]
    if adaptive:
        rederive(d, cert)


def resign(d, names):
    for n in names:
        d[n]["sha256"] = V.digest_of(d[n])


def verdict(d, cert, cell, pins=None):
    """Evaluate the changed cell, global schema, coverage and every summary."""
    try:
        shard = (0, 1) if cell is None else (cell, V.CELL_COUNT)
        V._verify_slice(d, pins, only=(cert,), shard=shard)
    except V.Reject as exc:
        return str(exc)
    return None


def challenge(label, d, cert, cell):
    resign(d, (cert,))
    digest = d[cert]["sha256"]
    un = verdict(d, cert, cell)
    pi = verdict(d, cert, cell, PINS)
    fresh = verdict(d, cert, cell, dict(PINS, **{cert: digest}))
    substantive = un and not un.startswith(("digest ", "pinned digest ", "malformed certificate data"))
    ok = digest != PINS[cert] and pi == "pinned digest " + cert and substantive and fresh == un
    return label, cert, digest, un, pi, fresh, bool(ok)


def mutant(spec):
    d = dict(GOOD)
    d[spec[1]] = copy.deepcopy(GOOD[spec[1]])
    apply(d, spec)
    return challenge(spec[0], d, spec[1], spec[6])


# ------------------------------------------------ sabotaged engines
SAB1 = [("no pneumatic dead time", "tau_dead", Q(0)), ("short dead time", "tau_dead", Q(1)),
        ("halved reaction time", "t_react", Q(1, 2)), ("halved build-up", "t_build", Q(1, 2)),
        ("no quadratic drag", "c2", Q(0)), ("doubled drag", "c2", Q(12)), ("no rolling drag", "c0", Q(0)),
        ("optimistic dry adhesion", "mu_dry", Q(16, 100)), ("no rotary inertia", "rot", Q(1)),
        ("wrong gravity", "g", Q(10)), ("short train", "L", Q(100))]
SAB3 = SAB1 + [("wheel-slide margin removed", "kappa", Q(1)), ("over-strong brakes", "b", Q(12, 10)),
               ("overvoltage set point", "Vset", Q(3800)), ("lossless recovery cutoff", "v_cut", Q(0))]
DYN3 = ("stop_hi", "base_uniform_stop_lo", "base_trip_stop_lo", "regen_mech_kj_lo", "base_regen_mech_kj_hi")


def sabotage(job):
    kind, (name, key, val) = job
    label = "engine sabotage (%s): %s" % (kind, name)
    old = E.SPEC[key]
    d = {k: copy.deepcopy(v) for k, v in GOOD.items()}
    try:
        E.SPEC[key] = val
        if kind == "scenario":
            c = E.enc(E.scenario_witness())
            for grp in ("over_demand", "bounded"):
                d[N1][grp].update({k: v for k, v in c[grp].items() if k not in ("p_cap", "kinetic_kj")})
            E.SPEC[key] = old
            rederive(d, N1)
            cert, cell = N1, None
        else:
            cell, cert = 50, N3
            z = d[N3]["cells"][cell]
            c = E.enc(E.cell3(tuple(tuple(q(x) for x in z[k]) for k in ("mu", "q", "m")))[0])
            z.update({k: c[k] for k in DYN3})
            E.SPEC[key] = old
            rederive(d, N3)
    finally:
        E.SPEC[key] = old
    return challenge(label, d, cert, cell)


# ------------------------------------------------ crippled verifiers
def cripple(job):
    kind, name, arg = job
    V.CACHE.clear()
    if kind == "physics":
        key, val = arg
        old = V.P[key]
        V.P[key] = val
        try:
            errors = [verdict(GOOD, N1, None, pins) for pins in (None, PINS)]
            passed = errors[0] is not None and errors[0] == errors[1]
        finally:
            V.P[key] = old
            V.CACHE.clear()
        return name, passed
    attr, repl, spec = arg
    d = copy.deepcopy(GOOD)
    apply(d, spec)
    n, cell = spec[1], spec[6]
    healthy = challenge(name, d, n, cell)[-1]
    pins = dict(PINS, **{n: d[n]["sha256"]})
    old = getattr(V, attr)
    setattr(V, attr, repl)
    V.CACHE.clear()
    try:
        accepted = [verdict(d, n, cell, p) is None for p in (None, pins)]
    finally:
        setattr(V, attr, old)
        V.CACHE.clear()
    return name, healthy and all(accepted)


def lax_eq(got, want, why):
    V.num(got)


def lax_enclose(*a):
    return None


def lax_partition(cells, box):
    return [[(V.num(c[k][0]), V.num(c[k][1])) for k in ("mu", "q", "m")] for c in cells]


CRIPPLES = [("physics", "quadratic drag ignored", ("c2", Q(0))), ("physics", "short dead time", ("tau_dead", Q(1, 2))),
            ("physics", "rotary inertia ignored", ("rot", Q(1))), ("physics", "grade gravity wrong", ("g", Q(10))),
            ("physics", "halved reaction", ("t_react", Q(1, 2))), ("physics", "short train", ("L", Q(50))),
            ("physics", "dry adhesion inflated", ("mu_dry", Q(15, 100))),
            ("physics", "voltage limit inflated", ("Vmax", Q(3900))),
            ("check", "equalities skipped", ("eq", lax_eq, ("x", N1, ("atp_margin",), "scale", "21/20", False, None))),
            ("check", "dynamic replay skipped", ("enclose", lax_enclose, ("x", N1, ("over_demand", "stop_lo"), "add", "20/1", True, None))),
            ("check", "cell replay skipped", ("enclose", lax_enclose, ("x", N3, ("cells", 0, "stop_hi"), "add", "-3/1", True, 0))),
            ("check", "coverage skipped", ("partition", lax_partition, ("x", N3, ("cells", 40), "swapcell", None, True, 40)))]


def genuine(job):
    n, shard = job
    for pins in (None, PINS):
        V._verify_slice(GOOD, pins, only=(n,), shard=shard)


def run_job(job):
    f, a = job
    return f, {"g": genuine, "m": mutant, "s": sabotage, "c": cripple}[f](a)


def integrity():
    for n in V.NAMES:
        d = dict(GOOD)
        d[n] = dict(d[n], sha256="0" * 64)
        for pins in (None, PINS):
            if verdict(d, n, None, pins) != "digest " + n:
                raise SystemExit("digest corruption missed")
    for pins in ({}, dict(PINS, extra="1"), [], {"x": True}):
        if verdict(GOOD, N1, None, pins) != "schema of pins":
            raise SystemExit("bad pin table accepted")
    bad = ('{"x":"a","x":"b"}', '{"x":{"k":true,"k":false}}', '1', '1.0', '1e99',
           'NaN', 'Infinity', '-Infinity', '{')
    for sample in bad:
        try:
            V.parse_json(sample)
        except V.Reject:
            continue
        raise SystemExit("malformed input accepted")
    print("integrity controls       %3d digest, 4 pin tables, %d JSON inputs" % (len(V.NAMES), len(bad)))


def main():
    integrity()
    muts = specs()
    if len(muts) < 522 or len({m[0] for m in muts}) != len(muts):
        raise SystemExit("insufficient or duplicate mutation labels")
    # In the runner, a separate verifier already checks every cell in
    # this interpreter mode. Repeat genuine controls here for each target.
    # Standalone runs also cover the untouched cells.
    if sys.argv[1:] == ["--paired"]:
        targets = {s[6] for s in muts if s[6] is not None} | {40, 50}
        shards = [(i, V.CELL_COUNT) for i in sorted(targets)]
    elif not sys.argv[1:]:
        shards = [(i, 16) for i in range(16)]
    else:
        raise SystemExit("usage: mutation_tests.py [--paired]")
    jobs = [("g", (n, shard)) for n in (N3, N4) for shard in shards]
    jobs += [("g", (n, (0, 1))) for n in (N1, N2)]
    jobs += [("c", c) for c in CRIPPLES]
    jobs += [("s", ("scenario", s)) for s in SAB1] + [("s", ("cell", s)) for s in SAB3]
    jobs += [("m", m) for m in muts]
    workers = int(os.environ.get("RAILCERT_JOBS", "0")) or min(12, os.cpu_count() or 1)
    with multiprocessing.get_context("fork").Pool(workers) as p:
        res = p.map(run_job, jobs, 4)
    bad = 0
    seen = set()
    for kind in ("m", "s"):
        rows = [r for f, r in res if f == kind]
        for label, n, digest, un, pi, fresh, ok in rows:
            if digest in seen or not ok:
                bad += 1
                print("INVALID", label, "duplicate" if digest in seen else "", un, pi, fresh)
            seen.add(digest)
        for name in (V.NAMES if kind == "m" else ("sabotaged engines",)):
            group = [r for r in rows if kind == "s" or r[1] == name]
            print("%-24s %3d  pinned %3d  unpinned %3d  re-pinned %3d" %
                  (name, len(group), sum(r[4] == "pinned digest " + r[1] for r in group),
                   sum(bool(r[3]) for r in group), sum(bool(r[5]) for r in group)))
    crp = [r for f, r in res if f == "c"]
    for label, ok in crp:
        if not ok:
            bad += 1
            print("UNDETECTED", label)
    print("crippled verifiers       %3d  exposed %3d in both modes" % (len(crp), sum(ok for _, ok in crp)))
    print("total mutants %d, kill rate %s" % (len(muts), "100%" if not bad else "BELOW 100%"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
