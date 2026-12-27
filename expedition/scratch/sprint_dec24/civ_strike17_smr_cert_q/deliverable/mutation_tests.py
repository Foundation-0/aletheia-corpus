#!/usr/bin/env python3
"""Mutation and negative-control suite for the SMRCert-Q verifier.

Each test specifies the rejection for both trust modes. Body edits are resealed.
Malformed bytes and broken seals must fail before pinning. Engine forgeries must
fail the intended proof check. Verifier faults run on the genuine pinned bytes.
Positive controls deliberately agree with altered physics on one upgrade cell.
Usage: mutation_tests.py [--shard i/n]
"""
import ast
import hashlib
import importlib.util
import json
import multiprocessing
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
WORKERS = 8
FILES = ("smr_engine.py", "verify_smr_certs.py", "mutation_tests.py")


def fresh(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(name, mod)  # first load is picklable by worker pools
    spec.loader.exec_module(mod)
    return mod


V = fresh("verify_smr_certs")
BLOBS = V.read_blobs(os.path.join(HERE, "certs"))
MUT = []


def seal(body):
    t = json.dumps(body, sort_keys=True, separators=(",", ":"))
    return ('{"body":%s,"sha256":"%s"}\n' % (t, hashlib.sha256(t.encode()).hexdigest())).encode()


def body_of(n):
    return V.load(BLOBS[n], n, True)


def add(name, cert, fn):
    """Body mutation: fn edits the parsed body in place; the result is re-sealed."""
    def make():
        b = body_of(cert)
        fn(b)
        return dict(BLOBS, **{cert: seal(b)})
    MUT.append((name, cert, make, False))


def add_raw(name, cert, fn):
    MUT.append((name, cert, lambda: fn(dict(BLOBS)), False))


def at(b, path):
    for k in path[:-1]:
        b = b[k]
    return b, path[-1]


def put(path, value):
    def fn(b):
        o, k = at(b, path)
        o[k] = value(o[k]) if callable(value) else value
    return fn


def drop(path):
    def fn(b):
        o, k = at(b, path)
        del o[k]
    return fn


def shift(delta):
    return lambda s: str(Fr(s) + Fr(delta))


def scale(f):
    return lambda s: str(Fr(s) * Fr(f))


def both(*fns):
    def fn(b):
        for f in fns:
            f(b)
    return fn


# ------------------------------------------------------------------ wrong-physics forgeries
def par(**kw):
    """Forgery by altered plant parameters; also usable as an accept control."""
    return ("par", kw)


# Dropping the latent boil-off entirely freezes the level, i.e. equals no_uncover_area_loss.
PHYSICS = {
    "constant_loop_flow": ("mode", {"mconst": Fr(75)}),
    "no_uncover_area_loss": ("mode", {"no_uncover": True}),
    "constant_flow_and_UA": ("mode", {"mconst": Fr(75), "UAconst": Fr(13)}),
    "latent_heat_plus_20pct": par(hfg="13542/5"),
    "latent_heat_plus_1pct": par(hfg="227957/100"),
    "decay_heat_minus_1pct": ("decay", {"A": "30789/500000"}),
    "decay_heat_minus_10pct": ("decay", {"A": "2799/50000"}),
    "decay_short_operation": ("decay", {"Top": "31536000"}),
    "decay_shift_60s": ("decay", {"shift": "60"}),
    "gas_growth_dropped": par(cdot="0"),
    "gas_resistance_dropped": par(rg="0"),
    "fouling_halved": ("scale", {"Rf": Fr(1, 2)}),
    "wall_resistance_dropped": par(Rfix="3/20"),
    "dry_tube_cooling_20pct": par(eps="1/5"),
    "primary_heat_capacity_up": par(C="160000"),
    "loop_friction_reduced": par(K="1/5"),
    "expansion_coefficient_up": par(beta="1/300"),
    "elevation_head_up": par(zcore="-6"),
    "pool_temperature_minus_2K": ("shift", {"Tp0": Fr(-2)}),
    "initial_primary_cooler": par(Tinit="280"),
    "pool_cp_plus_5pct": par(cpw="441/100"),
    "pool_boils_at_110C": par(Tsat="110"),
    "hx_area_plus_2pct": par(Ahx="51/5"),
    "film_coefficient_up": par(href="7"),
    "pool_mass_plus_1pct": ("scale", {"M1": Fr(101, 100)}),
    "pool_footprint_shrunk": ("scale", {"mu": Fr(9, 10)}),
    "coolant_cp_up": par(cpp="6"),
    "truncation_bound_dropped": ("euler", {}),
}


def wrong_engine(kind, kw):
    """Fresh engine module plus a plant editor realising one wrong physics."""
    E = fresh("smr_engine")
    mode = {}
    if kind == "mode":
        mode = dict(kw)
    if kind == "decay":
        E.DEC = E.num(dict(E.DECAY, **kw))
        E.DK = E.Decay()
    if kind == "euler":
        true = E.gbound

        def euler(p, etam, t0, t1, side, md):
            return true(p, etam, t0, t1, -side, md)
        E.gbound = euler

    def edit(p):
        for k, v in kw.items():
            if kind == "par":
                p[k] = Fr(v)
            elif kind == "scale":
                p[k] = p[k] * v
            elif kind == "shift":
                p[k] = p[k] + v
        return p
    return E, mode, edit


def forged(E, mode, w, b, grid, like, rsv):
    """Tube of the same length as the genuine one (or as far as the wrong model allows)."""
    U, L, ext = E.safe_tube(w, b, grid[:like["steps"] + 1], mode, rsv)
    n = len(U) - 1
    return {"kind": "safe", "steps": n, "t_safe": grid[n], "upper": U, "lower": L,
            "claims": E.claim(ext)}


def forge_cert1(kind, kw):
    def make():
        E, mode, edit = wrong_engine(kind, kw)
        b = body_of("cert1")
        p, r = edit(E.num(E.BASE)), edit(E.num(E.BASE))
        b["exact_safe"] = forged(E, mode, p, r, b["grid"], {"steps": len(b["grid"]) - 1},
                                 E.NO_RESERVE)
        return dict(BLOBS, cert1=seal(b))
    return make


def retotal(b):
    for c in b["cells"]:
        c["gain"] = str(Fr(c["upgrade"]["t_safe"], c["baseline"]["t_violation"]) - 1)
    tu = [c["upgrade"]["t_safe"] for c in b["cells"]]
    tb = [c["baseline"]["t_violation"] for c in b["cells"]]
    b["min_gain"] = str(min(Fr(c["gain"]) for c in b["cells"]))
    b["min_upgrade_t"], b["max_baseline_t"] = min(tu), max(tb)
    b["uniform_gain"] = str(Fr(min(tu), max(tb)) - 1)


def forged_cell(kind, kw, i):
    E, mode, edit = wrong_engine(kind, kw)
    b = body_of("cert3")
    c = b["cells"][i]
    w, r = (edit(p) for p in E.cell_plants(E.UPGRADE, c["index"]))
    c["upgrade"] = forged(E, mode, w, r, b["grid"], c["upgrade"], E.RESERVE)
    return b


def forge_cert3(kind, kw, i):
    def make():
        b = forged_cell(kind, kw, i)
        retotal(b)
        return dict(BLOBS, cert3=seal(b))
    return make


def forge_cert4(kind, kw):
    def make():
        E, mode, edit = wrong_engine(kind, kw)
        b = body_of("cert4")
        p, r = edit(E.num(E.UPGRADE)), edit(E.num(E.UPGRADE))
        b["upgrade"] = forged(E, mode, p, r, b["grid"], b["upgrade"], E.NO_RESERVE)
        b["efficiency"] = str(Fr(b["upgrade"]["t_safe"], b["ceiling"]))
        return dict(BLOBS, cert4=seal(b))
    return make


def accept_control(item):
    """A verifier sharing the wrong physics accepts the forged cell: kills are physical."""
    name, (kind, kw) = item
    W = fresh("verify_smr_certs")
    b = forged_cell(kind, kw, 0)
    c = b["cells"][0]
    fixed = {}
    if kind == "decay":
        W.DECAY.update({k: Fr(v) for k, v in kw.items()})
    elif kind == "mode":
        fixed = {"fixed_flow": kw.get("mconst"), "fixed_ua": kw.get("UAconst"),
                 "covered": kw.get("no_uncover", False)}
    ps = []
    for j in (1, 0):
        d = W.corner(W.DUAL, c["index"], j).d
        for k, v in kw.items():
            if kind == "par":
                d[k] = Fr(v)
            elif kind == "scale":
                d[k] = d[k] * v
            elif kind == "shift":
                d[k] = d[k] + v
        ps.append(W.Plant(d, **fixed))
    try:
        W.check_safe(c["upgrade"], ps[0], ps[1], b["grid"], W.RESERVE)
    except W.Reject as exc:
        return name, "NOT ACCEPTED: %s" % exc
    return name, "ok"


def register_forgeries():
    for name, (kind, kw) in PHYSICS.items():
        MUT.append(("forge1:" + name, "cert1", forge_cert1(kind, kw), True))
        MUT.append(("forge3:" + name, "cert3", forge_cert3(kind, kw, 3), True))
        MUT.append(("forge4:" + name, "cert4", forge_cert4(kind, kw), True))

    def side(ci, which, value):
        """Honest tube for an easier plant relabelled as the published cliff plant."""
        def make():
            E = fresh("smr_engine")
            b = body_of("cert2")
            c = b["cliffs"][ci]
            p = E.num(dict(E.BASE, **dict(c["overrides"], **{c["key"]: value})))
            c[which] = (E.safe_block(p, p, c["grid"]) if which == "safe"
                        else E.fail_block(p, p["eta"], c["grid"]))
            return dict(BLOBS, cert2=seal(b))
        return make
    for ci, which, val in ((0, "safe", "1/4"), (0, "bad", "1/3"), (1, "safe", "132000"),
                           (1, "bad", "130000"), (0, "safe", "1224/4096"),
                           (2, "safe", "3/4"), (1, "bad", "130900")):
        MUT.append(("cliff%d:%s_from_%s" % (ci, which, val), "cert2", side(ci, which, val), True))

    def shrunk(i, axis, j):
        """Cell proved only for a halved range on one axis but labelled as the full cell."""
        def make():
            E = fresh("smr_engine")
            b = body_of("cert3")
            c = b["cells"][i]
            w, g = E.cell_plants(E.UPGRADE, c["index"])
            for k in axis:
                mid = (w[k] + g[k]) * Fr(1, 2)
                (w if j else g)[k] = mid
            c["upgrade"] = forged(E, {}, w, g, b["grid"], c["upgrade"], E.RESERVE)
            retotal(b)
            return dict(BLOBS, cert3=seal(b))
        return make
    for ax in (("eta",), ("Tp0",), ("Rf", "c0")):
        for j in (0, 1):
            MUT.append(("shrunk_cell:%s:%d" % (ax[0], j), "cert3", shrunk(0, ax, j), True))
    MUT.append(("shrunk_last_cell:eta", "cert3", shrunk(63, ("eta",), 1), True))


# ------------------------------------------------------------------ certificate tampering
def register_tampering():
    K = 1 << 16
    for blk, side, i, d in (("exact_safe", "upper", 10, -K), ("exact_safe", "upper", 300, -K),
                            ("exact_safe", "upper", 900, -K), ("exact_safe", "upper", 500, 2 * K),
                            ("exact_safe", "lower", 10, K), ("exact_safe", "lower", 600, K),
                            ("exact_safe", "upper", 0, -1), ("exact_safe", "lower", 0, 1),
                            ("exact_violation", "lower", 700, K),
                            ("exact_violation", "lower", 968, 1 << 20),
                            ("ablation_no_uncover", "upper", 800, -K),
                            ("ablation_const_flow", "lower", 400, K)):
        add("node:%s:%s:%d:%d" % (blk, side, i, d), "cert1",
            put((blk, side, i), lambda x, d=d: x + d))
    add("node:linear", "cert1", put(("linear", "tube", "upper", 400), lambda x: x - K))
    for f, d in (("Thot_max", "-1/4"), ("Thot_max", "1/4"), ("Tclad_max", "-1/4"),
                 ("HF_max", "-1/50"), ("wet_min", "1/50")):
        add("claim:%s:%s" % (f, d), "cert1", put(("exact_safe", "claims", f), shift(d)))

    def cut(b):
        t = b["exact_violation"]
        t["steps"] -= 60
        t["lower"] = t["lower"][:t["steps"] + 1]
        t["t_violation"] = b["grid"][t["steps"]]
    add("violation_truncated", "cert1", cut)

    def extend(b):
        t = b["exact_safe"]
        t["steps"] += 2
        for s in ("upper", "lower"):
            t[s] += [t[s][-1]] * 2
        t["t_safe"] = b["grid"][t["steps"]]
    add("safe_extended", "cert1", extend)

    def swap(p1, p2):
        def fn(b):
            (a, i), (c, j) = at(b, p1), at(b, p2)
            a[i], c[j] = c[j], a[i]
        return fn
    add("tube_sides_swapped", "cert1", swap(("exact_safe", "upper"), ("exact_safe", "lower")))
    add("linear_as_exact", "cert1", swap(("linear", "tube"), ("exact_safe",)))
    add("covered_as_exact", "cert1", swap(("ablation_no_uncover",), ("exact_safe",)))
    add("constflow_as_exact", "cert1", swap(("ablation_const_flow",), ("exact_violation",)))
    add("trip_list_empty", "cert1", put(("exact_violation", "trips"), []))
    add("trip_relabelled", "cert1", put(("exact_violation", "trips"), ["heat_flux"]))
    add("trip_extra", "cert1", put(("exact_violation", "trips"), ["subcooling", "heat_flux"]))
    add("trip_time_early", "cert1", put(("exact_violation", "t_violation"), 180000))
    add("horizon_short", "cert1", put(("horizon",), 255600))
    add("horizon_string", "cert1", put(("horizon",), "259200"))
    add("m_const_plus_1pct", "cert1", put(("linear", "m_const"), scale("101/100")))
    add("UA_const_plus_1pct", "cert1", put(("linear", "UA_const"), scale("101/100")))
    add("UA_const_minus_1pct", "cert1", put(("linear", "UA_const"), scale("99/100")))
    add("pool_left_up", "cert1", put(("linear", "pool_left_kg"), shift(10)))
    add("pool_left_down", "cert1", put(("linear", "pool_left_kg"), shift(-10)))
    add("flow_claim_low", "cert1", put(("flow_at_t_safe", 1), shift(-1)))
    add("flow_claim_high", "cert1", put(("flow_at_t_safe", 0), shift(1)))
    add("wet_claim", "cert1", put(("wet_at_t_safe", 0), shift("1/20")))
    add("grid_point_moved", "cert1", put(("grid", 500), lambda t: t + 200))
    add("grid_duplicate", "cert1", lambda b: b["grid"].__setitem__(7, b["grid"][6]))
    add("grid_late_start", "cert1", put(("grid", 0), 1))
    add("grid_last_short", "cert1", put(("grid", -1), 259199))
    add("grid_point_removed", "cert1", drop(("grid", 400)))
    add("ablation_removed", "cert1", drop(("ablation_const_flow",)))
    add("extra_field", "cert1", put(("note",), "trust me"))
    # Never materialise an inexact value, even for a negative parser test.
    for name, token in (("float_number", b"208944.0"), ("exponent", b"1e-9"),
                        ("nan", b"NaN"), ("infinity", b"Infinity")):
        add_raw(name, "cert1", lambda bl, token=token: dict(
            bl, cert1=bl["cert1"].replace(b'"t_safe":208944', b'"t_safe":' + token, 1)))
    add("bool_as_int", "cert1", put(("grid", 0), False))
    add("rational_unreduced", "cert1", put(("plant", "Rfix"), "2/8"))
    add("rational_decimal", "cert1", put(("plant", "Rfix"), "0.25"))
    for k, v in (("dTsub_min", "0"), ("Tclad_max", "400"), ("HF_max", "1"), ("wet_min", "0"),
                 ("Fpk", "1"), ("Rwf", "1")):
        add("limit:" + k, "cert1", put(("limits", k), v))
    add("limit4:dTsub_min", "cert4", put(("limits", "dTsub_min"), "5"))
    for k, v in (("A", "3/50"), ("Top", "31536000"), ("shift", "100")):
        add("decay:" + k, "cert2", put(("decay", k), v))
    for k, v in (("K", "1/5"), ("hfg", "2500"), ("eps", "1/5"), ("cdot", "0"), ("M1", "125000"),
                 ("eta", "9/10"), ("zcore", "-5"), ("banks", [["4", "8", "1"]])):
        add("plant:" + k, "cert2", put(("plant", k), v))

    add("cliff_dropped", "cert2", drop(("cliffs", 0)))
    add("cliff_reordered", "cert2", swap(("cliffs", 0), ("cliffs", 1)))
    add("cliff_duplicated", "cert2", lambda b: b["cliffs"].__setitem__(2, b["cliffs"][1]))
    add("cliff_sides_swapped", "cert2", swap(("cliffs", 0, "safe_value"), ("cliffs", 0, "bad_value")))
    add("cliff_zero_width", "cert2", both(put(("cliffs", 0, "safe_value"), "307/1024"),
                                          put(("cliffs", 0, "relative_width"), "0")))

    def move(ci, which, val):
        def fn(b):
            c = b["cliffs"][ci]
            c[which] = val
            s, v = Fr(c["safe_value"]), Fr(c["bad_value"])
            c["relative_width"] = str(abs(v - s) * Fr(1, max(s, v)))
        return fn
    add("cliff_safe_nudged", "cert2", move(0, "safe_value", "2455/8192"))
    add("cliff_bad_nudged", "cert2", move(0, "bad_value", "2451/8192"))
    add("cliff_wide", "cert2", move(0, "safe_value", "1/4"))
    add("mass_safe_nudged", "cert2", move(1, "safe_value", "130980"))
    add("mass_bad_nudged", "cert2", move(1, "bad_value", "131040"))
    add("friction_safe_nudged", "cert2", move(2, "safe_value", "6499/8192"))
    add("friction_bad_nudged", "cert2", move(2, "bad_value", "203/256"))
    add("cliff_width_misstated", "cert2", put(("cliffs", 1, "relative_width"), "1/2000"))
    add("cliff_overrides", "cert2", put(("cliffs", 0, "overrides", "M1"), "170000"))
    add("cliff_key", "cert2", put(("cliffs", 0, "key"), "Rf"))

    def short72(b):
        """A perfectly valid tube that simply stops one hour before the horizon."""
        E = fresh("smr_engine")
        c = b["cliffs"][0]
        p = E.num(dict(E.BASE, **dict(c["overrides"], c0=c["safe_value"])))
        c["safe"] = E.safe_block(p, p, c["grid"][:-6])
    add("cliff_safe_stops_71h", "cert2", short72)

    add("cell_dropped", "cert3", drop(("cells", 17)))
    add("cell_duplicated", "cert3", lambda b: b["cells"].__setitem__(5, b["cells"][4]))
    add("cells_swapped", "cert3", swap(("cells", 0), ("cells", 63)))
    add("cells_swapped_relabelled", "cert3", both(
        swap(("cells", 0, "upgrade"), ("cells", 1, "upgrade")), retotal))
    add("easy_cell_reused", "cert3", both(
        lambda b: b["cells"][1].__setitem__("upgrade", b["cells"][0]["upgrade"]), retotal))
    add("hard_baseline_reused", "cert3", both(
        lambda b: b["cells"][0].__setitem__("baseline", b["cells"][63]["baseline"]), retotal))
    add("cell_index_relabelled", "cert3", put(("cells", 0, "index"), [0, 0, 1]))
    add("box_eta_shrunk", "cert3", put(("box", "eta"), ["19/20", "21/20"]))
    add("box_Tp0_shrunk", "cert3", put(("box", "Tp0"), ["20", "30"]))
    add("box_s_shrunk", "cert3", put(("box", "s"), ["0", "1/2"]))
    add("smap_gas_shrunk", "cert3", put(("smap", "c0"), ["1/50", "1/25"]))
    add("split_coarser", "cert3", put(("split",), 2))
    add("reserve_dropped", "cert3", put(("reserve",), ["0", "0", "0"]))
    add("gain_inflated", "cert3", put(("min_gain",), "1"))
    add("gain_deflated", "cert3", put(("min_gain",), "3/4"))
    add("uniform_gain_inflated", "cert3", put(("uniform_gain",), "1/2"))
    add("cell_gain_inflated", "cert3", put(("cells", 0, "gain"), "2"))
    add("min_upgrade_time", "cert3", put(("min_upgrade_t",), lambda t: t + 1200))
    add("max_baseline_time", "cert3", put(("max_baseline_t",), lambda t: t - 1200))
    add("upgrade_more_water", "cert3", put(("upgrade_plant", "Mmk"), "70000"))
    add("baseline_less_water", "cert3", put(("baseline_plant", "M1"), "110000"))
    add("vent_removed", "cert3", put(("upgrade_plant", "cvent"), "1"))
    add("upgrade_extra_area", "cert3",
        put(("upgrade_plant", "banks"), [["5", "8", "3/5"], ["1", "4", "1/2"]]))
    add("single_elevation", "cert3", put(("upgrade_plant", "banks"), [["5", "8", "1"]]))

    def cell_early(b):
        t = b["cells"][0]["baseline"]
        t["steps"] -= 40
        t["lower"] = t["lower"][:t["steps"] + 1]
        t["t_violation"] = b["grid"][t["steps"]]
        retotal(b)
    add("baseline_trip_early", "cert3", cell_early)
    for i, side_, d in ((0, "upper", -K), (1, "lower", K), (2, "upper", 4 * K)):
        add("cell_node:%d" % i, "cert3",
            put(("cells", i, "upgrade", side_, 350), lambda x, d=d: x + d))
    add("cell_claim", "cert3", put(("cells", 0, "upgrade", "claims", "HF_max"), "1/2"))

    def ceil(new, feas):
        def fn(b):
            b["ceiling"], b["ceiling_feasible"] = new, feas
            b["efficiency"] = str(Fr(b["upgrade"]["t_safe"], new))
        return fn
    add("ceiling_minus_120s", "cert4", ceil(492418, 492417))
    add("ceiling_minus_1h", "cert4", ceil(488938, 488937))
    add("ceiling_plus_1h", "cert4", ceil(496138, 496137))
    add("ceiling_no_primary_storage", "cert4", ceil(485000, 484999))
    add("ceiling_loose_bracket", "cert4", put(("ceiling_feasible",), lambda t: t - 1))
    add("capacity_sensible_dropped", "cert4", put(("pool_capacity_kJ",), "270840000"))
    add("capacity_latent_dropped", "cert4", put(("pool_capacity_kJ",), "35280000"))
    add("efficiency_inflated", "cert4", put(("efficiency",), "19/20"))
    add("energy_efficiency_inflated", "cert4", put(("energy_efficiency",), "19/20"))
    add("head_bound_reduced", "cert4", put(("head_max",), "8"))
    add("ua_floor_inflated", "cert4", put(("ua_floor",), "5"))
    add("ua_floor_time", "cert4", put(("ua_floor_time",), 6000))
    add("cell_ceiling_low", "cert4", put(("cells", 0, "ceiling"), lambda t: t - 600))
    add("cell_ceiling_high", "cert4", put(("cells", 0, "ceiling"), lambda t: t + 600))
    add("cell_efficiency", "cert4", put(("cells", 9, "efficiency"), "9/10"))
    add("min_cell_efficiency", "cert4", put(("min_cell_efficiency",), "4/5"))
    add("ceiling_cell_dropped", "cert4", drop(("cells", 3)))
    add("ceiling_node", "cert4", put(("upgrade", "upper", 600), lambda x: x - K))

    for n in ("cert1", "cert2", "cert3", "cert4"):
        def flip(bl, n=n):
            raw = bytearray(bl[n])
            raw[-5] = ord("0") if raw[-5] != ord("0") else ord("1")
            bl[n] = bytes(raw)
            return bl
        add_raw("digest_tampered:" + n, n, flip)

    def edit_no_reseal(bl):
        bl["cert2"] = bl["cert2"].replace(b'"1225/4096"', b'"1226/4096"')
        return bl
    add_raw("body_edited_without_reseal", "cert2", edit_no_reseal)
    add_raw("whitespace_added", "cert1", lambda bl: dict(bl, cert1=bl["cert1"] + b" "))
    add_raw("duplicate_key", "cert1", lambda bl: dict(
        bl, cert1=bl["cert1"].replace(b'"horizon":', b'"horizon":1,"horizon":', 1)))
    add_raw("files_exchanged", "cert1", lambda bl: dict(bl, cert1=bl["cert2"], cert2=bl["cert1"]))
    add_raw("file_missing", "cert4", lambda bl: {k: v for k, v in bl.items() if k != "cert4"})
    add_raw("file_extra", "cert4", lambda bl: dict(bl, cert5=bl["cert4"]))

    add_raw("invalid_ascii", "cert1", lambda bl: dict(bl, cert1=bl["cert1"] + b"\xff"))
    add_raw("nested_array", "cert1", lambda bl: dict(bl, cert1=b"[" * 4000))
    add("fixed_safe_missing", "cert1", drop(("ablation_const_flow_safe",)))
    add("fixed_wrong_start", "cert1", put(("ablation_const_flow_safe", "lower", 0), 0))
    add("linear_kg_minus_one", "cert1", put(("linear", "pool_left_kg"), shift(-1)))
    add("m_one_tick", "cert1", put(("linear", "m_const"), shift("1/256")))
    add("ua_one_tick", "cert1", put(("linear", "UA_const"), shift("1/256")))
    add("flow_one_tick", "cert1", put(("flow_at_t_safe", 1), shift("1/4096")))
    add("wet_one_tick", "cert1", put(("wet_at_t_safe", 0), shift("-1/4096")))
    add("hot_one_tick", "cert1", put(("exact_safe", "claims", "Thot_max"), shift("1/4096")))
    add("wet_min_one_tick", "cert1", put(("exact_safe", "claims", "wet_min"), shift("-1/4096")))
    add("bool_trip_steps", "cert2", put(("cliffs", 2, "bad", "steps"), False))
    add("gas_hits_one", "cert2", move(0, "bad_value", "116/125"))
    add("coarse_flux", "cert2", put(("cliffs", 2, "safe", "claims", "HF_max"), "3277/4096"))
    add("bool_index", "cert3", put(("cells", 1, "index", 2), True))
    add("bool_extreme", "cert3", put(("min_upgrade_t",), False))
    add("bool_ceiling_index", "cert4", put(("cells", 0, "index", 0), False))
    add("bool_last_one", "cert4", put(("cells", 61, "index", 2), True))
    add("ceiling_minus_second", "cert4", ceil(492537, 492536))
    add("ceiling_plus_second", "cert4", ceil(492539, 492538))
    add("cell_ceiling_one_second", "cert4", put(("cells", 63, "ceiling"), lambda x: x + 1))
    add("release_plus_kJ", "cert4", put(("released_lower_kJ",), shift(1)))
    add("storage_minus_kJ", "cert4", put(("storage_upper_kJ",), shift(-1)))
    add("storage_omitted", "cert4", put(("storage_upper_kJ",), "0"))
    add("energy_one_tick", "cert4", put(("energy_efficiency",), shift("-1/1048576")))
    add("ua_floor_one_tick", "cert4", put(("ua_floor",), shift("-1/4096")))
    add("ua_floor_zero_denominator", "cert4", put(("ua_floor_time",), 60))
    add("ua_floor_neighbour", "cert4", put(("ua_floor_time",), 11940))
    add("ua_floor_off_grid", "cert4", put(("ua_floor_time",), 12001))


# ------------------------------------------------------------------ execution
UP = "upper tube step not certified"
LOW = "lower tube step not certified"
PIN = "pinned digest mismatch"
C0, C1 = "cell [0, 0, 0]: ", "cell [0, 0, 1]: "
MAXIMUM = "claimed maximum not reproduced"
WET = "claimed wetted fraction not reproduced"


def expectations():
    """An independent specification of the first failing check for each test."""
    table = {}

    def expect(why, names, before_pin=False):
        for name in names.split():
            if name in table:
                raise ValueError("duplicate expectation " + name)
            table[name] = (why if before_pin else PIN, why)

    expect("certificate set", "file_missing file_extra", True)
    expect("embedded digest mismatch", "body_edited_without_reseal digest_tampered:cert1 "
           "digest_tampered:cert2 digest_tampered:cert3 digest_tampered:cert4", True)
    expect("not canonical", "whitespace_added", True)
    expect("duplicate JSON key", "duplicate_key", True)
    expect("non-integer JSON number", "float_number exponent nan infinity", True)
    expect("invalid JSON", "invalid_ascii nested_array", True)
    for label in PHYSICS:
        why = {"initial_primary_cooler": "upper tube start", "coolant_cp_up": LOW}.get(label, UP)
        expect(why, "forge1:" + label + " forge4:" + label)
        expect("cell [0, 0, 3]: " + why, "forge3:" + label)
    expect(UP, "cliff0:safe_from_1/4 cliff1:safe_from_132000 cliff0:safe_from_1224/4096 "
           "cliff2:safe_from_3/4")
    expect(LOW, "cliff0:bad_from_1/3 cliff1:bad_from_130000 cliff1:bad_from_130900")
    expect(C0 + UP, "shrunk_cell:eta:0 shrunk_cell:eta:1 shrunk_cell:Tp0:1 shrunk_cell:Rf:1")
    expect(C0 + LOW, "shrunk_cell:Tp0:0 shrunk_cell:Rf:0")
    expect("cell [3, 3, 3]: " + UP, "shrunk_last_cell:eta")
    expect("upper tube start", "node:exact_safe:upper:0:-1")
    expect("lower tube start", "node:exact_safe:lower:0:1 fixed_wrong_start")
    expect(UP, "node:exact_safe:upper:10:-65536 node:exact_safe:upper:300:-65536 "
           "node:exact_safe:upper:900:-65536 node:exact_safe:upper:500:131072 "
           "node:ablation_no_uncover:upper:800:-65536 node:linear safe_extended tube_sides_swapped "
           "linear_as_exact covered_as_exact grid_point_moved cliff_safe_nudged mass_safe_nudged "
           "friction_safe_nudged ceiling_node")
    expect(LOW, "node:exact_safe:lower:10:65536 node:exact_safe:lower:600:65536 "
           "node:exact_violation:lower:700:65536 node:exact_violation:lower:968:1048576 "
           "node:ablation_const_flow:lower:400:65536 constflow_as_exact cliff_bad_nudged mass_bad_nudged")
    expect(MAXIMUM, "claim:Thot_max:-1/4 claim:Thot_max:1/4 claim:Tclad_max:-1/4 "
           "claim:HF_max:-1/50 hot_one_tick coarse_flux")
    expect(WET, "claim:wet_min:1/50 wet_min_one_tick")
    expect("no certified trip", "violation_truncated trip_list_empty trip_relabelled trip_extra "
           "friction_bad_nudged")
    expect("trip time off grid", "trip_time_early")
    expect("horizon", "horizon_short")
    expect("integer expected", "horizon_string bool_trip_steps bool_extreme")
    expect("nominal flow", "m_const_plus_1pct m_one_tick")
    expect("nominal conductance", "UA_const_plus_1pct UA_const_minus_1pct ua_one_tick")
    expect("linear inventory", "pool_left_up pool_left_down linear_kg_minus_one")
    expect("flow or wetted-area enclosure", "flow_claim_low flow_claim_high wet_claim "
           "flow_one_tick wet_one_tick")
    expect("grid not increasing", "grid_duplicate")
    expect("grid ends", "grid_late_start grid_last_short bool_as_int")
    expect("safe time off grid", "grid_point_removed")
    expect("unexpected or missing field", "ablation_removed extra_field files_exchanged fixed_safe_missing")
    expect("rational not in lowest terms", "rational_unreduced")
    expect("malformed rational", "rational_decimal")
    for prefix, why, fields in (
            ("limit", "limits", "dTsub_min Tclad_max HF_max wet_min Fpk Rwf"),
            ("limit4", "limits", "dTsub_min"), ("decay", "decay", "A Top shift"),
            ("plant", "plant", "K hfg eps cdot M1 eta zcore banks")):
        for key in fields.split():
            expect(why + ": " + key, prefix + ":" + key)
    expect("bad list", "cliff_dropped cell_dropped ceiling_cell_dropped")
    expect("cliff identity", "cliff_reordered cliff_duplicated cliff_key")
    expect("cliff orientation", "cliff_sides_swapped cliff_zero_width")
    expect("cliff width", "cliff_wide cliff_width_misstated")
    expect("gas domain", "gas_hits_one")
    expect("overrides: M1", "cliff_overrides")
    expect("safe side must reach 72 h", "cliff_safe_stops_71h")
    expect("cells must tile the box", "cell_duplicated cells_swapped cell_index_relabelled")
    expect("cell index type", "bool_index")
    expect("minimum gain", "cells_swapped_relabelled gain_inflated gain_deflated")
    expect(C1 + UP, "easy_cell_reused")
    expect(C0 + LOW, "hard_baseline_reused")
    for ax in ("eta", "Tp0", "s"):
        expect("box: " + ax, "box_" + ax + "_shrunk")
    expect("smap: c0", "smap_gas_shrunk")
    expect("split", "split_coarser")
    expect("reserve", "reserve_dropped")
    expect("uniform gain", "uniform_gain_inflated")
    expect(C0 + "cell gain arithmetic", "cell_gain_inflated")
    expect("extreme times", "min_upgrade_time max_baseline_time")
    expect("upgrade: Mmk", "upgrade_more_water")
    expect("baseline: M1", "baseline_less_water")
    expect("upgrade: cvent", "vent_removed")
    expect("upgrade: banks", "upgrade_extra_area single_elevation")
    expect(C0 + "no certified trip", "baseline_trip_early")
    expect(C0 + UP, "cell_node:0")
    expect(C1 + LOW, "cell_node:1")
    expect("cell [0, 0, 2]: " + UP, "cell_node:2")
    expect(C0 + MAXIMUM, "cell_claim")
    expect("first-law ceiling", "ceiling_minus_120s ceiling_minus_1h ceiling_plus_1h "
           "ceiling_no_primary_storage ceiling_minus_second ceiling_plus_second")
    expect("ceiling bracket", "ceiling_loose_bracket")
    expect("pool capacity", "capacity_sensible_dropped capacity_latent_dropped")
    expect("efficiency", "efficiency_inflated")
    expect("energy efficiency", "energy_efficiency_inflated energy_one_tick")
    expect("head bound", "head_bound_reduced")
    expect("convective floor", "ua_floor_inflated ua_floor_time ua_floor_one_tick")
    expect("floor time", "ua_floor_zero_denominator ua_floor_off_grid")
    expect("floor time not maximal", "ua_floor_neighbour")
    expect("cell ceiling", "cell_ceiling_low cell_ceiling_high cell_ceiling_one_second")
    expect("ceiling cell index type", "bool_ceiling_index bool_last_one")
    expect("cell efficiency", "cell_efficiency")
    expect("minimum cell efficiency", "min_cell_efficiency")
    expect("energy ledger", "release_plus_kJ storage_minus_kJ storage_omitted")
    return table


EXPECTED = expectations()


def attempt(blobs, cert, pinned, verifier=V):
    try:
        verifier.verify_all(blobs, pinned, 1, cert)
    except verifier.Reject as exc:
        return str(exc)
    return None


def run(i):
    name, cert, make, physical = MUT[i]
    blobs = make()
    tag = hashlib.sha256(b"".join(k.encode() + blobs[k] for k in sorted(blobs))).hexdigest()
    return name, blobs != BLOBS, tag, attempt(blobs, cert, True), attempt(blobs, cert, False), physical


# Each change must match exactly one expression in a private copy of the checker.
# Genuine bytes force both modes to get past the digest layer and exercise the bug.
FAULTS = (
    ("root_off_by_one", 1, "    return r\n", "    return r + 1\n", "root enclosure"),
    ("buoyancy_sign", 1, 'centre - self.d["zcore"]', 'centre + self.d["zcore"]', "nominal flow"),
    ("friction_inverse", 1, 'd["K"] * d["cpp"]', 'Fr(d["cpp"], d["K"])', "nominal flow"),
    ("constant_flow", 1, "return root(dyad(self.buoy * head * Q, up), 3, up)",
     "return Fr(75)", "nominal flow"),
    ("gas_penalty_lost", 1, 'd["rg"] * Fr(c, 1 - c)', "0", "nominal conductance"),
    ("latent_frozen", 1, 'Fr(spare - fed * self.per_makeup, d["hfg"])', 'Fr(0)', "linear inventory"),
    ("no_area_loss", 1, 'self.covered or kg ==', 'self.covered or kg <=', LOW),
    ("wrong_centroid", 1, "da * (lo + top)", "da * (lo + hi)", LOW),
    ("no_gravity_feed", 4, 'min(d["Mmk"], Fr(spare, self.per_makeup))', 'Fr(0)', UP),
    ("vent_inactive", 4, 'min(self.d["cvent"],', 'min(Fr(1),', UP),
    ("decay_integral_scale", 1, 'DECAY["A"] * Fr(5, 4)', 'DECAY["A"]', LOW),
    ("upper_step_duration", 1, "gain >= (t1 - t0)", "gain >= (t1 - t0 + 1)", UP),
    ("lower_step_duration", 1, "gain <= (t1 - t0)", "gain <= (t1 - t0 - 1)", LOW),
    ("hot_for_inlet", 1, " - Tmax + half", " - Tmax - half", MAXIMUM),
    ("peak_factor_missing", 1, 'Fr(2 * half * L["Fpk"]', "Fr(2 * half", MAXIMUM),
    ("film_omitted", 1, 'L["hcore"] * film', 'L["hcore"]', MAXIMUM),
    ("trip_cold_leg", 1, "if T + half > HOT_LIMIT", "if T - half > HOT_LIMIT", "no certified trip"),
    ("zero_primary_storage", 4, "released - water - storage", "released - water", "first-law ceiling"),
    ("omit_sensible", 4, 'd["hfg"] + d["cpw"] * P.rise', 'd["hfg"]', "first-law ceiling"),
    ("omit_head_floor", 4, "HOT_LIMIT - half -", "HOT_LIMIT -", "first-law ceiling"),
    ("hard_ceiling_corner", 4, "best = corner(DUAL, idx, 0)", "best = corner(DUAL, idx, 1)",
     "cell ceiling"),
    ("wrong_cell_gain", 3, "Fr(tu, tb) - 1", "Fr(tb, tu) - 1", C0 + "cell gain arithmetic"),
    ("reserve_hot", 1, "HOT_LIMIT - reserve[0]", "HOT_LIMIT - 25", "subcooling limit"),
    ("reserve_clad", 1, 'L["Tclad_max"] - reserve[1]', 'L["Tclad_max"] - 50', "cladding limit"),
    ("reserve_flux", 1, 'L["HF_max"] - reserve[2]', 'L["HF_max"] - Fr(1, 5)', "heat-flux limit"),
    ("reserve_wet", 1, 'said[3] >= L["wet_min"]', 'said[3] >= Fr(1, 10)', "inventory limit"),
)


def faulty_checker(old, new):
    import types
    with open(V.__file__, encoding="ascii") as fh:
        code = fh.read()
    if old == new or code.count(old) != 1:
        raise ValueError("fault injection site changed: " + old)
    w = types.ModuleType("faulty_verifier")
    w.__file__ = V.__file__
    edited = code.replace(old, new)
    exec(compile(edited, w.__file__, "exec"), vars(w))
    return w, hashlib.sha256(edited.encode("ascii")).hexdigest()


def run_fault(spec):
    name, num, old, new, why = spec
    w, tag = faulty_checker(old, new)
    result = tuple(attempt(BLOBS, "cert%d" % num, pin, w) for pin in (True, False))
    return name, tag, result, (why, why)


# A genuine proof alone cannot expose a verifier that silently drops a check.
# Challenge each such verifier with a false proof accepted only after that deletion.
OMISSIONS = (
    ("skip_upper", "node:exact_safe:upper:500:131072",
     'check_upper(pw, pb.d["eta"], grid, up)'),
    ("skip_trip_lower", "node:exact_violation:lower:700:65536",
     'check_lower(pb, eta_flow, grid, lo)'),
    ("skip_index_type", "bool_ceiling_index",
     'need(all(type(i) is int for i in seq(c["index"], 3)), "ceiling cell index type")'),
    ("skip_energy_ratio", "energy_one_tick",
     'need(rat(b["energy_efficiency"]) == dyad(en, False, 20), "energy efficiency")'),
)


def pin_witness(w, cert, blobs):
    body = w.load(blobs[cert], cert, False)
    text = json.dumps(body, sort_keys=True, separators=(",", ":"))
    w.PINNED[cert] = hashlib.sha256(text.encode("ascii")).hexdigest()


def run_omission(spec):
    name, probe, guard = spec
    _, cert, make, _ = next(m for m in MUT if m[0] == probe)
    blobs = make()
    mutant, tag = faulty_checker(guard, "pass")
    reference = fresh("verify_smr_certs")
    for w in (reference, mutant):
        pin_witness(w, cert, blobs)

    def challenge(w, pin):
        try:
            bodies = {k: w.load(raw, k, pin) for k, raw in blobs.items()}
            dict(w.CHECKS)[cert](bodies[cert], bodies, 1)
        except w.Reject as exc:
            return str(exc)
        return None

    results = []
    failure = "false acceptance: " + probe
    for pin in (True, False):
        if challenge(reference, pin) != EXPECTED[probe][1]:
            raise ValueError("reference failed negative control " + probe)
        result = challenge(mutant, pin)
        results.append(failure if result is None else "unexpected rejection: " + result)
    return name, tag, tuple(results), (failure, failure)


def hygiene():
    """Check exact arithmetic syntax, JSON hooks, imports and function independence."""
    bad, seen = [], {}
    forbidden = {"float", "complex", "math", "cmath", "numpy", "decimal", "round", "pow"}
    allowed = {"fractions", "hashlib", "json", "os", "re", "sys", "multiprocessing"}
    files = []
    for root, dirs, names in os.walk(HERE):
        if "__pycache__" in dirs or any(fn.endswith(".pyc") for fn in names):
            bad.append(("bytecode cache",))
        files.extend(os.path.relpath(os.path.join(root, n), HERE) for n in names if n.endswith(".py"))
    if set(files) != set(FILES):
        bad.append(("script set", sorted(files)))
    for f in sorted(files):
        with open(os.path.join(HERE, f), encoding="ascii") as fh:
            code = fh.read()
        if os.sep + "home" + os.sep in code:
            bad.append((f, "absolute home path"))
        tree = ast.parse(code)
        for nd in ast.walk(tree):
            line = getattr(nd, "lineno", 0)
            if isinstance(nd, ast.Constant) and type(nd.value).__name__ in {"float", "complex"}:
                bad.append((f, line, "inexact literal"))
            if isinstance(nd, (ast.Assert, ast.Div)):
                bad.append((f, line, type(nd).__name__))
            if isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Pow):
                exp = ast.unparse(nd.right)
                if exp not in ("k", "k - 1") and not exp.isdecimal():
                    bad.append((f, line, "untrusted exponent"))
            if isinstance(nd, (ast.Name, ast.Attribute)):
                sym = nd.id if isinstance(nd, ast.Name) else nd.attr
                if sym in forbidden or (f.startswith("verify") and
                                        (sym in {"exec", "eval", "__import__", "import_module"} or
                                         (sym == "compile" and isinstance(nd, ast.Name)))):
                    bad.append((f, line, sym))
            if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Attribute) and nd.func.attr == "loads":
                if not {"parse_float", "parse_constant"} <= {k.arg for k in nd.keywords}:
                    bad.append((f, line, "unprotected number parser"))
            if isinstance(nd, (ast.Import, ast.ImportFrom)):
                names = {a.name.split(".")[0] for a in nd.names}
                mods = {nd.module} if isinstance(nd, ast.ImportFrom) else names
                if (forbidden & (mods | names) or getattr(nd, "level", 0)
                        or (f != "mutation_tests.py" and not mods <= allowed)):
                    bad.append((f, line, "import"))
            if isinstance(nd, ast.FunctionDef) and f != "mutation_tests.py":
                key = ast.dump(ast.Module(nd.body, []))
                if seen.setdefault(key, f) != f:
                    bad.append((f, line, "shared body with " + seen[key]))
    return bad


def law_controls():
    """Closed-form checkpoints set independently of both implementations."""
    e = fresh("smr_engine")
    n = 0

    def check(ok, label):
        nonlocal n
        if not ok:
            raise ValueError("control failed: " + label)
        n += 1

    for src, params, sensible, end_feed, points in (
        (e.BASE, V.SINGLE, 35280000, 35280000,
         [(60000, 0, 7), (60720, Fr(1, 50), Fr(703, 100)), (78000, Fr(1, 2), Fr(31, 4)),
          (96000, 1, Fr(17, 2)), (120000, 1, Fr(17, 2))]),
        (e.UPGRADE, V.DUAL, 17640000, 170700000,
         [(6000, 0, 3), (6720, Fr(1, 50), Fr(153, 50)), (12000, Fr(1, 6), Fr(7, 2)),
          (24000, Fr(1, 2), Fr(9, 2)), (30000, Fr(1, 2), Fr(9, 2)),
          (36000, Fr(2, 3), Fr(21, 4)), (48000, 1, Fr(13, 2)), (60000, 1, Fr(13, 2))])):
        p, q = e.num(src), V.Plant(params)
        for heat, temp in ((0, 30), (sensible // 2, 65), (sensible, 100),
                           ((sensible + end_feed) // 2, 100), (end_feed, 100)):
            a, z = e.pool_state(p, heat)
            check(q.pool(heat) == (temp, params["M1"]) == (a, z * p["mu"]), "phase")
        for mass, area, head in points:
            energy = end_feed + (params["M1"] - mass) * 2257
            T, z = e.pool_state(p, energy)
            check(q.pool(energy) == (100, mass) == (T, z * p["mu"]), "boil-off")
            check(q.submerged(mass) == (area, head) == e.wetting(p, z), "wet area and head")
        # Pick m first, then use the two original balances to construct Q.
        for m in (25, 75, 100):
            H = q.full[1]
            rise = Fr(2 * m * m * 400 * 100, 5 * 745 * 981 * H)
            Q = m * Fr(26, 5) * rise
            check(q.flow(H, Q, False) <= m <= q.flow(H, Q, True)
                  and e.flow_cubed(p, H, Q) == m ** 3, "momentum")
            a, b = e.loop_dt(p, H, Q)
            check(a <= rise <= b, "core rise")
            check(q.film(m, False) ** 5 <= Fr(m, 75) ** 4 <= q.film(m, True) ** 5, "film")
    for k in (3, 5, 15):
        for x in (Fr(0), Fr(1, 7), Fr(8 ** k), Fr(8 ** k) - Fr(1, 1 << 60)):
            a, b = e.root_pair(x, k)
            check(a ** k <= x <= b ** k and V.root(x, k, False) ** k <= x <=
                  V.root(x, k, True) ** k, "rational root")
    return n


def trust_controls():
    # Changing an unused tail point preserves the proof and changes its identity.
    body = body_of("cert4")
    body["grid"][-2] -= 1
    alternate = dict(BLOBS, cert4=seal(body))
    if attempt(alternate, "cert4", True) != PIN or attempt(alternate, "cert4", False) is not None:
        raise ValueError("alternate valid proof control")
    # A test-only pin for each false witness checks that matching a pin never
    # exempts a proof from the arithmetic. The distributed pins stay untouched.
    names = ("node:linear", "coarse_flux", "cell_duplicated", "storage_omitted")
    for name in names:
        _, cert, make, _ = next(m for m in MUT if m[0] == name)
        bad = make()
        w = fresh("verify_smr_certs")
        pin_witness(w, cert, bad)
        for pinned in (True, False):
            if attempt(bad, cert, pinned, w) != EXPECTED[name][1]:
                raise ValueError("negative control " + name)
    return len(names)


def main(argv):
    register_forgeries()
    register_tampering()
    names = [m[0] for m in MUT]
    if set(names) != set(EXPECTED) or len(set(names)) != len(names):
        raise ValueError("mutation and expectation sets disagree")
    todo = list(range(len(MUT)))
    faults = list(FAULTS)
    omissions = list(OMISSIONS)
    if argv:
        if len(argv) != 2 or argv[0] != "--shard":
            raise ValueError("usage: mutation_tests.py [--shard i/n]")
        i, n = (int(x) for x in argv[1].split("/"))
        if not 0 <= i < n <= len(todo):
            raise ValueError("invalid shard")
        todo, faults, omissions = todo[i::n], faults[i::n], omissions[i::n]
    bad = hygiene()
    if bad:
        print("HYGIENE", bad)
        return 1
    print("AST and hygiene PASS for %d scripts" % len(FILES))
    for pin in (True, False):
        V.verify_all(BLOBS, pin, WORKERS)
    print("control: genuine set accepted in both modes")
    print("control: %d analytic checks passed" % law_controls())
    negatives = trust_controls()
    print("control: alternate proof and %d false witnesses behaved as required in both modes" % negatives)
    with multiprocessing.get_context("fork").Pool(WORKERS) as pool:
        controls = [(k, v) for k, v in PHYSICS.items() if v[0] != "euler"]
        for name, res in pool.map(accept_control, controls, 1):
            if res != "ok":
                raise ValueError("matching model control " + name + ": " + res)
        print("control: %d altered tubes accepted with matching physics" % len(controls))
        out = pool.map(run, todo, 1)
        verify_faults = pool.map(run_fault, faults, 1)
        verify_faults += pool.map(run_omission, omissions, 1)
    rows = [(name, tag, (p, u), EXPECTED[name]) for name, changed, tag, p, u, _ in out if changed]
    rows += verify_faults
    total = len(todo) + len(faults) + len(omissions)
    if len(rows) != total or len({r[1] for r in rows}) != total or len({r[0] for r in rows}) != total:
        raise ValueError("duplicate or unchanged mutant")
    kills = [0, 0]
    for name, _, got, want in rows:
        for j in (0, 1):
            kills[j] += got[j] == want[j]
        print("%-9s %-44s pinned=%s | unpinned=%s" %
              ("KILLED" if got == want else "FAILED", name, *got))
        if got != want:
            print("EXPECTED", want)
    forged_count = sum(x[-1] for x in out)
    print("certificate edits %d, engine forgeries %d, verifier faults %d" %
          (len(out) - forged_count, forged_count, len(verify_faults)))
    print("mutants %d; pinned kills %d/%d; unpinned kills %d/%d" %
          (total, kills[0], total, kills[1], total))
    ok = kills == [total, total] and (bool(argv) or total >= 150)
    print("RESULT", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
