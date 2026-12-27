#!/usr/bin/env python3
"""Exercise real envelopes and proof obligations, including independent source faults."""
import hashlib
import importlib.util
import json
import multiprocessing
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

REPLAY = "--replay" in sys.argv
ROOT = Path(__file__).resolve().parent


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def module(name, edit=None):
    path = ROOT / (name + ".py")
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    if edit is None:
        spec.loader.exec_module(obj)
    else:
        text = path.read_text(encoding="utf8")
        old, new = edit
        require(text.count(old) == 1, "stale source mutation " + old)
        exec(compile(text.replace(old, new), str(path), "exec"), vars(obj))
    return obj


V = module("verify_geo_certs")
BLOBS = V.read_blobs(ROOT / "certs")
CLEAN = {name: V.unseal(name, blob, True) for name, blob in BLOBS.items()}


def cases():
    # A path is a sequence of dictionary keys and list indices.
    for n in range(1, 5):
        yield n, ("kind",), "forged"
        yield n, ("horizon_days",), 3649
        for field in (("c", "eta", "w", "kt", "c0", "margin", "Tcut", "pfrac") if n == 1 else ("Tcut",)):
            yield n, ("plant", field), "0"
        yield n, ("plant", "T0"), "380/2"
    for field in ("mu", "kappa", "k", "recharge"):
        yield 1, (field,), "2"
    for j, z in enumerate((1, "46", "1", "61")):
        yield 1, ("schedule", 0, j), z
    for field, val in CLEAN["cert1"]["claims"].items():
        if isinstance(val, str):
            yield 1, ("claims", field), str(Q(val) + Q(1, 4096))
        elif isinstance(val, list):
            for j in range(2):
                yield 1, ("claims", field, j), "0"
    for key, val in CLEAN["cert1"]["claims"]["coupled_run"].items():
        if isinstance(val, str):
            yield 1, ("claims", "coupled_run", key), str(Q(val)-1)
        else:
            for j in (0, 1):
                yield 1, ("claims", "coupled_run", key, j), str(Q(val[j])+1)
    for branch in ("coupled", "frozen_viscosity"):
        yield 1, (branch, "grid", -1), 0
        yield 1, (branch, "grid", 2), True
        for side in ("U", "L"):
            for j in range(6):
                path = (branch, side, j, 91)
                # Expand one boundary at an interior node. The next step
                # must still close against the larger incoming set.
                a = CLEAN["cert1"][branch][side][j][91]
                yield 1, path, a + (V.Z if side == "U" else -V.Z)
        for j in range(4):
            yield 1, (branch, "jump", j, 0), 1 if j < 2 else -1
    yield 2, ("kappa",), "0"
    yield 2, ("cliffs",), []
    for i, c in enumerate(CLEAN["cert2"]["cliffs"]):
        pre = ("cliffs", i)
        yield 2, pre+("relative_width",), "1/257"
        yield 2, pre+("parameter",), "x"
        yield 2, pre+("safe", "cfs_max"), "0"
        yield 2, pre+("breach", "breach_by_day"), "1"
        for tag in ("safe", "breach"):
            for par in (c["parameter"],):
                yield 2, pre+(tag, par), "0"
            for side, j in (("L", 2), ("U", 5)):
                yield 2, pre+(tag, "tube", side, j, 45), V.Z * (10 if j == 2 else 150)
    cells = CLEAN["cert3"]["cells"]
    yield 3, ("cells",), "omit"
    yield 3, ("cells",), "duplicate"
    yield 3, ("cells",), "swap"
    for name in ("k", "mu", "x", "kap"):
        yield 3, ("box", name, 0), "0"
        if name != "kap":
            yield 3, ("splits", name), 1
    for name in ("k", "recharge"):
        for j in (0, 1):
            for sign in (-1, 1):
                yield 3, ("cells", 14, name, j), str(Q(cells[14][name][j])+Q(sign, 10000))
    for tag in ("baseline", "active", "balanced"):
        yield 3, ("schedules", tag, -1, 1), "1"
        yield 3, ("schedules", tag, 0, 2), "2"
        yield 3, ("schedules", tag, -1, 3), "69"
        for j in (0, 3):
            yield 3, ("cells", j*7, tag, "claims", "cfs_max_by_mu", j), "-1/2"
        for field in ("net_MWh_e", "heat_MWh", "pump_MWh"):
            yield 3, ("cells", 13, tag, "claims", field, 0), "1000000"
        yield 3, ("cells", 31, tag, "claims", "T_prod_min"), "190"
        yield 3, ("cells", 22, tag, "claims", "p_inj_max"), "1"
        yield 3, ("cells", 17, tag, "tube", "grid", 11), 1
    for name in CLEAN["cert3"]["summary"]:
        yield 3, ("summary", name), "1"
    for name in ("gain_MWh_e_min", "gain_fraction_min", "balanced_gain_MWh_e_min",
                 "balanced_gain_fraction_min", "balanced_p_res_max"):
        yield 3, ("cells", 25, name), "99999"
    for name in V.CORNER:
        yield 3, ("corner_runs", name, "claims", "cfs_max"), "-100"
    yield 4, ("multiplier_order", 2), "pf"
    yield 4, ("points",), []
    yield 4, ("uniform_ceiling_MWh_e",), "1"
    yield 4, ("uniform_fraction_min", "balanced"), "1"
    yield 4, ("points", 2, "y", 1, 2), -1
    for tag in ("balanced", "active"):
        yield 3, ("cells", 9, tag, "claims", "net_MW_e_min"), "100"
    for name in ("robust", "balanced"):
        yield 4, ("guarantee_fraction_min", name), "1"
    for i, p in enumerate(CLEAN["cert4"]["points"]):
        pre = ("points", i)
        for key in (("mu", "kappa", "k", "recharge", "budget_ceiling_MWh_e",
                     "max_rock_cooling_K", "ceiling_MWh_e") if i == 0 else ("ceiling_MWh_e", "kappa")):
            yield 4, pre+(key,), "0"
        for key in list(p["budget_MWh_th"])[i::3]:
            yield 4, pre+("budget_MWh_th", key), "0"
        yield 4, pre+("knots", 4), 1095
        yield 4, pre+("y", 2, 0), True
        yield 4, pre+("nu", 1), -1
        yield 4, pre+("nu", 0), 1 << 46
        # Keep the trapezoid and overall ceiling unchanged.
        yield 4, pre+("theta",), "transfer"
        for j in range(i, 8, 3):
            yield 4, pre+("y", 1, j), 1 << 35
        for tag in (("tuned", "robust", "balanced")[i],):
            yield 4, pre+("runs", tag, "claims", "pump_MWh", 1), "1"
            yield 4, pre+("runs", tag, "efficiency_min"), "1"
            yield 4, pre+("runs", tag, "schedule", 0, 2), "0"


def substitute(parent, path, value):
    if not path:
        if value == "omit":
            return parent[:12]+parent[13:]
        if value == "duplicate":
            return parent[:12]+[parent[11]]+parent[13:]
        if value == "swap":
            return parent[:1]+[parent[2], parent[1]]+parent[3:]
        if value == "transfer":
            return [str(Q(parent[0])-1), str(Q(parent[1])+1)] + parent[2:]
        return value
    out = parent.copy()
    out[path[0]] = substitute(out[path[0]], path[1:], value)
    return out


def sign(body):
    raw = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("ascii")
    return b'{"body":'+raw+b',"sha256":"'+hashlib.sha256(raw).hexdigest().encode("ascii")+b'"}\n'


def focused(v, name, body, path):
    # Reorder only. A surviving forgery must pass the entire plan.
    jobs = v.plan(name, body, {**CLEAN, name: body})
    if path[:1] == ("cells",):
        jobs.insert(0, jobs.pop(1+path[1]))
    if path[:1] == ("cliffs",):
        jobs.insert(0, jobs.pop(1+path[1]))
    if path[0] in ("corner_runs", "points"):
        def score(job):
            unit, args = job
            if path[0] == "corner_runs":
                return not (unit == "unit_corner" and args[0] == path[1])
            if unit == "unit_common" or args[0] != list(v.POINT)[path[1]]:
                return True
            if path[2] == "runs":
                return not (unit == "unit_point_run" and args[1] == path[3])
            return unit != "unit_theta"
        jobs.sort(key=score)
    for job in jobs:
        reason = v.run_job(job)
        if reason:
            require("malformed (" not in reason, "incidental exception: " + reason)
            raise v.Reject(reason)


def challenge(name, blob, path, category):
    for pinned in (True, False):
        sealed = False
        try:
            body = V.unseal(name, blob, pinned)
            sealed = True
            focused(V, name, body, path)
        except V.Reject as why:
            if category == "wire":
                require(not sealed, "parser accepted corrupt input")
            else:
                require(sealed != pinned, "wrong rejection layer " + str((name, path, why)))
            continue
        raise RuntimeError("survived " + str((name, path, pinned)))
    fingerprint = hashlib.sha256(blob).hexdigest() if category == "wire" else json.loads(blob)["sha256"]
    return category, name, fingerprint


def mutate(case):
    i, path, value = case
    name = "cert%d" % i
    body = substitute(CLEAN[name], path, value)
    if REPLAY:
        return challenge(name, sign(body), path, "body")
    # Already decoded in memory. Exercise the very same authentication and
    # semantic entry points as unseal + plan, with an independently made hash.
    raw = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("ascii")
    digest = hashlib.sha256(raw).hexdigest()
    require(digest != V.PINS[name], "unchanged mutant")
    try:
        V.authenticate(name, body, digest, True)
    except V.Reject as reason:
        require(str(reason) == "pinned digest", "bad pin rejection")
    else:
        raise RuntimeError("mutant passed pin")
    V.authenticate(name, body, digest, False)
    try:
        focused(V, name, body, path)
    except V.Reject:
        return "body", name, digest
    raise RuntimeError("survived re-signing " + str(case))


def wire():
    for name, blob in BLOBS.items():
        for corrupt in (blob[:-67]+b"0"*64+b'"}\n', blob[:-1], b" "+blob,
                        blob.replace(b'"body":', b'"body":null,"body":', 1),
                        blob.replace(b'3650,', b'3650.0,', 1), blob[:-25]):
            yield challenge(name, corrupt, (), "wire")


# Re-run the generator with altered equations. Keep the original plant echo.
ENGINE = (
    ("    a = PLANT[\"kt\"] + MU0 * KAP0", "    a = PLANT[\"kt\"]"),
    ("            if frozen:\n                gp,", "            if True:\n                gp,"),
    ("    T = Fr(T)", "    T = PLANT['T0']"),
    ('    c, eta, w = pl["c"], pl["eta"], pl["w"]', '    c, eta, w = pl["c"], pl["eta"], Fr(0)'),
    ('- mu * pl["sig0"]', '- mu * (pl["sig0"] + Fr(1, 10))'),
    ('    c, eta, w = pl["c"], pl["eta"], pl["w"]', '    c, eta, w = pl["c"], Fr(13, 100), pl["w"]'),
)


def sabotage(edit):
    e = module("geo_engine", edit)
    b = e.cert1()
    b.update(plant=CLEAN["cert1"]["plant"], horizon_days=V.END)
    return challenge("cert1", sign(b), ("claims",), "engine")


# A damaged verifier must fail known-good proofs under either digest mode.
FAULTS = (
    ("SIG0 - p - kap * drop", "SIG0 - p"),
    ("TAU0 + KTAU * drop", "TAU0"),
    ("COH + mu * (SIG0", "COH + 1 + mu * (SIG0"),
    ("    if frozen:\n            gr", "    if True:\n            gr"),
    ("gf * (r - f) - glf * f", "gf * (r - f)"),
    ("hx * (tr - tp),", "0 * (tr - tp),"),
    ("ETA * heat[0] - pump[1]", "ETA * heat[0]"),
    (" - self.nu * self.mu", " + self.nu * self.mu"),
)


def verifier_fault(edit):
    bad = module("verify_geo_certs", edit)
    name = "cert4" if "self.nu" in edit[0] else "cert1"
    for pinned in (True, False):
        b = bad.unseal(name, BLOBS[name], pinned)
        job = bad.plan(name, b, CLEAN)[1]
        reason = bad.run_job(job)
        require(reason is not None and "malformed (" not in reason, "undetected verifier fault " + str(edit))
    return "verifier", name, hashlib.sha256(repr(edit).encode("ascii")).digest()


def permissive_fault(edit):
    # A re-pinned fixture deliberately gets past the digest gate in both
    # readers. A check deleted in the bad reader must reverse the decision.
    bad = module("verify_geo_certs", edit)
    good = module("verify_geo_certs")
    forged = substitute(CLEAN["cert1"], ("claims", "screen_cfs_max"), "-10")
    blob = sign(forged)
    for reader in (bad, good):
        reader.PINS["cert1"] = json.loads(blob)["sha256"]
    for pinned in (True, False):
        for reader in (bad, good):
            b = reader.unseal("cert1", blob, pinned)
            job = reader.plan("cert1", b, CLEAN)[1]
            result = reader.run_job(job)
            expected = None if reader is bad else "unit_cert1: screen margin"
            require(result == expected, "false acceptance control failed")
    return "verifier", "cert1", hashlib.sha256(repr(edit).encode("ascii")).digest()


def main():
    # Positive controls use precisely the jobs exercised by the faulty readers.
    for name in ("cert1", "cert4"):
        require(V.run_job(V.plan(name, CLEAN[name], CLEAN)[1]) is None, "bad control")
    tests = list(cases())
    with multiprocessing.get_context("fork").Pool(V.WORKERS) as pool:
        a = pool.map_async(sabotage, ENGINE, 1)
        b = pool.map_async(verifier_fault, FAULTS, 1)
        c = pool.map_async(mutate, tests, 1)
        deleted = ('same_up(c["screen_cfs_max"], screen, "screen margin")', 'pass')
        extra = pool.apply_async(permissive_fault, (deleted,))
        results = list(wire()) + [extra.get()] + a.get() + b.get() + c.get()
    n = len(results)
    require(len({r[2] for r in results}) == n and len(tests) >= 180, "duplicate or missing cases")
    groups = Counter(k for k, _, _ in results)
    counts = Counter(name for kind, name, _ in results if kind == "body")
    print("body", *(name+"="+str(counts[name]) for name in V.NAMES))
    print(*(k+"="+str(groups[k]) for k in sorted(groups)))
    print("pinned %d/%d unpinned %d/%d" % (n, n, n, n))


if __name__ == "__main__":
    main()
