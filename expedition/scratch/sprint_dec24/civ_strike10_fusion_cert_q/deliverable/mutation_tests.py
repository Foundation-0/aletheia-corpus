"""Replay clean controls and distinct forgeries with and without trusted digests."""
import ast
import copy
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE, LINE, UP = "baseline_basin", "linear_blindness", "recovery_upgrade"
ADV, FAV, NOM = "bracket_adverse", "bracket_favorable", "bracket_nominal"
SCHEMA, MATH, BIND = "SCHEMA_REJECT", "MATH_REJECT", "BINDING_MISMATCH"


def require(ok, why):
    if not ok:
        raise AssertionError(why)


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def audit():
    files = sorted(ROOT.rglob("*.py"))
    require(not list(ROOT.rglob("__pycache__")), "unexpected bytecode directory")
    for path in files:
        tree = ast.parse(path.read_bytes(), filename=path.name)
        for n in ast.walk(tree):
            bad = isinstance(n, ast.Assert)
            if isinstance(n, ast.Constant):
                bad |= type(n.value) not in (int, str, bytes, bool, type(None))
            if isinstance(n, (ast.Name, ast.Attribute)):
                name = n.id if isinstance(n, ast.Name) else n.attr
                bad |= name in {"float", "complex", "exp", "log", "sqrt", "math", "cmath"}
            if isinstance(n, (ast.Import, ast.ImportFrom)):
                names = [a.name.split(".")[0] for a in n.names]
                if isinstance(n, ast.ImportFrom):
                    names.append((n.module or "").split(".")[0])
                bad |= bool(set(names) & {"math", "cmath", "decimal", "numpy", "float"})
                if path.name == "check_fusion_certificate.py":
                    bad |= "fusion_cert_engine" in names
            if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div):
                bad |= isinstance(n.left, ast.Constant) and isinstance(n.right, ast.Constant)
            require(not bad, f"source audit failed in {path.name} at {getattr(n, 'lineno', 0)}")
    print("source audit PASS", len(files), "files")


def encode(node):
    return json.dumps(node, sort_keys=True, separators=(",", ":")).encode("ascii")


def edit(raw, path, value):
    doc = json.loads(raw)
    parent = doc
    keys = [int(k) if k.isdigit() else k for k in path.split(".")]
    for k in keys[:-1]:
        parent = parent[k]
    key = keys[-1]
    if value is None:
        del parent[key]
    else:
        parent[key] = value
    # Recompute the checksum even for a forged statement.
    doc["statement_sha256"] = hashlib.sha256(encode(doc["statement"])).hexdigest()
    require(doc != json.loads(raw), "ineffective edit " + path)
    return encode(doc)


def mutations(clean):
    for kind, changes in {
        BASE: {"version": "1", "scope.model": "sampled", "scope.axis_x_m": "1/10",
               "scope.axis_w_m": "-1/20", "scope.policy": "unlimited",
               "voltage_limit_m_per_s": "3", "wall_clearance_m": "1",
               "uncertainty.growth_per_s.1": "8", "uncertainty.wall_time_s.0": "3/20",
               "uncertainty.coil_time_s": "2", "uncertainty.disturbance_m_per_s": "0",
               "claims.peak_displacement_m": "1/4", "claims.displacement_radius_m": "1/100",
               "claims.residual_level": "1/2", "gain.0": "-257213/1000",
               "basin_shape.0.0": "1", "tolerance": "1/10"},
        LINE: {"plant.growth_per_s": "-8", "plant.wall_time_s": "1/10",
               "plant.disturbance_m_per_s": "1/100", "plant.coil_time_s": "0",
               "voltage_limit_m_per_s": "100", "initial_displacement_m": "1/50",
               "gain.2": "-19769/500", "cost.input_weight": "2", "cost.state_weight.0.0": "0",
               "claims.wall_contact_after_s": "1/2", "claims.wall_contact_by_s": "10",
               "claims.linear_peak_m": "1/10", "claims.linear_energy_decay_per_s": "1",
               "replay.linear_end_s": "1/8", "replay.saturated_steps": "149", "version": None},
        UP: {"baseline_escape_m.adverse": "1/50", "baseline_escape_m.nominal": "1/100",
             "baseline_escape_m.favorable": "1/25", "claims.gain_over_nominal": "1",
             "claims.gain_over_adverse": "-1", "claims.gain_over_favorable": "2/5",
             "claims.handover_by_s": "100", "claims.safe_m": "3/50",
             "claims.peak_displacement_m": "-59/200", "claims.ceiling_fraction": "1",
             "claims.voltage_ceiling_m": "1", "handover_shape.2.2": "2",
             "capture_shape.0.0": "-1", "recovery_gain.0": "-300", "baseline_gain.1": "0",
             "voltage_limit_m_per_s": "2", "replay.entry_end_s": "1/4"},
        ADV: {"plant.disturbance_m_per_s": "-3/400", "claims.safe_m": "33/1250",
              "claims.escape_m": "1/40", "claims.escape_through_m": "1/10",
              "claims.relative_width": "0", "claims.voltage_ceiling_m": "1/5",
              "replay.safe_steps": "1", "replay.tile_end_s.0": "1/32", "plant.growth_per_s": "8"},
        NOM: {"plant.disturbance_m_per_s": "3/400", "claims.escape_m": "1/30"},
        FAV: {"claims.safe_m": "31/625", "plant.wall_time_s": "9/50"},
    }.items():
        for field, value in changes.items():
            yield kind + " " + field, kind, edit(clean[kind], "statement." + field, value), BIND

    for kind, changes in {
        BASE: {"helper_gain.0": "300", "helper_gain.1": "-1",
               "decay_per_s": "100", "drift_per_s": "0"},
        LINE: {"riccati.0.0": "-1", "riccati.1.1": "511", "riccati.2.2": "40",
               "tail_level": "0", "linear_steps": "L7", "saturated_steps": "P7"},
        ADV: {"basin_shape.2.2": "0", "basin.helper_gain.0": "-1",
              "basin.drift_per_s": "1", "safe_cover.1": None,
              "safe_cover.0.from_m": "-1", "safe_cover.0.to_m": "0",
              "safe_cover.0.steps": "P6 P6", "safe_cover.1.steps": "P6 P6 P6 P6 N8 M8",
              "escape_cover.0.from_m": "0", "escape_cover.0.to_m": "1/10",
              "escape_cover.0.steps": "P6", "escape_cover": []},
        NOM: {"safe_cover": [], "escape_cover.0.steps": "N6"},
        FAV: {"basin.decay_per_s": "0", "safe_cover.0.steps": "P20"},
        UP: {"inner.helper_gain.1": "0", "outer.decay_per_s": "1/100",
             "outer.drift_per_s": "1/10", "settle_level": "1/100",
             "entry.step_exponent": "9", "entry.faces.71": None,
             "entry.faces.0.0": "1/100", "entry.faces.1.0": "1/100000",
             "entry.faces.5.2": "-1", "entry.faces.30.1": "1", "entry.faces.71.2": "0"},
    }.items():
        for field, value in changes.items():
            yield kind + " proof " + field, kind, edit(clean[kind], "proof." + field, value), MATH

    for kind, field, old, new in (
        (LINE, "linear_steps", "L7", "L8"), (LINE, "linear_steps", "L7", "P7"),
        (LINE, "saturated_steps", "P7", "N7"), (LINE, "saturated_steps", "M20", "P20"),
        (ADV, "escape_cover", "P6", "N6"), (ADV, "escape_cover", "M20", "P20"),
        (NOM, "escape_cover", "P6", "L6"), (FAV, "escape_cover", "P6", "N6")):
        proof = json.loads(clean[kind])["proof"]
        path = "proof." + field
        if field == "escape_cover":
            path += ".0.steps"
            words = proof[field][0]["steps"]
        else:
            words = proof[field]
        yield kind + " " + field + " " + new, kind, edit(
            clean[kind], path, words.replace(old, new, 1)), MATH

    # Preserve the number of steps while removing most of the elapsed time.
    for field, n in (("escape_cover", 118), ("safe_cover", 3)):
        path = "proof." + field + ".0.steps"
        yield "short " + field, ADV, edit(clean[ADV], path, " ".join(["P20"] * n)), MATH

    for field, value in (("riccati.0.1", "1"), ("riccati.1", []), ("tail_level", None),
                         ("saturated_steps", "M3"), ("saturated_steps", "L21"),
                         ("linear_steps", "L07"), ("linear_steps", "L7  L7"),
                         ("linear_steps", "L7\n"), ("linear_steps", ""),
                         ("linear_steps", " ".join(["L7"] * 401)),
                         ("linear_steps", " ".join(["M7"] * 49)), ("tolerance", "1")):
        yield "schema " + field + " " + str(value)[:12], LINE, edit(
            clean[LINE], "proof." + field, value), SCHEMA

    raw = encode(json.loads(clean[BASE]))
    for token in (b'0', b'-0', b'1.0', b'1e9999', b'NaN', b'Infinity', b'-Infinity',
                  b'true', b'false', b'null', b'"-0"', b'"01"', b'"1/0"', b'"1/01"',
                  b'"2/4"', b'"1/1"', b'"1_1/2"', b'"1/ 2"', b'"+1"', b'" 1"',
                  b'"1e9"', b'"1.5"', b'"\\u0661"', b'"\\ud800"', b'9'*5000,
                  b'"'+b'1'*61+b'"', b'"1/'+b'9'*61+b'"', b'{}', b'[]'):
        yield "bad number " + repr(token[:12]), BASE, raw.replace(b'"1/2"', token, 1), SCHEMA
    for index, forged in enumerate((
            b'{"proof":{},' + raw[1:],
            raw.replace(b'"helper_gain":', b'"helper_\\u0067ain":[],"helper_gain":'),
            raw.replace(b'"kind":', b'"kind":"x","kind":'),
            raw + b"{}", raw[:-1], b"\xff" + raw, b"["*13 + raw + b"]"*13,
            b"[" + b'"x",' * 20001 + b'"x"]', raw + b" " * (1 << 20),
            raw.replace(b'"baseline_basin"', b'[]'),
            raw.replace(b'"statement_sha256":"', b'"statement_sha256":"A'))):
        yield "parser " + str(index), BASE, forged, SCHEMA
    doc = json.loads(raw)
    doc["statement_sha256"] = "0" * 64
    yield "stale checksum", BASE, encode(doc), BIND
    yield "wrong family", ADV, clean[NOM], BIND


def sabotages(clean):
    """Run modified copies, preserving the production directory and checker."""
    source = (ROOT / "fusion_cert_engine.py").read_text(encoding="utf-8")
    for kind, old, new, expected in (
        (BASE, 'LIMIT = Q("3/2")', 'LIMIT = Q("5/2")', BIND),
        (BASE, 'Q("9589/100")', 'Q("-9589/100")', MATH),
        (LINE, 'WITNESS = Q("1/25")', 'WITNESS = Q("41/1000")', BIND),
        (LINE, '"tail_level": level', '"tail_level": Q(0)', MATH),
        (UP, '"settle_level": Q("107/10000")', '"settle_level": Q(1)', MATH)):
        require(source.count(old) == 1, "engine edit no longer applies")
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "fusion_cert_engine.py"
            script.write_text(source.replace(old, new), encoding="utf-8")
            run = subprocess.run([sys.executable, "-I", "-B", str(script), kind],
                                 capture_output=True, env={**os.environ, "CUDA_VISIBLE_DEVICES": ""})
            require(run.returncode == 0 and not run.stderr, "generator failure " + repr(run.stderr))
            raw = (script.parent / "certificates" / (kind + ".json")).read_bytes()
            require(raw != clean[kind], "generator edit produced identical bytes")
            yield "engine " + old, kind, raw, expected


def controls(c, clean):
    for pinned in (True, False):
        reports, statements = {}, {}
        for kind, raw in clean.items():
            verdict, report = c.verify(raw, kind, pinned)
            require(verdict == ("ACCEPT" if pinned else "ACCEPT_UNBOUND"), str(report))
            reports[kind], statements[kind] = report, json.loads(raw)["statement"]
        c.cross_check(reports, statements)
        for kind, field in ((UP, "voltage_limit_m_per_s"), (BASE, "basin_shape"),
                            (UP, "uncertainty"), (LINE, "gain"), (LINE, "initial_displacement_m"),
                            (ADV, "plant"), (NOM, "plant"), (UP, "baseline_escape_m")):
            changed = copy.deepcopy(statements)
            if field == "plant":
                changed[kind][field]["disturbance_m_per_s"] = "1/1000"
            elif field == "baseline_escape_m":
                changed[kind][field]["nominal"] = "1/40"
            else:
                changed[kind][field] = "0"
            try:
                c.cross_check(reports, changed)
            except c.MathReject:
                continue
            raise AssertionError("agreement missed " + kind + " " + field)

    # A broken trusted pin must change only the pinned verdict.
    saved = c.PINS[BASE]
    try:
        c.PINS[BASE] = "0" * 64
        require(c.verify(clean[BASE])[0] == BIND, "pin bypass")
        require(c.verify(clean[BASE], pinned=False)[0] == "ACCEPT_UNBOUND", "pin still active")
    finally:
        c.PINS[BASE] = saved

    # The old favorable target is provably outside the recoverable region.
    engine = load("fusion_cert_engine")
    plant = c.CONTRACT[FAV]["plant"]
    g, w, coil, push = c.numbers(plant, "growth_per_s", "wall_time_s", "coil_time_s",
                                 "disturbance_m_per_s")
    gain, limit, z = c.vector(c.BASE), Q(3, 2), Q(31, 625)
    row = c.unstable_row(g, w, coil)
    edges = (-c.voltage_ceiling(g, w, coil, limit, -push),
             c.voltage_ceiling(g, w, coil, limit, push))
    words = engine.escape(engine.Flow(g, w, push, gain), z, z, row, edges)
    tube = c.Tube(g, w, coil, push, gain, limit)
    state = tube.start(z, z)
    for mode, exponent in c.schedule(words):
        state, _ = tube.step(state, mode, exponent)
    require(state.bounds(row)[1] < edges[0], "negative escape control failed")
    print("clean replay, agreement, pin isolation and negative escape controls PASS")


def main():
    audit()
    c = load("check_fusion_certificate")
    clean = {k: (ROOT / "certificates" / (k + ".json")).read_bytes() for k in c.KINDS}
    controls(c, clean)
    seen, failures = set(), []
    totals = {True: 0, False: 0}
    accepts = crashes = 0
    for group in (mutations(clean), sabotages(clean)):
        for name, kind, raw, expected in group:
            require((kind, raw) not in seen, "duplicate case " + name)
            seen.add((kind, raw))
            for pinned in (True, False):
                try:
                    verdict, report = c.verify(raw, kind, pinned)
                except Exception as exc:
                    verdict, report = "EXEC_ERROR", repr(exc)
                if verdict == expected:
                    totals[pinned] += 1
                else:
                    accepts += int(verdict in ("ACCEPT", "ACCEPT_UNBOUND"))
                    crashes += int(verdict == "EXEC_ERROR")
                    failures.append((name, pinned, expected, report))
    for failure in failures:
        print("FAIL", failure)
    for pinned, killed in totals.items():
        print("pinned" if pinned else "unpinned", f"{killed}/{len(seen)}",
              f"{100 * killed // len(seen)}%")
    print("false accepts", accepts, "crashes", crashes, "wrong verdicts", len(failures))
    require(len(seen) >= 60 and not failures, "mutation suite failed")


if __name__ == "__main__":
    main()
