"""Adversarial mutation suite for the BatteryCert-Q checker.

Statement edits run twice: re-hashed by the attacker with pins active, and
again with every digest check disabled, where only the mathematics can object.
Exit status is 0 only if all mutations die with the expected verdict.
"""
import copy
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKER = HERE / "check_battery_certificate.py"
MATH, SCHEMA, BIND = "MATH_REJECT", "SCHEMA_REJECT", "BINDING_MISMATCH"
MODES = {"isolated": ["-I", "-B"], "optimized": ["-I", "-O", "-B"],
         "warnings_as_errors": ["-I", "-B", "-W", "error"]}
CASES = []      # (name, kind, group, edit, expected verdict of the mathematics)


def load_checker():
    spec = importlib.util.spec_from_file_location("checker_under_test", CHECKER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def original(kind):
    return (HERE / "certificates" / (kind + ".json")).read_bytes()


def dump(doc):
    return json.dumps(doc, sort_keys=True, separators=(",", ":")).encode("ascii")


def rehash(doc):
    body = json.dumps(doc["statement"], sort_keys=True, separators=(",", ":"))
    doc["statement_sha256"] = hashlib.sha256(body.encode("ascii")).hexdigest()


# ---------------------------------------------------------------- builders
def put(path, value):
    """Edit that assigns value (or value(old)) at a path."""
    def edit(doc):
        node = doc
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = value(node[path[-1]]) if callable(value) else value
    return edit


def both(*edits):
    def edit(doc):
        for e in edits:
            e(doc)
    return edit


def times(factor):
    return lambda old: str(Fraction(old) * Fraction(factor))


def shift(delta):
    return lambda old: str(Fraction(old) + Fraction(delta))


def add(kind, group, name, edit, verdict=MATH):
    CASES.append((kind + ": " + name, kind, group, edit, verdict))


def claim(kind, name, key, value, verdict=MATH):
    add(kind, "statement", name, put(("statement", "claims", key), value), verdict)


def scene(kind, name, key, value, verdict=MATH):
    add(kind, "statement", name, put(("statement", "scenario", key), value), verdict)


def cell(kind, name, path, value, verdict=MATH):
    add(kind, "statement", name, put(("statement", "cell") + path, value), verdict)


def proof(kind, name, path, value, verdict=MATH):
    add(kind, "proof", name, put(("proof",) + path, value), verdict)


def raw(name, edit, kind="safe_basin", verdict=SCHEMA):
    CASES.append(("parser: " + name, kind, "raw", edit, verdict))


def swap_text(old, new):
    def edit(data):
        if data.count(old) < 1:
            raise RuntimeError("mutation target missing")
        return data.replace(old, new, 1)
    return edit


def pull(path, face):
    """Move one face of a well-formed interval to its midpoint."""
    def edit(doc):
        node = doc["proof"]
        for key in path:
            node = node[key]
        node[face] = str((Fraction(node[0]) + Fraction(node[1])) / 2)
    return edit


def shrink_enclosure(doc):
    """End the a priori box where the step ends, leaving no room to move."""
    step = doc["proof"]["tube"][40]
    step["enclosure"][0][1] = step["next"][0][0]


def truncate_outage(doc):
    """Forge an earlier runaway time by cutting the tube two seconds short."""
    clock, stop = Fraction(0), Fraction(7443)
    for i, step in enumerate(doc["proof"]["tube"]):
        clock += Fraction(step["h"])
        if clock == stop:
            del doc["proof"]["tube"][i + 1:]
            doc["statement"]["claims"]["runs_away_for_outage_from_s"] = str(stop)
            return
    raise RuntimeError("no tube node at the forged time")


def corridor_without(temperature):
    def edit(doc):
        nodes = doc["proof"]["corridor"]
        kept = [v for v in nodes if v["T"] != temperature]
        if len(kept) != len(nodes) - 1:
            raise RuntimeError("corridor node missing")
        doc["proof"]["corridor"] = kept
    return edit


def swap_items(path, i, j):
    def edit(doc):
        node = doc
        for key in path:
            node = node[key]
        node[i], node[j] = node[j], node[i]
    return edit


def cut(path, piece):
    def edit(doc):
        node = doc
        for key in path:
            node = node[key]
        del node[piece]
    return edit


def build():
    k = "linear_blindness"
    claim(k, "linear peak understated", "linear_peak_below_K", "359")
    claim(k, "linear peak above onset", "linear_peak_below_K", "364")
    claim(k, "onset time too early", "onset_crossed_by_s", "50000")
    claim(k, "runaway time too early", "runaway_crossed_by_s", "90000")
    claim(k, "no-return point off the corridor nodes", "no_return_from_K", "8581/20")
    claim(k, "no-return point claimed at onset", "no_return_from_K", "7263/20")
    claim(k, "escape rate doubled", "escape_rate_at_least_K_per_s", times(2))
    claim(k, "negative escape rate", "escape_rate_at_least_K_per_s", "-1")
    claim(k, "final rate overstated", "rate_at_runaway_at_least_K_per_s", "500")
    scene(k, "degraded cooling raised", "degraded_cooling_W_per_K", "3/10")
    scene(k, "negative cooling", "degraded_cooling_W_per_K", "-1/5")
    scene(k, "abuse heat lowered", "abuse_heat_W", "9")
    scene(k, "abuse heat raised", "abuse_heat_W", "13")
    scene(k, "restored cooling overstated", "restored_cooling_max_W_per_K", "20")
    cell(k, "anode heat halved", ("reactions", 1, "heat_J"), "1015000")
    cell(k, "anode activation energy raised", ("reactions", 1, "activation_J_per_mol"), "140000")
    cell(k, "SEI prefactor scaled", ("reactions", 0, "prefactor_per_s"), times(2))
    cell(k, "gas constant altered", ("gas_constant_J_per_mol_K",), "83/10")
    cell(k, "radiation constant altered", ("stefan_boltzmann_W_per_m2_K4",), "1/20000000")
    cell(k, "heat capacity raised", ("heat_capacity_J_per_K",), "6000")
    add(k, "statement", "cathode reaction dropped", cut(("statement", "cell", "reactions"), 2))
    add(k, "statement", "onset threshold moved",
        put(("statement", "thresholds", "sei_onset_K"), "400"))
    add(k, "statement", "runaway threshold moved",
        put(("statement", "thresholds", "runaway_K"), "450"))
    row = ("statement", "rate_brackets_per_s", 5)
    add(k, "statement", "exp lower bound above the truth", put(row + ("lower",), times("11/10")))
    add(k, "statement", "exp upper bound below the truth", put(row + ("upper",), times("9/10")))
    add(k, "statement", "exp bracket ends swapped",
        lambda d: d["statement"]["rate_brackets_per_s"][5].update(
            lower=d["statement"]["rate_brackets_per_s"][5]["upper"],
            upper=d["statement"]["rate_brackets_per_s"][5]["lower"]))
    add(k, "statement", "exp bracket with the wrong sign",
        both(put(row + ("lower",), times(-2)), put(row + ("upper",), times(-1))))
    T = ("tube", 40)
    add(k, "proof", "upper temperature face pulled in", pull(T + ("next", 0), 1))
    add(k, "proof", "lower temperature face pulled in", pull(T + ("next", 0), 0))
    add(k, "proof", "upper reactant face pulled in", pull(T + ("next", 1), 1))
    add(k, "proof", "lower reactant face pulled in", pull(T + ("next", 2), 0))
    add(k, "proof", "enclosure too small", shrink_enclosure)
    add(k, "proof", "enclosure misses the start", pull(T + ("enclosure", 0), 0))
    proof(k, "step length doubled", T + ("h",), times(2))
    proof(k, "zero step", T + ("h",), "0")
    proof(k, "negative step", T + ("h",), times(-1))
    add(k, "proof", "tube step deleted", cut(("proof", "tube"), 40))
    add(k, "proof", "tube steps swapped", swap_items(("proof", "tube"), 5, 40))
    add(k, "proof", "empty tube", put(("proof", "tube"), []))
    add(k, "proof", "tube cut before the corridor",
        cut(("proof", "tube"), slice(300, None)))
    proof(k, "corridor fraction lowered", ("corridor", 30, "z", 1), times("9/10"))
    add(k, "proof", "corridor stops short", cut(("proof", "corridor"), -1))
    add(k, "proof", "corridor stage node removed", corridor_without("430"))
    add(k, "proof", "corridor order broken", swap_items(("proof", "corridor"), 10, 11))

    k = "safe_basin"
    claim(k, "ceiling above onset", "invariant_ceiling_K", "365")
    claim(k, "onset margin inflated", "onset_margin_K", "15")
    claim(k, "cooling rate overstated", "cooling_rate_at_least_K_per_s", times(3))
    claim(k, "recovery time understated", "recovered_by_s", "3000")
    add(k, "statement", "recovery range overstated", both(
        put(("statement", "claims", "recovery_from_K"), "410"), put(("proof", "tangent_K"), "410")))
    scene(k, "ambient box widened", "ambient_K", ["5763/20", "6663/20"])
    scene(k, "cooling floor lowered", "cooling_W_per_K", ["3", "10"])
    scene(k, "disturbance heat raised", "heat_W", ["0", "400"])
    scene(k, "start box above the ceiling", "initial_K", ["5763/20", "7163/20"])
    scene(k, "inverted interval", "heat_W", ["200", "0"], SCHEMA)
    scene(k, "box collapsed to a point", "heat_W", ["200", "200"])

    k = "outage_bracket"
    add(k, "statement", "safe and runaway verdicts swapped",
        lambda d: d["statement"]["claims"].update(
            recovers_for_outage_up_to_s=d["statement"]["claims"]["runs_away_for_outage_from_s"],
            runs_away_for_outage_from_s=d["statement"]["claims"]["recovers_for_outage_up_to_s"]))
    claim(k, "safe outage time overstated", "recovers_for_outage_up_to_s", "7444")
    add(k, "statement", "safe outage time overstated with a matching peak", both(
        put(("statement", "claims", "recovers_for_outage_up_to_s"), "7444"),
        put(("statement", "claims", "recoverable_peak_below_K"), "430")))
    add(k, "statement", "runaway time understated", truncate_outage)
    claim(k, "runaway time off the tube", "runs_away_for_outage_from_s", "7444")
    claim(k, "peak temperature understated", "recoverable_peak_below_K", "400")
    claim(k, "onset-free time ends inside a step", "stays_below_onset_for_outage_up_to_s",
          "9483/2")
    claim(k, "onset crossing too early", "crosses_onset_for_outage_from_s", "18965/4")
    claim(k, "runaway delay understated", "runaway_delay_at_most_s", "60")
    scene(k, "restored cooling lowered", "cooling_on_W_per_K", "7")
    scene(k, "restored cooling raised", "cooling_on_W_per_K", "9")
    scene(k, "outage cooling raised", "cooling_off_W_per_K", "1/2")
    scene(k, "operating heat lowered", "heat_W", "50")
    proof(k, "corridor entry below the tube", ("corridor", 0, "z", 1), "1/100")

    k = "pack_baseline"
    scene(k, "gap conductance lowered", "gap_conductance_W_per_K", "2")
    scene(k, "cell 1 release lowered", "cell1_release_J", "2400000")
    scene(k, "ambient raised", "ambient_K", "6063/20")
    scene(k, "pack too small", "cells", "3")
    scene(k, "cell count without matching proof", "cells", "5", SCHEMA)
    scene(k, "fractional cell count", "cells", "9/2")
    claim(k, "cell 2 onset too early", "cell2_onset_crossed_by_s", "60")
    claim(k, "cell 2 runaway too early", "cell2_runaway_crossed_by_s", "200")
    add(k, "proof", "neighbour temperature face pulled in", pull(("tube", 20, "next", 2), 1))
    add(k, "proof", "hot cell lower face pulled in", pull(("tube", 20, "next", 0), 0))

    k = "pack_firewall"
    case = ("statement", "claims", "cases")
    add(k, "statement", "design conductance under-estimated by the proof",
        put(case + (0, "conductance_W_per_K"), ["3/20", "1/4"]))
    add(k, "statement", "stress conductance under-estimated by the proof",
        put(case + (1, "conductance_W_per_K"), ["0", "2/5"]))
    add(k, "statement", "baseline gap passed off as a barrier",
        put(case + (1, "conductance_W_per_K"), ["0", "8"]))
    add(k, "statement", "cell 2 ceiling understated", both(
        put(case + (0, "cell_ceilings_K", 0), shift(-5)), put(case + (0, "margin_K"), shift(5))))
    add(k, "statement", "firewall margin inflated", put(case + (0, "margin_K"), "20"))
    add(k, "statement", "ceiling above the firewall limit", both(
        put(case + (1, "cell_ceilings_K", 0), "360"), put(case + (1, "margin_K"), "-37/20")))
    add(k, "statement", "design and stress swapped", swap_items(case, 0, 1))
    scene(k, "cell 1 release raised", "cell1_release_J", ["3000000", "4500000"])
    scene(k, "release box below the reactant inventory", "cell1_release_J", ["3000000", "3100000"])
    scene(k, "cooling floor lowered", "cooling_W_per_K", ["1", "11/5"])
    scene(k, "ambient ceiling raised", "ambient_K", ["5863/20", "6363/20"])
    scene(k, "background heat raised", "heat_W", ["0", "60"])
    scene(k, "initial rise raised", "initial_rise_K", ["0", "40"])
    proof(k, "steady majorant lowered", ("cases", 0, "steady_rise_K", 1), shift(-2))
    proof(k, "impulse start lowered", ("cases", 0, "impulse_nodes_K", 0, 0), times("9/10"))
    proof(k, "impulse node lowered", ("cases", 0, "impulse_nodes_K", 50, 1), shift("-1/100"))
    proof(k, "impulse step doubled", ("cases", 1, "h"), times(2))
    add(k, "proof", "impulse record cut short",
        cut(("proof", "cases", 0, "impulse_nodes_K"), slice(10, None)))
    add(k, "proof", "case proofs swapped", swap_items(("proof", "cases"), 0, 1))

    target = b'"onset_margin_K":"10"'
    for name, token in [
            ("bare decimal", b"1.5"), ("scientific notation", b"1e-3"), ("bare integer", b"10"),
            ("NaN", b"NaN"), ("Infinity", b"Infinity"), ("negative Infinity", b"-Infinity"),
            ("true", b"true"), ("false", b"false"), ("null", b"null"),
            ("underscore digits", b'"1_1/2"'), ("space after slash", b'"1/ 2"'),
            ("huge exponent string", b'"1e999999999"'), ("decimal string", b'"10.0"'),
            ("unreduced fraction", b'"20/2"'), ("explicit plus", b'"+10"'),
            ("leading space", b'" 10"'), ("trailing newline", b'"10\\n"'),
            ("leading zero", b'"010"'), ("negative zero", b'"-0"'), ("zero denominator", b'"1/0"'),
            ("negative denominator", b'"10/-1"'), ("NaN string", b'"nan"'),
            ("infinity string", b'"inf"'), ("non-Latin digit", b'"\\u0661\\u0660"'),
            ("100000-digit integer", b'"' + b"9" * 100000 + b'"'),
            ("nested list for a number", b'["10"]')]:
        raw(name, swap_text(target, b'"onset_margin_K":' + token))
    raw("duplicate claim key", swap_text(target, target + b"," + target))
    raw("duplicate top-level key", swap_text(b'{"proof":', b'{"proof":{"tangent_K":"1"},"proof":'))
    raw("duplicate key inside a reaction", swap_text(b'"heat_J":', b'"heat_J":"1","heat_J":'))
    raw("duplicate key inside a tube step", swap_text(b'"h":', b'"h":"1","h":'), "pack_baseline")
    raw("duplicate key hidden by an escape",
        swap_text(target, target + b',"onset_margin\\u005fK":"10"'))
    raw("unknown member", swap_text(target, target + b',"note":"x"'))
    raw("member removed", swap_text(target + b",", b""))
    raw("digest removed", lambda d: d.replace(b'"statement_sha256"', b'"digest"'))
    raw("deep nesting", lambda d: b"[" * 200000 + b"]" * 200000)
    raw("empty file", lambda d: b"")
    raw("truncated file", lambda d: d[: len(d) // 2])
    raw("byte order mark", lambda d: b"\xef\xbb\xbf" + d)
    raw("non-ASCII byte", swap_text(b'"sei"', b'"s\xc3\xa9i"'))
    raw("oversized file", lambda d: d + b" " * (4 * 2**20))
    raw("trailing second document", lambda d: d + d)


build()


def make(case):
    _, kind, group, edit, _ = case
    data = original(kind)
    if group == "raw":
        return edit(data)
    doc = json.loads(data)
    before = copy.deepcopy(doc)
    edit(doc)
    if doc == before:
        raise RuntimeError("mutation had no effect")
    if group == "statement":
        rehash(doc)
    return dump(doc)


def run_case(index):
    """Verdicts with pins active and with all digest checks disabled."""
    module = load_checker()
    case = CASES[index]
    data = make(case)
    pinned = module.guarded(lambda: module.verify_bytes(data, True, case[1]))[0]
    if case[2] == "proof":
        return pinned, pinned     # statement untouched, so the pins do not intervene
    return pinned, module.guarded(lambda: module.verify_bytes(data, False, case[1]))[0]


# ---------------------------------------- binding, pairing, broken checkers
def special(name):
    module = load_checker()
    basin = original("safe_basin")
    if name == "zeroed digest":
        doc = json.loads(basin)
        doc["statement_sha256"] = "0" * 64
        return module.guarded(lambda: module.verify_bytes(dump(doc)))[0], BIND
    if name == "certificate filed under another kind":
        return module.guarded(
            lambda: module.verify_bytes(basin, True, "outage_bracket"))[0], BIND
    if name == "true but weaker claim, re-hashed":
        doc = json.loads(basin)
        doc["statement"]["claims"]["recovered_by_s"] = "6000"
        rehash(doc)
        return module.guarded(lambda: module.verify_bytes(dump(doc)))[0], BIND
    if name.startswith("paired:"):
        found = {k: json.loads(original(k))["statement"] for k in module.KINDS}
        if name.endswith("conductance"):
            found["pack_baseline"]["scenario"]["gap_conductance_W_per_K"] = "1/10"
        else:
            found["pack_baseline"]["scenario"]["cooling_W_per_K"] = "1"
        return module.guarded(lambda: module.paired_comparison(found))[0], MATH
    # Sabotaged checkers must refuse even a genuine certificate.
    if name == "sabotage: exp bounds exchanged":
        good = module.growth
        module.growth = lambda u, above: good(u, not above)
    elif name == "sabotage: remainder sign flipped":
        module.TAIL_UNITS = -module.TAIL_UNITS
    elif name == "sabotage: series cut to three terms":
        module.TERMS = 3
    return module.guarded(lambda: module.verify_bytes(basin))[0], MATH


SPECIAL = ["zeroed digest", "certificate filed under another kind",
           "true but weaker claim, re-hashed", "paired: baseline conductance",
           "paired: baseline cooling", "sabotage: exp bounds exchanged",
           "sabotage: remainder sign flipped", "sabotage: series cut to three terms"]


def command(flags, *args):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    done = subprocess.run([sys.executable, *flags, str(CHECKER), *args], env=env,
                          capture_output=True, timeout=120, check=False)
    return done.returncode, done.stdout, done.stderr


def controls(pool):
    """Genuine set in three interpreter modes, plus every exit code by CLI."""
    problems = []
    runs = {m: pool.submit(command, f, "--all", "--json") for m, f in MODES.items()}
    with tempfile.TemporaryDirectory() as folder:
        by_name = {c[0]: c for c in CASES}
        samples = {
            "inequality.json": (make(by_name["safe_basin: onset margin inflated"]), ["--unbound"], 1),
            "schema.json": (make(by_name["parser: bare decimal"]), [], 2),
            "binding.json": (make(by_name["safe_basin: onset margin inflated"]), [], 3),
            "genuine.json": (original("safe_basin"), ["--unbound"], 5),
        }
        jobs = {}
        for name, (data, flags, code) in samples.items():
            path = Path(folder) / name
            path.write_bytes(data)
            jobs[name] = (pool.submit(command, ["-I", "-B"], str(path), *flags), code)
        jobs["missing file"] = (pool.submit(command, ["-I", "-B"], str(Path(folder) / "none")), 4)
        for name, (job, code) in jobs.items():
            got, _, err = job.result()
            if got != code or err:
                problems.append("exit code for %s was %d, expected %d" % (name, got, code))
    outputs = {m: r.result() for m, r in runs.items()}
    digests = {m: hashlib.sha256(o[1]).hexdigest() for m, o in outputs.items()}
    if any(o[0] != 0 or o[2] for o in outputs.values()):
        problems.append("a genuine certificate was rejected")
    if len(set(digests.values())) != 1:
        problems.append("interpreter modes disagree")
    return problems, digests


def main():
    workers = max(1, min(8, (os.cpu_count() or 2) // 2))
    names = [c[0] for c in CASES] + ["binding: " + s if ":" not in s else s for s in SPECIAL]
    if len(set(names)) != len(names):
        raise RuntimeError("mutation names must be distinct")
    killed = accepted = crashed = wrong = runs = 0
    with ProcessPoolExecutor(workers) as pool, ThreadPoolExecutor(3) as shells:
        control = shells.submit(controls, ThreadPoolExecutor(3))
        futures = [pool.submit(run_case, i) for i in range(len(CASES))]
        extra = [pool.submit(special, s) for s in SPECIAL]
        rows = []
        for case, future in zip(CASES, futures):
            pinned, free = future.result()
            allowed = (case[4],)
            # With pins active the digest may object before the rational parser does.
            first = {"statement": (BIND,), "proof": allowed, "raw": (SCHEMA, BIND)}[case[2]]
            runs += 1 if case[2] == "proof" else 2
            rows.append((case[0], [pinned, free], pinned in first and free in allowed))
        for name, future in zip(names[len(CASES):], extra):
            got, want = future.result()
            runs += 1
            rows.append((name, [got], got == want))
        problems, digests = control.result()
    for name, verdicts, good in rows:
        killed += good
        accepted += any(v.startswith("ACCEPT") for v in verdicts)
        crashed += "EXEC_ERROR" in verdicts
        wrong += not good
        print("%-6s %-62s %s" % ("killed" if good else "FAILED", name, "/".join(
            dict.fromkeys(verdicts))))
    for problem in problems:
        print("CONTROL PROBLEM", problem)
    print("mutations %d, checker runs %d, killed %d, false accepts %d, crashes %d, "
          "unexpected verdicts %d" % (len(rows), runs, killed, accepted, crashed, wrong))
    for mode, digest in digests.items():
        print("%-20s %s" % (mode, digest))
    passed = not problems and killed == len(rows) and not accepted and not crashed
    print("PASS" if passed else "FAIL")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
