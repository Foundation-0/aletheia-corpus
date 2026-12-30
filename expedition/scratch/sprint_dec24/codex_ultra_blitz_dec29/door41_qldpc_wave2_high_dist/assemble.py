"""Bind a code-tier submission to the two Stim witnesses and replayable code certificates."""

from pathlib import Path
import itertools, json, math, sys, shutil
import stim

sys.path.insert(0, "official/verify")
from check_codes_format import canonical


def need(x):
    if not x:
        raise ValueError("invalid candidate or evidence")


def witness(c, support):
    # The last n records are the n final data readouts. Flip the indicated logical.
    from collections import defaultdict

    nobs = c.num_detectors
    columns = []
    for inst in c.detector_error_model(flatten_loops=True, decompose_errors=False):
        if inst.type != "error":
            continue
        v = 0
        for target in inst.targets_copy():
            v ^= 1 << (target.val + (nobs if target.is_logical_observable_id() else 0))
        columns.append(v)
    used = j = 0
    masks = defaultdict(int)
    for inst in c:
        if inst.name in ("M", "MX"):
            used += len(inst.targets_copy())
        elif inst.name in ("DETECTOR", "OBSERVABLE_INCLUDE"):
            if inst.name == "DETECTOR":
                p = j
                j += 1
            else:
                p = nobs + int(inst.gate_args_copy()[0])
            for t in inst.targets_copy():
                masks[used + t.value] ^= 1 << p
    ids = sorted(columns.index(masks[used - n + q]) for q in support)
    y = 0
    for k in ids:
        y ^= columns[k]
    need(y and y & ((1 << nobs) - 1) == 0 and len(set(ids)) == d)
    return ids


for slug in sys.argv[1:]:
    sub = Path(".runs") / slug
    r = Path("receipts") / slug
    submit = json.loads((r / "submit.json").read_text())
    need(
        submit["ok"]
        and submit["novelty"]
        == dict(board_advancing=True, dominated_by=[], ties=[], side_by_side=[])
    )
    a = json.loads(Path("designs", slug + ".json").read_text())
    p = sub / "codes" / (slug + ".json")
    doc = json.loads(p.read_text())
    n, k, d = map(int, slug.split("-")[:3])
    pts = a["coordinates"]
    rows = a["X"] + a["Z"]
    flags = a["flags"]
    depth = len(a["schedule"])
    need(
        doc["locality"]["coordinates"] == pts
        and all(doc["checks"][s] == a[s] for s in "XZ")
    )
    doc["locality"]["interaction_radius"] = max(
        math.dist(pts[i], pts[j])
        for row in rows
        for i, j in itertools.combinations(row, 2)
    )
    if slug.endswith("-b"):
        doc["provenance"]["novelty"] = "known_parameters"
    doc["provenance"]["notes"] = (
        ("Three" if len(a['edges'])==3 else "Two")+f" planar wiring graphs. Each check has {flags} private flag"
        + ("s." if flags > 1 else ".")
    )
    doc["circuit"] = dict(
        d_circ={},
        rounds=d,
        stim_version=stim.__version__,
        notes=f"Both memories use {depth} CNOT slots per round. Witnesses flip data readouts in the last tick.",
    )
    dest = sub / "circuits" / slug
    dest.mkdir(exist_ok=True)
    for side, other in ("XZ", "ZX"):
        need(doc["distance"][other]["value"] == d)
        f = f"memory_{side.lower()}.stim"
        shutil.copyfile(Path("inputs", slug, f), dest / f)
        c = stim.Circuit.from_file(dest / f)
        doc["circuit"]["d_circ"][side] = dict(
            value=d,
            confidence="upper_bound",
            witness=witness(c, doc["distance"][other]["witness"]),
        )
    p.write_text(canonical(doc))
    cert = json.loads((r / "cert.json").read_text())
    need(
        cert["d_exact"]
        and cert["verification"]["level"] == "proof_log"
        and cert["d"] == d
    )
    for side in "XZ":
        need(cert["sides"][side].pop("proof")["verified"])
    (sub / "certs" / (slug + ".json")).write_text(
        json.dumps(cert, indent=2, sort_keys=True) + "\n"
    )
    route = dict(
        edges=a["edges"],
        schedule=a["schedule"],
        flags=flags,
        flag_schedule=a["flag_schedule"],
        row_weights=list(map(len, rows)),
        column_weights=[
            [sum(i in row for row in a[s]) for i in range(n)] for s in "XZ"
        ],
    )
    Path("routing", slug + ".json").write_text(json.dumps(route, indent=1) + "\n")
    print(slug, doc["circuit"])
