"""In-memory negative controls. No mutation is killed by a file hash alone."""

from collections import Counter
from copy import deepcopy
from audit import check_seal, audit_meta, span, train, numeric, residual, same, e1row
from audit_graph import check_logits, fuzzrow, modelinfo, prediction
from certificates import oracle, contrast
from fixtures import fuzz, TASKS
from protocol import need, digest


def run(p, meta, post, powers, num, one, two, three, csv1, verdict):
    ids = []
    survived = []
    counts = Counter()

    def kill(name, fn, *args):
        need(name not in ids, "mutation collision")
        ids.append(name)
        try:
            fn(*args)
        except (ValueError, KeyError, IndexError, TypeError, OverflowError):
            counts[name.partition("/")[0]] += 1
        else:
            survived.append(name)

    kill("seal/content", check_seal, "a" * 64)
    for idx, row in enumerate(num):
        c = deepcopy(row)
        k = idx % 4
        c["got"][k][0][-1] += 1.0
        kill(f"numeric/{idx}/triton", numeric, c, row["t"], row["d"])
        c = deepcopy(row)
        c["ref"][(k + 1) % 4][2][-1] -= 0.05
        kill(f"numeric/{idx}/dense", numeric, c, row["t"], row["d"])
    for phase, r in meta.items():
        name = r["attempt"]
        for field, val in [
            ("cleanup_bytes", 8),
            ("peak_rss", 4 * 2**30),
            ("tf32", True),
            ("begin", 0),
            ("peak_nvml", 7 * 2**30),
            ("guard", False),
        ]:
            kill(
                f"resources/{phase}/{field}",
                audit_meta,
                {**r, field: val},
                name,
                post[phase],
                p,
            )
        kill(f"resources/{phase}/post", audit_meta, r, name, post[phase][:2] + [51], p)
        power = powers[phase]
        meters = power["meters"]
        if not meters:
            continue
        for key in ("s", "samples", "j"):
            c = deepcopy(next(iter(meters.values())))
            c[key] = 19 if key == "samples" else c[key] * 1.05
            kill(f"power/{phase}/{key}", span, c, power["trace"], 6.5 * 2**30)
        c = deepcopy(next(iter(meters.values())))
        c["end"][0] = c["start"][0] + 200000000
        kill(f"power/{phase}/duration", span, c, power["trace"], 6.5 * 2**30)
        c = deepcopy(next(iter(meters.values())))
        c["start"][1] = 0
        kill(f"power/{phase}/watts", span, c, power["trace"], 6.5 * 2**30)
    for i, r in enumerate(one):
        if i % 4 == 0:
            kill(
                f"E1/{i}/pair",
                train,
                {**r, "data": "0" * 64},
                r["data"],
                r["seed"],
                r["arm"],
                r["initial"],
                1,
            )
        if i % 4 == 1:
            c = dict(csv1[i], test="0.0")
            kill(f"E1/{i}/csv", e1row, r, r["t"], powers["E1"]["meters"], c)
        if i % 4 == 2:
            kill(
                f"E1/{i}/decode",
                e1row,
                {**r, "decoded": [256] * 16},
                r["t"],
                powers["E1"]["meters"],
                csv1[i],
            )
        if i % 4 == 3:
            kill(
                f"E1/{i}/params",
                train,
                {**r, "params": 463104},
                r["data"],
                r["seed"],
                r["arm"],
                r["initial"],
                1,
            )
    for i, r in enumerate(two):
        for field in ("forward", "adjoint"):
            c = deepcopy(r)
            c["train"][field][-1] = [1, 0.001]
            kill(f"E2/{i}/{field}", residual, c)
        c = deepcopy(r)
        c["eval"]["forward"].pop()
        kill(f"E2/{i}/count", residual, c)
    for i, (fixture, row) in enumerate(zip(fuzz(), three["fuzz"])):
        if i >= 16:
            break
        c = deepcopy(row)
        c["typed"] = not c["typed"]
        kill("fuzz/" + row["kind"], fuzzrow, c, fixture)
    for tag, batches in three["text"].items():
        for j, r in enumerate(batches):
            key, value = [
                ("base", "0" * 64),
                ("elements", 0),
                ("mismatch", 1),
                ("finite", False),
            ][j % 4]
            kill(f"logits/{tag}/{j}", check_logits, {**r, key: value})
    for task in TASKS:
        rows = [row for row in three["rows"] if row["task"] == task]
        for i in range(0, 280, 56):
            for side in [0, 1]:
                row = rows[i + side]
                w = deepcopy(row["witness"])
                key = next(
                    k
                    for k in ("products", "cut", "potentials", "topo", "path", "cycle")
                    if k in w
                )
                w[key][0] = 0 if key != "products" else "0000"
                kill(f"witness/{task}/{i}/{side}", oracle, row["raw"].encode(), w)
            kill(f"contrast/{task}/{i}", contrast, rows[i], rows[i])
        b = rows[0]["base"]
        kill(f"parser/{task}", prediction, {**b, "pred": "99999999"}, task)
    for key, val in [
        ("tied", False),
        ("params", 0),
        ("sha", "b" * 64),
        ("dtype", "float16"),
    ]:
        kill(f"model/{key}", modelinfo, {**three["model"], key: val}, p)
    for phase, section in verdict.items():
        if phase == "seal":
            continue
        for k, v in section.items():
            if type(v) == str:
                c = deepcopy(section)
                c[k] = "FALSIFIED" if v == "PASS" else "PASS"
                kill(f"gate/{phase}/{k}", same, c, section)
    need(not survived and len(ids) >= 80, ("survived", survived))
    return dict(
        killed=sum(counts.values()),
        survived=len(survived),
        total=len(ids),
        families=dict(counts),
        id_sha=digest(ids),
    )
