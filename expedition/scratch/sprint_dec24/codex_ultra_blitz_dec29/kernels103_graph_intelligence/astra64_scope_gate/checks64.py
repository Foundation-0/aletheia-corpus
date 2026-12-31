"""Independent invariants for the CPU verifier and fault injection tests."""

import ast, math, re
from design64 import *


def provenance(t, v):
    length, (x, rs, y, priority), zz = v
    words = set(re.findall("[A-Za-z]+", t))
    need((not x or x in words) and (not y or y in words), "operand provenance")
    need(
        0 < length <= 256 and math.isfinite(priority) and priority >= 0, "clause range"
    )
    need(
        (not x and not y and not rs)
        or (x and (len(rs) == 1 if y else 1 <= len(rs) <= 4)),
        "candidate structure",
    )
    need(all(r in range(3) for r in rs), "schema")
    need(
        set(zz) == set("01234")
        and all(
            len(vv) == 3 and all(len(x) == 4 and all(map(math.isfinite, x)) for x in vv)
            for vv in zz.values()
        ),
        "score shape",
    )
    for a in ["0", "2"]:
        need(zz[a][0] == zz[a][1] == zz[a][2], "hidden ledger information")


def crossing(rows):
    need(len(rows) == 1008, "rows")
    for i in range(72):
        part = rows[14 * i : 14 * i + 14]
        need(len(set(tuple(q["gold"]) for q in part)) == 1, "matching")
        for k, q in enumerate(part):
            x, r, y = q["gold"]
            u, s, v = q["prior"]
            need((q["group"], q["cls"], q["live"]) == (i, k // 2, k % 2), "crossing")
            need(
                q["text"] == part[k ^ 1]["text"]
                and q["length"] == part[k ^ 1]["length"],
                "identical texts",
            )
            need(((x, r) == (u, s)) == q["live"], "prior match")
            if q["cls"] == 1:
                need(y != v, "update conflict")
            if q["cls"] == 2:
                need(y == v, "revoke matches")
    need(
        all(sum(q["length"] == n for q in rows) == 336 for n in LENS), "length balance"
    )


def guard_call(source):
    tree = ast.parse(source)
    index = {
        node.name: node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)
    }
    for name, args in [
        ("infer", "enc ptr models ss"),
        ("features", "enc ptr data"),
        ("unpack", "p"),
    ]:
        fn = index[name]
        need([v.arg for v in fn.args.args] == args.split(), "input interface")
        for node in ast.walk(fn):
            if isinstance(node, ast.Name):
                need(
                    node.id
                    not in [
                        "gold",
                        "names",
                        "alias",
                        "labels",
                        "anno",
                        "pairs",
                        "prior",
                        "streams",
                        "GOLD",
                        "FORMS",
                        "case",
                        "targets",
                        "test",
                        "open",
                        "eval",
                        "globals",
                        "load",
                    ],
                    "leak",
                )
            if (
                isinstance(node, ast.Subscript)
                and isinstance(node.value, ast.Name)
                and node.value.id == "ss"
            ):
                need(False, "lookahead")
    need(
        "F.scaled_dot_product_attention(q, k, v, attn_mask=mask)" in source
        and "col <= col[:, None]" in source,
        "causal attention",
    )
    need("live if self.a != 2 else torch.zeros_like(live)" in source, "unconditioned")
    need(
        "loss = F.cross_entropy(z, y)" in source
        and source.index("loss = F.cross_entropy(z, y)")
        < source.index("net.observe(aux, y)"),
        "prior timing",
    )
    need(
        "joint = self.hist.float() + 0.5" in source
        and "z = z + offsets[aux[0], :, vote]" in source,
        "directed likelihood",
    )


def validate_checks(x):
    need(
        x["pass"]
        and set(x["tests"]) == {"future", "names", "no_ledger", "abstain", "frozen"}
        and all(x["tests"].values()),
        "required checks",
    )
    need(
        x["prefix_cases"] == x["prefix_identical"] == 84
        and x["prefix_sha"] == x["future_sha"],
        "future changed prefix",
    )
    need(
        x["changed"] == x["source_bound"] == 504
        and 0 < x["renamed_exact"] <= x["renamed_valid"] <= 504,
        "alias leakage",
    )
    need(x["abstain_counts"] == [0] * 6, "abstain control")


def check_lock(lock, opened, validation):
    from replay64 import select

    need(lock["primary"] == select(validation), "validation selection")
    need(
        lock["registered"] == sha("PREREGISTRATION.json")
        and lock["validation"] == sha("VALIDATION.json"),
        "lock inputs",
    )
    need(
        opened["lock"] == sha("LOCK.json")
        and load("PREREGISTRATION.json")["registered_ns"]
        < lock["locked_ns"]
        < opened["opened_ns"],
        "test before lock",
    )
    for s in SEEDS:
        k = str(s)
        rec = lock["parameters"][k]
        ptr = rec["pointer"]
        ref = pin(load(SRC / f"raw/dev{s}.json")["ptr"])
        need(
            ptr["replay"] == ptr["reference"] == ref
            and ptr["identical"] == ptr["operands"] == 384,
            "pointer parity",
        )
        need(rec["training"] == pin(list(pairs(s, 0))), "training seal")
        need(
            lock["thresholds"][k] == [d["witness"] for d in validation[k]["models"]],
            "cut drift",
        )
        heads = rec["models"]
        need(
            [h["name"] for h in heads] == list(ARMS[:5])
            and [h["parameters"] for h in heads] == [13831] + [124618] * 4,
            "matched budget",
        )
        need(
            len({q["initial"] for q in heads[2:]}) == 1
            and all(h["final"] != h["initial"] for h in heads),
            "trained matched starts",
        )
        h = heads[-1]["histogram"]
        need(
            len(h) == 2
            and all(len(m) == 4 and all(len(row) == 4 for row in m) for m in h)
            and sum(sum(row) for m in h for row in m) == 384 * 64,
            "H counts",
        )


def decisions(d):
    need(
        d["primary"] in ARMS[3:5] and set(d["per_seed"]) == set(map(str, SEEDS)),
        "population",
    )
    for key, ds in d["per_seed"].items():
        need([x["name"] for x in ds] == list(ARMS), "arm coverage")
        for x in ds:
            a, f, b, u, r, ar = x["counts"][:6]
            ok = x["correct"]
            need(
                len(x["hops"]) == 4
                and ok == sum(x["hops"])
                and all(0 <= j <= 18 for j in x["hops"]),
                "hops",
            )
            target = [
                a >= 130,
                f <= 11,
                b <= 8 and ar <= 7,
                min(u, r) >= 62,
                ok > ds[0]["correct"]
                and ok >= math.ceil(0.8 * ds[5]["correct"])
                and all(j > 0 for j in x["hops"][1:]),
                True,
            ]
            need(x["G"] == target, "gate result")
    primary = ARMS.index(d["primary"])
    valid = all(u[primary]["validation"] for u in d["per_seed"].values())
    permitted = valid and all(all(u[primary]["G"]) for u in d["per_seed"].values())
    expected = (
        "SHORT_GATE_PASS"
        if permitted
        else "SHORT_GATE_FAIL"
        if valid
        else "SHORT_GATE_INFEASIBLE"
    )
    need(d["stage2_authorized"] == permitted and d["verdict"] == expected, "long gate")


def cleanup(d):
    need(
        d["success"]
        and d["exit_code"] == 0
        and d["guard"]
        and d["offline"]
        and d["frozen"],
        "guard receipt",
    )
    need(
        d["registered"] == sha("PREREGISTRATION.json")
        and d["encoder_open"]
        == d["encoder_close"]
        == load(SRC / "MODELS.json")["models"]["instruct"]["fingerprint"],
        "encoder changed",
    )
    need(
        d["allocated_bytes"] == 0
        and d["WEIGHTS"] == 0
        and 0 <= d["post_mib"] < 50
        and d["post_ns"] >= d["end_ns"],
        "resource leak",
    )
