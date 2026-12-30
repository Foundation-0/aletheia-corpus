"""Derive held-out results from the locked score files in the standard library."""

from calibration55 import *
from fixtures48 import *
from ledger48 import event, pack, Ledger, decode
from statistics import mean, median


def validated(p):
    check(
        len(p) == 5 and all(type(v) == int for v in p) and 0 <= p[1] <= 255 and 0 <= p[3] < 2**32,
        "record format",
    )
    x, rs, y, s, g = event(p)
    check(
        g in range(3)
        and math.isfinite(s)
        and len(x) <= 7
        and len(y) <= 7
        and all(r in range(3) for r in rs)
        and ((not x and not rs and not y) or (x and (len(rs) == 1 if y else 1 <= len(rs) <= 4))),
        "record syntax",
    )
    return x, rs, y, s, g


def read_bank(m, seed):
    return cached_bank(m, seed, domain())


@lru_cache(None)
def cached_bank(m, seed, part):
    check(part == domain(), "grid domain")
    name = root(m, seed)
    ss = textbank(m, seed)
    lengths = dict(zip(ss, one(name + ".lengths.gz"), strict=True))
    check(set(lengths) == set(ss) and min(lengths.values()) >= 1 and max(lengths.values()) <= 256, "corpus")
    raw_ev = {
        s: list(z)
        for s, z in zip(
            ss,
            struct.iter_unpack("<5q", gzip.decompress(Path(name + ".events.gz").read_bytes())),
            strict=True,
        )
    }
    return lengths, raw_ev, {s: validated(z) for s, z in raw_ev.items()}


def verify_prompt(p, n):
    check(
        isinstance(p, list)
        and len(p) == n
        and all(math.isfinite(u) and u <= 0 for u in p)
        and abs(sum(map(math.exp, p)) - 1) < 1.0e-9,
        "prompt probabilities",
    )


def provenance(s):
    check(
        len(s) == 5
        and all(isinstance(i, int) and i >= 0 for i in s)
        and s[-1] < 2**32
        and math.isfinite(bits(s[-1])),
        "candidate",
    )
    validated(s[:4] + [1])


def one(path):
    (row,) = load(path)
    return row


def validate_prompts(pr, expected):
    check(len(pr) == 4, "prompt columns")
    for col, (v, on) in enumerate(zip(pr, expected, strict=True)):
        if not on:
            check(v is None, "unrouted inference")
        elif col == 3:
            check(isinstance(v, list) and len(v) == 2 and all(map(math.isfinite, v)), "time head")
        else:
            verify_prompt(v, 3 if col == 0 else 2)


def check_rows(d, n, threshold, choices=None):
    check(len(d["prompts"]) == n and len(d["stage"]) >= n, "samples")
    stage = d["stage"][:n]
    mask = []
    for p, l, h in d["stage"]:
        provenance(p)
        check(len(l) == 3 and len(h) == 2 and all(map(math.isfinite, l + h)), "stage one")
        mask.append(bool(operand(p, threshold)[2]))
    mask = mask[:n]
    routes = {}
    for a in [HYBRID, PURE]:
        if choices is None:
            ix = needed(a, stage, d["prompts"], mask)
        else:
            w = choices[a]["w"]
            ix = [
                i
                for i, (_, l, h) in enumerate(stage)
                if mask[i] and fact(a, h, d["prompts"][i][1], w) >= w["f"]
            ]
        check(d["routes"][a] == ix, "stage-two mask")
        routes[a] = set(ix)
    check(set(d["routes"]) == set(routes), "routes")
    for i, pr in enumerate(d["prompts"]):
        tm = i in routes[HYBRID]
        validate_prompts(pr, [mask[i], mask[i], tm or i in routes[PURE], tm])


def summarize(rows, logits, pred, ops, arm):
    k = kinds_of(rows)
    y = [LABEL[i] for i in k]
    c = Counter(zip(k, pred))
    matrix = Counter(zip(y, pred))
    area, ap = ranking(y, [rank_score(arm, z) if arm in ARMS else z[0] - max(z[1:]) for z in logits])
    mask = [p for p, e, g in zip(pred, ops, y, strict=True) if g == 1 and e[2]]
    return dict(
        n=len(k),
        auc=area,
        ap=ap,
        plain=c[0, 0],
        np=k.count(0),
        contrast=c[1, 0],
        nc=k.count(1),
        double=c[8, 0],
        nd=k.count(8),
        update=c[7, 0],
        nu=k.count(7),
        negative=y.count(1),
        fp=matrix[1, 0],
        non_delete=matrix[1, 2],
        proposed=len(mask),
        cond_fp=mask.count(0),
        r_tp=c[6, 2],
        r_pred=pred.count(2),
        nr=y.count(2),
        delete_plain=c[0, 2],
        delete_update=c[7, 2],
        correct=sum(i == j for i, j in zip(y, pred)),
        octets=sum(pred[j : j + 8] == LABEL[:8] for j in range(0, len(k), 8)) if rows[0][3] >= 0 else 0,
    )


def rates(d):
    return dict(
        plain_recall=ratio(d["plain"], d["np"]),
        contrast_recall=ratio(d["contrast"], d["nc"]),
        fpr=ratio(d["fp"], d["negative"]),
        conditional=ratio(d["cond_fp"], d["proposed"]),
        recall=ratio(d["r_tp"], d["nr"]),
        precision=ratio(d["r_tp"], d["r_pred"]),
        f1=ratio(2 * d["r_tp"], d["nr"] + d["r_pred"]),
    )


def observed_seeds(m):
    return [s for s in SEEDS if Path(root(m, s) + ".ood.gz").is_file()]


def certified(m, seed):
    label = "test_" + m + "0x" + str(seed) + ("fresh" if domain() == "fresh" else "")
    return Path("raw/" + label + ".freeze.json").is_file()


def ablations():
    lock = obj("LOCK.json")
    cells = []
    predictions = []
    pooled = []
    by = defaultdict(Counter)
    for seed in SEEDS:
        rows = list(samples(seed, domain()))
        check(len(rows) == (2448 if domain() == "ood" else 576), "OOD size")
        for i in range(912, len(rows), 8):
            octet_rows = rows[i : i + 8]
            check(
                kinds_of(octet_rows) == list(range(8)) and len({r[3:7] for r in octet_rows}) == 1,
                "matched inputs",
            )
        shared = None
        for m in MODELS:
            if seed not in observed_seeds(m):
                continue
            key = m + str(seed)
            verified = certified(m, seed)
            d = one(root(m, seed) + ".ood.gz")
            check(
                d["pin"] == sha("\n".join(r[-1] for r in rows).encode())
                and len(d["lens"]) == len(d["stage"]) == len(rows),
                "clause identity",
            )
            check_rows(d, len(rows), lock["threshold"], lock["choices"][key])
            ptr = [p for p, l, u in d["stage"]]
            for p in ptr:
                provenance(p)
            if shared is None:
                shared = (ptr, d["lens"])
            check(shared == (ptr, d["lens"]), "same proposal")
            ops = [operand(p, lock["threshold"]) for p in ptr]
            outputs = {}
            for a in ARMS:
                w = lock["choices"][key][a]["w"]
                values = [
                    dispatch(a, p, l, u, w) if op[2] else (1, [-1e9, 0.0, -1e9])
                    for p, (_, l, u), op in zip(d["prompts"], d["stage"], ops, strict=True)
                ]
                outputs[a] = ([v[0] for v in values], [v[1] for v in values])
            for a, z in controls([r for r in training(seed) if r[3]], rows, d["lens"]).items():
                # Stabilize ties in the descriptive bag-of-words controls across Python summation algorithms.
                z = [[round(u, 9) for u in triple] for triple in z]
                outputs[a] = ([max(range(3), key=u.__getitem__) for u in z], z)
            for part, section in (
                [("ood", slice(912)), ("matched", slice(912, None))]
                if domain() == "ood"
                else [("fresh", slice(None))]
            ):
                for arm, (p, z) in outputs.items():
                    c = summarize(rows[section], z[section], p[section], ops[section], arm)
                    fields = list(c)
                    cells.append(
                        dict(
                            model=m, seed=seed, freeze_verified=verified, bank=part, arm=arm, **c, **rates(c)
                        )
                    )
                    if arm not in ARMS or not verified:
                        continue
                    for r, a in zip(rows[section], p[section], strict=True):
                        kind, cue, j = r[:3]
                        by[m, part, arm, kind, cue, j].update(
                            n=1, A=a == 0, N=a == 1, R=a == 2, correct=a == LABEL[KINDS.index(kind)]
                        )
            for i, (kind, cue, j, group, x, r, y, s) in enumerate(rows):
                px, rs, py, *_ = event(ops[i] + [1])
                predictions.append(
                    dict(
                        model=m,
                        seed=seed,
                        freeze_verified=verified,
                        bank=domain() if i < 912 else "matched",
                        frame=j,
                        kind=kind,
                        cue=cue,
                        group=group,
                        x=x,
                        r=r,
                        y=y,
                        px=px,
                        pr="".join(map(str, rs)),
                        py=py,
                        exact=int((px, rs, py) == (x, [r], y)),
                        **{a: "ANR"[outputs[a][0][i]] for a in ARMS},
                    )
                )
    for m, bank, arm in sorted({(r["model"], r["bank"], r["arm"]) for r in cells}):
        group = [c for c in cells if (c["model"], c["bank"], c["arm"]) == (m, bank, arm)]
        check([r["seed"] for r in group] == observed_seeds(m), "seed coverage")
        group = [r for r in group if r["freeze_verified"]]
        check(group and (m != "instruct" or len(group) == 3), "certified series")
        data = {f: (mean if f in ("auc", "ap") else sum)(c[f] for c in group) for f in fields}
        pooled.append(dict(model=m, bank=bank, arm=arm, seeds=len(group), **data, **rates(data)))
    return dict(
        METRICS=cells,
        POOLED=pooled,
        PREDICTIONS=predictions,
        CUES=[
            dict(model=m, bank=b, arm=a, kind=k, cue=c, frame=j, **v)
            for (m, b, a, k, c, j), v in sorted(by.items())
        ],
    )


def verify_sparse(seed):
    lock = obj("LOCK.json")
    m = "instruct"
    arm = lock["arm"]
    params = lock["choices"][m + str(seed)][arm]["w"]
    base = root(m, seed)
    lengths, raw_ev, lookup = read_bank(m, seed)
    scores = iter(load(base + ".scores.gz"))
    n = 0
    for j, (s, (candidate, lin, fact_logits)) in enumerate(
        zip(textbank(m, seed), load(base + ".stage.gz"), strict=True)
    ):
        provenance(candidate)
        check(lin is None and len(fact_logits) == 2 and all(map(math.isfinite, fact_logits)), "sparse probe")
        op = operand(candidate, lock["threshold"])
        pred = 1
        if op[2]:
            i, pr, z = next(scores)
            n += 1
            check(i == j, "proposal index")
            routed = arm in (PURE, HYBRID) and fact(arm, fact_logits, pr[1], params) >= params["f"]
            validate_prompts(pr, [arm in (CTRL, NP), arm == HYBRID, routed, routed and arm == HYBRID])
            pred, value = dispatch(arm, pr, lin, fact_logits, params)
            check(value == z, "score replay")
        check(op + [pred] == raw_ev[s], "event replay")
    check(next(scores, None) is None, "extra scores")
    return n


def extraction():
    from audit55 import random_order

    lock = obj("LOCK.json")
    ct = defaultdict(Counter)
    sparse = []
    unique = set()
    for seed in SEEDS:

        def assess(key, op, target):
            x, rs, y, *_ = event(op + [1])
            stats = dict(
                n=1,
                proposed=int(bool(y)),
                exact=int((x, rs, y) == target if target else not y),
                reversed=int(bool(target) and (y, rs, x) == target),
                null=int(not y),
                read=int(bool(x and not y)),
            )
            for i in [0, seed]:
                ct[i, key].update(**stats)

        base = root("instruct", seed)
        z = one(base + ".ood.gz")
        for i, r in enumerate(samples(seed, domain())):
            kind, cue, j, group, x, rid, y, s = r
            key = kind if i < 912 else "matched_" + kind
            assess(key, operand(z["stage"][i][0], lock["threshold"]), (x, [rid], y))
        lens, ev, lookup = read_bank("instruct", seed)
        n = verify_sparse(seed)
        bg = prose_list()
        check(len(bg) == len(set(bg)) == 6004, "background")
        for s in bg:
            assess("prose", ev[s][:4], None)
            if ev[s][2]:
                unique.add(s)
        calls = [pr for i, pr, z in load(base + ".scores.gz")]
        sparse.append(
            dict(
                seed=seed,
                distinct=len(ev),
                proposals=n,
                stage1_queries=sum(p[1] is not None for p in calls),
                stage2_queries=sum(p[2] is not None for p in calls),
                prose=len(bg),
                prose_prompts=sum(bool(ev[s][2]) for s in bg),
            )
        )
        for tr in cases(seed):
            for j, s in zip([0] + random_order(tr), tr["base"], strict=True):
                a, r, b = tr["facts"][j]
                for key in ["grid_all", "grid_first4" if tr["t"] <= 262144 else "grid_512"]:
                    assess(key, ev[s][:4], (a, [r], b))
    return dict(
        EXTRACTOR=[
            dict(seed=s, kind=k, **v, distinct_prose_fp=len(unique) if not s and k == "prose" else "")
            for (s, k), v in sorted(ct.items())
        ],
        SPARSE=sparse,
    )


def off_target():
    """Distinguish destruction of live facts from creation of a spurious new key."""

    def entries(buf):
        ks = struct.unpack_from("<32Q", buf)
        vs = struct.unpack_from("<32Q", buf, 256)
        mask = 2**56 - 1
        return {(decode(k & mask), (k >> 56) - 1): decode(v & mask) for k, v in zip(ks, vs) if k}

    ct = defaultdict(Counter)
    for seed in SEEDS:
        for t, i, b, pin, n, prior, post, h, a in load(root("instruct", seed) + ".trials.gz"):
            if b not in ("retract", "update"):
                continue
            tr = trial(seed, t, i)
            x, r, y = tr["facts"][tr["hops"] - 1]
            before, after = [entries(bytes.fromhex(u[1280:])) for u in (prior, post)]
            target = (x, r)
            before.pop(target, None)
            after.pop(target, None)
            ct[t, b].update(
                n=1,
                watched=len(before),
                inserted=len(set(after) - set(before)),
                deleted=len(set(before) - set(after)),
                changed=sum(before[k] != after[k] for k in before.keys() & after.keys()),
            )
    return [dict(length=t, condition=b, **d) for (t, b), d in sorted(ct.items())]


def cascade_flow():
    """Localize abstentions and time errors without counterfactual stage-two calls."""
    lock = obj("LOCK.json")
    flows = defaultdict(Counter)
    pol = defaultdict(Counter)
    areas = defaultdict(list)
    for m in MODELS:
        for seed in observed_seeds(m):
            if not certified(m, seed):
                continue
            d = one(root(m, seed) + ".ood.gz")
            for a in ARMS:
                scores = []
                truth = []
                w = lock["choices"][m + str(seed)][a]["w"]
                for i, (row, (p, l, h), pr) in enumerate(
                    zip(samples(seed, domain()), d["stage"], d["prompts"], strict=True)
                ):
                    k, c, j, group = row[:4]
                    gold = LABEL[KINDS.index(k)]
                    proposed = bool(operand(p, lock["threshold"])[2])
                    act, z = dispatch(a, pr, l, h, w) if proposed else (1, [-1e9, 0.0, -1e9])
                    if a in (PURE, HYBRID):
                        routed = proposed and fact(a, h, pr[1], w) >= w["f"]
                        check(routed == (act != 1), "stage-two attribution")
                        for kind in [k, "ANR"[gold]]:
                            flows[m, "matched" if group >= 0 else domain(), a, kind].update(
                                n=1,
                                missing=not proposed,
                                abstained=proposed and not routed,
                                passed=routed,
                                A=act == 0,
                                R=act == 2,
                                correct=act == gold,
                            )
                    if domain() == "ood":
                        pos = j == 14
                        neg = j == 19
                    else:
                        pos = k == "double"
                        neg = k == "negation"
                    if pos or neg:
                        scores.append(rank_score(a, z))
                        truth.append(gold)
                        pol[m, a].update(
                            double=int(pos),
                            single=int(neg),
                            double_A=pos and act == 0,
                            single_A=neg and act == 0,
                        )
                areas[m, a].append(ranking(truth, scores)[0])
    return dict(
        FLOW=[dict(model=m, bank=b, arm=a, kind=k, **v) for (m, b, a, k), v in sorted(flows.items())],
        POLARITY=[dict(model=m, arm=a, auc=mean(areas[m, a]), **v) for (m, a), v in sorted(pol.items())],
    )


def edit_flow():
    tally = defaultdict(Counter)
    for s in SEEDS:
        lens, _, lookup = read_bank("instruct", s)
        for tr in cases(s):
            a, r, b = tr["facts"][tr["hops"] - 1]
            for branch in ["retract", "update"]:
                (text,) = tr["branches"][branch]
                y = b if branch == "retract" else tr["new"]
                x, rs, dst, priority, g = lookup[text]
                good = g == (2 if branch == "retract" else 0)
                exact = (x, rs, dst) == (a, [r], y)
                for n in [tr["t"], 0]:
                    tally[n, branch].update(
                        n=1,
                        absent=not bool(dst),
                        reversed=(dst, rs, x) == (a, [r], y),
                        exact=exact,
                        correct_routing=good,
                        key_and_correct=(x, rs) == (a, [r]) and good,
                        exact_and_correct=exact and good,
                        exact_wrong_gate=exact and not good,
                        wrong_correct_gate=not exact and good,
                        both_wrong=not exact and not good,
                    )
    return [dict(length=n, condition=b, **v) for (n, b), v in sorted(tally.items())]


def margin_record(h, pr, w, act):
    """Use the exact comparison in dispatch. Never infer a missing time score."""
    probe, prompt = margin(h), margin(pr[1])
    contribution = w["mix_f"] * prompt
    score = probe + contribution
    passed = score >= w["f"]
    check(passed == (act != 1), "factual margin")
    time_score = temporal(HYBRID, pr[3], pr[2], w) if passed else None
    if passed:
        check((time_score >= w["a"]) == (act == 0), "temporal margin")
    return dict(
        probe=probe,
        prompt=prompt,
        mix_f=w["mix_f"],
        weighted_prompt=contribution,
        score=score,
        threshold=w["f"],
        margin=score - w["f"],
        time_margin=time_score - w["a"] if passed else None,
    )


def frame_summary(records, grid):
    groups = defaultdict(list)
    for row in records:
        for seed in [0, row["seed"]]:
            for length in [0, row["length"]] if grid else [0]:
                groups[row["bank"], length, seed, row["frame"]].append(row)
    out = []
    for (bank, length, seed, j), group in sorted(groups.items()):
        k, c, template = forms(domain())[j]
        gold = "ANR"[LABEL[KINDS.index(k)]]
        proposed = [r for r in group if r["proposed"]]
        passed = [r for r in proposed if r["prediction"] != "N"]
        rejected = [r for r in proposed if r["prediction"] == "N"]
        check(
            all(r["margin"] < 0 for r in rejected) and all(r["margin"] >= 0 for r in passed),
            "frame attribution",
        )
        counts = dict(
            n=len(group),
            proposed=len(proposed),
            missing=len(group) - len(proposed),
            exact=sum(r["exact"] for r in group),
            passed=len(passed),
            rejected=len(rejected),
            A=sum(r["prediction"] == "A" for r in group),
            R=sum(r["prediction"] == "R" for r in group),
            correct=sum(r["prediction"] == gold for r in group),
            exact_correct=sum(r["exact"] and r["prediction"] == gold for r in group),
            false_reject=len(rejected) if gold != "N" else 0,
            false_accept=len(passed) if gold == "N" else 0,
            wrong_time=sum(r["prediction"] != gold for r in passed) if gold != "N" else 0,
            negative_probe=sum(r["probe"] < 0 for r in proposed),
            positive_prompt=sum(r["prompt"] > 0 for r in proposed),
            reject_negative_probe_positive_prompt=sum(r["probe"] < 0 < r["prompt"] for r in rejected),
            reject_negative_score=sum(r["score"] < 0 for r in rejected),
            reject_threshold_only=sum(0 <= r["score"] < r["threshold"] for r in rejected),
        )
        check(
            counts["reject_threshold_only"] + counts["reject_negative_score"] == len(rejected),
            "margin partition",
        )
        stats = {
            "median_" + key: median(r[key] for r in proposed) if proposed else None
            for key in ("probe", "prompt", "weighted_prompt", "score", "margin")
        }
        out.append(
            dict(
                bank=bank,
                length=length,
                seed=seed,
                frame=j,
                kind=k,
                cue=c,
                gold=gold,
                template=template,
                **counts,
                **stats,
            )
        )
    return out


def frame_flow():
    """Audit the fixed Instruct winner on held clauses and actual grid occurrences."""
    lock = obj("LOCK.json")
    arm = lock["arm"]
    check(arm == HYBRID, "analysis requires the locked hybrid cascade")
    held, grid = [], []
    for seed in SEEDS:
        w = lock["choices"]["instruct" + str(seed)][arm]["w"]
        name = root("instruct", seed)
        d = one(name + ".ood.gz")

        def record(bank, j, text, target, stage, pr, length=0, trial_id=-1, link=0):
            p, l, h = stage
            op = operand(p, lock["threshold"])
            proposed = bool(op[2])
            act = dispatch(arm, pr, l, h, w)[0] if proposed else 1
            x, rs, y = event(op + [act])[:3]
            k, c, _ = forms(domain())[j]
            row = dict(
                bank=bank,
                seed=seed,
                frame=j,
                kind=k,
                cue=c,
                text=text,
                length=length,
                trial=trial_id,
                link=link,
                gold="ANR"[LABEL[KINDS.index(k)]],
                prediction="ANR"[act],
                x=target[0],
                r=target[1][0],
                y=target[2],
                px=x,
                pr="".join(map(str, rs)),
                py=y,
                proposed=int(proposed),
                exact=int((x, rs, y) == target),
            )
            if proposed:
                row.update(margin_record(h, pr, w, act))
            return row

        for row, stage, pr in zip(samples(seed, domain()), d["stage"], d["prompts"], strict=True):
            k, c, j, g, x, r, y, text = row
            held.append(record(domain() if g < 0 else "matched", j, text, (x, [r], y), stage, pr))
        clauses = textbank("instruct", seed)
        stages = dict(zip(clauses, load(name + ".stage.gz"), strict=True))
        prompts = {clauses[i]: pr for i, pr, _ in load(name + ".scores.gz")}
        _, _, lookup = read_bank("instruct", seed)
        for tr in cases(seed):
            for i, text in zip(tr["order"], tr["base"], strict=True):
                x, r, y = tr["facts"][i]
                j = plain_frame(text, x, r, y)
                entry = record(
                    domain(),
                    j,
                    text,
                    (x, [r], y),
                    stages[text],
                    prompts.get(text),
                    tr["t"],
                    tr["i"],
                    i + 1 if i < tr["hops"] else 0,
                )
                check(entry["prediction"] == "ANR"[lookup[text][4]], "grid decision")
                grid.append(entry)
    return dict(
        FRAME_FLOW=frame_summary(held, False), GRID_FLOW=frame_summary(grid, True), MARGINS=held + grid
    )


def plain_frame(text, x, r, y):
    """Match generated fixtures after inference, strictly for failure analysis."""
    (j,) = [
        j
        for j, (k, c, f) in enumerate(forms(domain())[:38])
        if k == "plain" and f.format(x=x, y=y, r=REL[r]) == text
    ]
    return j


def matched_frames(records):
    """Post-lock only. Match exact clean operands within a seed, once per distinct frame pair."""
    by_triple = defaultdict(dict)
    for r in records:
        if r["length"] and r["exact"]:
            key = r["seed"], r["x"], r["r"], r["y"]
            existing = by_triple[key].setdefault(r["frame"], r)
            check(
                all(r[k] == existing[k] for k in ("prediction", "probe", "prompt", "margin")),
                "repeat consistency",
            )
    rows = []
    for (seed, x, rel, y), group in sorted(by_triple.items()):
        for i, j in itertools.combinations(sorted(group), 2):
            a, b = group[i], group[j]
            rows.append(
                dict(
                    seed=seed,
                    x=x,
                    r=rel,
                    y=y,
                    frame_1=i,
                    frame_2=j,
                    cue_1=a["cue"],
                    cue_2=b["cue"],
                    prediction_1=a["prediction"],
                    prediction_2=b["prediction"],
                    text_1=a["text"],
                    text_2=b["text"],
                    **{"delta_" + k: b[k] - a[k] for k in ("probe", "prompt", "weighted_prompt", "margin")},
                )
            )
    return rows
