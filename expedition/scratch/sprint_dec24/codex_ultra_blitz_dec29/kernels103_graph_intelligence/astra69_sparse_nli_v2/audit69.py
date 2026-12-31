"""CPU audit. Independent grid, ledger, and decision implementations. No import of the GPU worker or evaluator."""

import ast, math, struct, hashlib, bisect, itertools
import numpy as np
from design69 import *
from collections import Counter
from calibrate69 import fit,score


def same(actual, expected, why):
    need(actual == expected, why)


def schema(item, t, training=False):
    n, (x, r, y, pr), z = item
    words = re.findall("[A-Za-z]+", t)
    need(
        type(n) is int and 0 < n <= 256 and math.isfinite(pr) and pr >= 0, "span limits"
    )
    need(all(not v or v in words for v in (x, y)), "source binding")
    need(
        (not x and not y and not r)
        or (bool(x) and (len(r) == 1 if y else 1 <= len(r) <= 4)),
        "pointer shape",
    )
    need(all(v in range(3) for v in r), "invalid relation")
    need(
        set(z)
        == set((HEADS[:2] if training else HEADS))
        | {"ptr"}
        | ({"prompt_lengths", "answer","q"} if y else set())
        and all(
            len(block) == 3
            and all(
                len(logits) == 4 and all(map(math.isfinite, logits)) for logits in block
            )
            for block in [z[name] for name in (HEADS[:2] if training else HEADS)]
        ),
        "score shape",
    )
    p = z["ptr"]
    need(
        len(p) == 5
        and all(
            type(j) == int and 0 <= j < k
            for j, k in zip(p, [2**56, 256, 2**56, 2**32, 2**32], strict=True)
        ),
        "raw pointer bounds",
    )
    margin = D.bits(p[4])
    need(math.isfinite(margin) and math.isfinite(D.bits(p[3])), "pointer logit")
    need(all(not v or D.decode(v) in words for v in (p[0], p[2])), "raw source span")
    expect = (
        ["", [], "", 0.0]
        if p[2] and margin < 0
        else [D.decode(p[0]), D.chain(p[1]), D.decode(p[2]), D.bits(p[3])]
    )
    same(item[1], expect, "write margin filter")
    if y:
        need(
            len(z["answer"]) == len(z["prompt_lengths"]) == len(z["q"]) == 5
            and all(
                len(row) == 12 and all(map(math.isfinite, row)) for row in z["answer"]
            ),
            "answer projection",
        )

        def lse(v):
            top = max(v)
            return top + math.log(math.fsum(math.exp(x - top) for x in v))

        for k, raw in enumerate(z["answer"]):
            need(
                math.isclose(
                    lse(raw[:6]) - lse(raw[6:]),
                    z["q"][k],
                    rel_tol=1e-12,
                    abs_tol=1e-12,
                ),
                "Yes/No log odds",
            )
        a,h,p,r,n=z["q"]
        expected=[-max(a,h,-p,n,r),-max(a,h,-r),-max(a,h,-n),max(a,h,-max(p,r,n))]
        same(z["zero"][0],expected,"hard conjunction")
        need(expected[0]<=-max(a,h,n),"write veto")
    else:
        for head in HEADS[1:2] if training else HEADS[1:]:
            same(z[head], [[-1e6, -1e6, -1.0, 0.0]] * 3, "nonproposal sentinel")
    for name in ("probe", "zero"):
        a, b, c = z[name]
        need(a == b == c, "ledger dependence")


def crossing(rows):
    need(len(rows) == 1008, "matched sample size")
    need(
        Counter(r["length"] for r in rows) == dict.fromkeys(LENS, 336), "length balance"
    )
    for i, row in enumerate(rows):
        g, k = divmod(i, 14)
        c, live = divmod(k, 2)
        x, r, y = row["gold"]
        need([row["group"], row["cls"], row["live"]] == [g, c, live], "matched state")
        need(
            row["gold"] == rows[g * 14]["gold"] and row["text"] == rows[i ^ 1]["text"],
            "paired interventions",
        )
        u, h, v = row["prior"]
        need(
            (x == u) == bool(live)
            and r == h
            and (c != 1 or v != y)
            and (c != 2 or v == y),
            "controlled ledger",
        )


def point(prior, op):
    x, r, y, _ = op
    return 0 if not y or not x or [x, r[0]] != prior[:2] else 1 if y == prior[2] else 2


def label(z, cut):
    w, r, j, b = z
    return (
        (2 if j >= b else 3) if max(w, r) - max(j, b) < cut[0] else int(w - r < cut[1])
    )


def actions(i, l, act):
    mask = 3 if 1 <= i <= 5 and l == 0 and act == 1 else act
    return mask, (3 if 1 <= i <= 5 and mask == 1 and l == 2 else mask)


def observe(row, op, i, z, cut):
    c, live = row["cls"], row["live"]
    l = point(row["prior"], op)
    raw = GOLD[c] if i == 6 else label(z, cut)
    if i in PRIORITY and not op[2]:
        raw = 3
    mask, action = actions(i, l, raw)
    x, rs, y, _ = op
    valid = bool(x and y)
    exact = valid and [x, rs[0], y] == row["gold"]
    committed = valid and action == 0
    deleted = bool(l and action == 1)
    hit = deleted and live and c == 2
    good = committed and exact
    counts = [
        good and c == 0,
        committed and c >= 3,
        deleted and not hit,
        good and c == 1 and live,
        hit,
        c == 0 and raw == 1,
        committed,
        deleted,
        good,
        raw == GOLD[c],
        good and c == 1 and not live,
        c == 2 and not live and raw == 1,
        raw != mask,
        mask != action,
    ]
    return l, raw, mask, action, exact, list(map(int, counts))


def values(rows, tape, head):
    arr = []
    for row in rows:
        _, op, sc = tape[row["text"]]
        arr.append((op, sc[head][point(row["prior"], op)] if head != "gold" else None))
    return arr


def independent_sweep(rows, data, head="probe"):
    # Descending activity sweep accumulates row contributions across all direction thresholds.
    m = []
    for t, (op, z) in zip(rows, data, strict=True):
        x, rs, y, _ = op
        c, k = t["cls"], t["live"]
        valid = bool(x and y)
        good = valid and [x, rs[0], y] == t["gold"]
        existing = bool(point(t["prior"], op))
        if head != "probe" and point(t["prior"], op) == 2:
            existing = False
        forced = not valid and head != "probe"
        revoked = existing and c == 2 and k
        m.append(
            [
                c == 0 and good,
                c >= 3 and valid,
                existing and not revoked,
                c == 1 and k and good,
                revoked,
                c == 0 and not forced,
                GOLD[c] == (3 if forced else 0),
                GOLD[c] == (3 if forced else 1),
                GOLD[c] == (2 if z[2] >= z[3] else 3),
            ]
        )
    u = np.array([max(z[:2]) - max(z[2:]) for o, z in data])
    v = np.array([z[0] - z[1] for o, z in data])

    def axis(vals):
        return np.unique(np.r_[0.0, vals, np.nextafter(max(vals), math.inf)])

    x, y = axis(u), axis(v)
    order = np.argsort(-u)
    m = np.asarray(m, dtype=np.int16)[order]
    n = np.searchsorted(-u[order], -x, "right")
    write = (v[order, None] >= y).astype(np.int16)

    def acc(col, choice):
        cum = np.cumsum(m[:, col, None] * choice, axis=0, dtype=np.int16)
        return np.vstack((np.zeros_like(cum[0]), cum))[n].astype(np.int32)

    cur, fa, fd, upd, rev, ar = [
        acc(i, write if i in (0, 1, 3) else 1 - write) for i in range(6)
    ]
    corr = acc(6, write) + acc(7, 1 - write) + int(m[:, 8].sum()) - acc(8, 1)
    debt = sum(
        np.maximum(0, t)
        for t in (
            38880 - 300 * cur,
            75 * fa - 864,
            100 * fd - 864,
            300 * ar - 2160,
            36720 - 600 * np.minimum(upd, rev),
        )
    )
    choose = debt == debt.min()
    choose &= corr == corr[choose].max()
    ci = int(np.where(choose)[0].max())
    cj = min(np.flatnonzero(choose[ci]), key=lambda j: abs(y[j]))
    i, j = min(
        zip(*np.where(choose), strict=True),
        key=lambda ij: abs(x[ij[0]]) + abs(y[ij[1]]),
    )

    def report(cut):
        k, l = np.searchsorted(x, cut[0]), np.searchsorted(y, cut[1])
        return dict(
            cut=cut,
            counts=[int(g[k, l]) for g in (cur, fa, fd, upd, rev, ar)],
            labels=int(corr[k, l]),
        )

    return dict(
        grid=list(debt.shape),
        feasible=int((debt == 0).sum()),
        optimal=int(choose.sum()),
        deficit=int(debt.min()),
        points=dict(
            original=report([float(x[i]), float(y[j])]),
            conservative=report([float(x[ci]), float(y[cj])]),
            argmax=report([0.0, 0.0]),
        ),
    )


def lookup(slots, x, rels):
    for r in rels:
        if (x, r) not in slots:
            return ""
        x = slots[x, r][0]
    return x


def packed(slots):
    data = bytearray(640)
    for rank, ((x, r), (y, s, _, j)) in enumerate(
        sorted(slots.items(), key=lambda pair: pair[1][2])
    ):
        struct.pack_into("<7sB", data, j * 8, x.encode(), r + 1)
        struct.pack_into("<7sB", data, j * 8 + 256, y.encode(), rank)
        struct.pack_into("<f", data, j * 4 + 512, s)
    return pin(data.hex())


def path(c, seq, tape, i, cut):
    slots = {}
    ann = {t: GOLD[cls] for t, cls, _ in c["rows"]} if i == 6 else {}
    events = []
    answer = ""
    for step, t in enumerate(seq):
        _, (x, rs, y, pr), sc = tape[t]
        if not x:
            continue
        if not y:
            answer = lookup(slots, x, rs)
            continue
        answer = ""
        k = x, rs[0]
        old = slots.get(k)
        l = 0 if old is None else 1 + int(y != old[0])
        raw = ann.get(t, 3) if i == 6 else label(sc[MODEL[i]][l], cut)
        mask, act = actions(i, l, raw)
        if act == 0:
            code = (
                old[-1]
                if old
                else min(set(range(32)) - {v[-1] for v in slots.values()})
            )
            slots[k] = (y, pr, step, code)
        elif act == 1:
            code = -6 - slots.pop(k)[-1] if old else -5
        else:
            code = -4
        events.append([t, l, raw, mask, act, code])
    q = tape[seq[-1]][1]
    broken = [
        j for j, (x, r, y) in enumerate(c["path"], 1) if lookup(slots, x, [r]) != y
    ]
    return dict(
        hit=int(bool(q[0]) and not q[2] and answer == c["target"]),
        answer=answer,
        query_ok=not q[2] and q[:2] == c["query"],
        first=broken[0] if broken else 0,
        ledger=packed(slots),
        events=events,
    )


def gates(counts, hops, base, ceiling, g6):
    cur, fa, fd, upd, rev, ar = counts[:6]
    return [
        cur >= 130,
        fa <= 11,
        fd <= 8 and ar <= 7,
        min(upd, rev) >= 62,
        sum(hops) > base and 5 * sum(hops) >= 4 * ceiling and min(hops[1:]) > 0,
        g6,
    ]


def verdict_ok(v):
    bs = v["batteries"]
    same(set(bs), {key(s, p) for s in SEEDS for p in TEST}, "all four batteries")
    for rec in bs.values():
        arms = rec["arms"]
        same(set(arms), set(ARMS), "all arms")
        for arm, d in arms.items():
            need(
                len(d["hops"]) == 4
                and all(0 <= a <= 18 for a in d["hops"])
                and d["correct"] == sum(d["hops"]),
                "query total",
            )
            same(
                d["G"],
                gates(
                    d["counts"],
                    d["hops"],
                    arms["0a"]["correct"],
                    arms["4"]["correct"],
                    True,
                ),
                "G1 to G6",
            )
    order = list(ARMS[1:-1])
    qualified = [
        a
        for a in order
        if all(
            x["arms"][a]["validation"] and all(x["arms"][a]["G"]) for x in bs.values()
        )
    ]
    qualified=sorted(qualified,key=lambda a:-sum(rec["arms"][a]["correct"] for rec in bs.values()))
    same(v["qualifying"],qualified,"pass set")
    chosen=qualified[:1]
    same(v["stage2"], chosen, "escalation set")
    same(
        v["verdict"],
        "SHORT_GATE_PASS" if chosen else "SHORT_GATE_INFEASIBLE",
        "final verdict",
    )


def control_check(s, p, tape, data, checks):
    rows = pairs(s, p)[::2]
    expected = [tape[r["text"]] for r in rows[:84]]
    same(data["prefix"], [expected, expected], "prefix interventions")
    alias, changed = renamed(s, p)
    vals = data["changes"]
    need(
        len(vals) == 504 and len(alias) == 144 and len(set(alias.values())) == 144,
        "scramble coverage",
    )
    correct = valid = 0
    for r, t, v in zip(rows, changed, vals, strict=True):
        schema(v, t)
        x, h, y = r["gold"]
        need(t != r["text"] and x not in t and y not in t, "unchanged alias")
        correct += v[1][:3] == [alias[x], [h], alias[y]]
        valid += bool(v[1][2])
    need(correct > 0, "empty binding")
    same(
        checks,
        dict(
            prefix=True,
            provenance=True,
            parity=True,
            invariant=True,
            sparse=True,
            null=True,
            frozen=True,
        ),
        "G6 controls",
    )
    stream=data["scramble"]
    cs=cases(s,p)
    same(list(stream),list(dict.fromkeys(t for c in cs for t in [c["q"]]+[r[0] for r in c["rows"]])),"scramble stream population")
    for t,(n,op,sc) in stream.items():
        changed_text=re.sub("[A-Za-z]+",lambda m:alias.get(m[0],m[0]),t)
        need(changed_text!=t and set(sc)=={"ptr"},"scramble text")
        words=re.findall("[A-Za-z]+",changed_text)
        same(len(tokenizer().encode(changed_text,add_special_tokens=False).ids),n,"scrambled BPE")
        ptr=sc["ptr"]
        ref=["",[],"",0.] if ptr[2] and D.bits(ptr[4])<0 else [D.decode(ptr[0]),D.chain(ptr[1]),D.decode(ptr[2]),D.bits(ptr[3])]
        same(ref,op,"scramble operand")
        need(all(not w or w in words for w in (op[0],op[2])),"scramble binding")
    nc=sum(int(t["cls"]==0 and v[1][:3]==[t["gold"][0],[t["gold"][1]],t["gold"][2]]) for t,v in zip(rows,vals,strict=True))
    nr=sum(int(c["target"] in {stream[t][1][2] for t in [c["q"]]+[r[0] for r in c["rows"]]}) for c in cs)
    need(nc==nr==0,"unscrambled answer reachable")
    null = [
        observe(r, tape[r["text"]][1], 0, [0, 0, 0, 1], [0, 0])[-1] for r in pairs(s, p)
    ]
    counts = list(map(sum, zip(*null, strict=True)))
    need(
        not any(counts[:6])
        and gates(counts, [0] * 4, 0, 72, True)
        == [False, True, True, False, False, True],
        "constant abstainer",
    )
    return dict(
        split=PARTS[p],
        seed=s,
        prefix=len(expected),
        bound=len(vals),
        valid=valid,
        exact=correct,
        filler_calls=sum(int("answer" in tape[t][2]) for t in fillers(p)),
        null_current=nc,
        null_retrieval=nr,alias_queries=len(cs),
    )


def check_lock(rec, s, entries, val):
    prior = load(PREV / "LOCK.json")["parameters"][str(s)]
    for k in ("training", "order", "unique"):
        same(rec[k], prior[k], "reference " + k)
    need(
        rec["training"] == pin(pairs(s, 0))
        and rec["unique"] == 1568
        and rec["steps"] == 384
        and rec["batch"] == 64,
        "training population",
    )
    ptr = rec["pointer"]
    ref = pin(load(SRC / f"raw/dev{s}.json")["ptr"])
    need(
        ptr["operands"] == ptr["identical"] == 384
        and ptr["reference"] == ptr["replay"] == ref,
        "archived operands",
    )
    need(re.fullmatch("[0-9a-f]{64}", ptr["sha256"]), "pointer hash")
    models = rec["models"]
    same(set(models), set(HEADS), "head population")
    same(models["probe"], prior["models"]["probe"], "probe reproduction")
    same(
        models["zero"],
        dict(parameters=0, final=sha(ROOT / "prompts69.py")),
        "fixed zero",
    )
    same(ptr, prior["pointer"], "pointer weights")
    same(rec["training_tape"], sha(ROOT / tape_name(s, 0)), "train observations")
    same(len(rec["folds"]),4,"fold count")
    for f,fold in enumerate(rec["folds"]):
        need(fold["fold"]==f and fold["parameters"]==13831,"OOF budget")
    for name,n in zip(HEADS[2:],PARAMETERS[2:-1],strict=True):
        q = models[name]
        table=val["grid"][name]
        same([item["fit"]["l2"] for item in table],GRID[name],"L2 grid")
        win=min(table,key=lambda t:(t["validation"]["deficit"],-t["validation"]["points"]["original"]["labels"],-t["fit"]["l2"]))
        same(q,win["fit"],"selected fit")
        same(val["heads"][name],win["validation"],"selected validation")
        need(
            q["parameters"] == n
            and q["max_grad"] < 1e-6
            and 0 < q["last_loss"] < 5
            and 0 < q["iterations"] <= 500
            and 0 < q["active"] <= 3136,
            "fit contract",
        )
    same(set(entries), set(ARMS), "deployments")
    for j, a in enumerate(ARMS):
        name = MODEL[j]
        cut = val["heads"][name]["points"]["original"]["cut"] if j < 6 else None
        same(
            entries[a],
            dict(
                cut=cut,
                cut_sha=pin(cut),
                feasible=j == 6 or val["heads"][name]["feasible"] > 0,
                head=name,
                model_sha=models[name]["final"] if j < 6 else pin(GOLD),
            ),
            "deployment " + a,
        )
    same(entries["0a"]["cut"], [0.0, 0.0], "original zero")


def check_chronology(pr, lock, opening, worker):
    need(
        pr["registered_ns"]
        < worker["start_ns"]
        < lock["locked_ns"]
        < opening["opened_ns"]
        < worker["end_ns"],
        "chronology",
    )
    same(opening["batteries"], ["T1", "T2", "T3", "T4"], "quadruple opening")
    same(opening["lock"], sha(ROOT / "LOCK.json"), "lock seal")
    same(lock["validation"], sha(ROOT / "VALIDATION.json"), "validation seal")
    need(
        lock["registered"]
        == worker["registered"]
        == sha(ROOT / "PREREGISTRATION.json"),
        "registration seal",
    )
    need(
        lock["encoder"]
        == worker["encoder_open"]
        == worker["encoder_close"]
        == load(SRC / "MODELS.json")["models"]["instruct"]["fingerprint"],
        "encoder freeze",
    )


def cleanup(g):
    need(
        g["success"]
        and g["guard"]
        and g["offline"]
        and g["frozen"]
        and "RTX 3080" in g["device"],
        "guard",
    )
    need(
        g["exit_code"]
        == g["allocated_bytes"]
        == g["reserved_bytes"]
        == g["initial_bytes"]
        == g["WEIGHTS"]
        == 0
        and 0 <= g["post_mib"] < 50
        and g["end_ns"] < g["post_ns"],
        "cleanup",
    )


def source_contract(text):
    tree = ast.parse(text)
    defs = {f.name: f for f in ast.walk(tree) if isinstance(f, ast.FunctionDef)}
    for name, args in (("infer", "enc ptr nets ss arm"), ("nli", "enc ss vals")):
        fn = defs[name]
        same([a.arg for a in fn.args.args], args.split(), "inference interface")
        banned = "GOLD labels gold prior alias names pairs case targets load open rows".split()
        need(
            not set(banned).intersection(
                n.id for n in ast.walk(fn) if isinstance(n, ast.Name)
            ),
            "inference leakage",
        )
        need(
            not any(
                isinstance(n, ast.Attribute)
                and n.attr in ("generate", "past_key_values")
                for n in ast.walk(fn)
            ),
            "decoding loop",
        )
    flat = "".join(text.split())
    for pattern in (
        "enumerate(vals)ifop[2]]",
        "render(ss[j],vals[j][1])",
        "enc.net.embed_tokens.weight.index_select(0,enc.answer_ids)",
        "enc.layers(cuda(buf))",
        "enc.net.norm(",
        "nnf.linear(final.float(),weight)",
        "E.candidates(ptr,x,m)",
        "op=unpack(v)",
        "weight_decay=0.01",
        "net.adapt(*inputs)",
        "torch.nn.utils.clip_grad_norm_(net.parameters(),1.0)",
    ):
        need(pattern in flat, "source contract " + pattern)


def check_predictions(item, weights):
    _, op, sc = item
    if not op[2]:
        return
    def lse(*args):
        m=max(args)
        return m+math.log(sum(math.exp(v-m) for v in args))
    q=[x/5 for x in sc["q"]]
    for name,w in weights.items():
        for j,scores in enumerate(sc[name]):
            flags=[int(j>0),int(j==1),int(j==2)]
            if name=="gate":
                a,h,p,r,n=[(math.log1p(math.exp(w[k]))+.05)*q[k]+w[k+5] for k in range(5)]
                logits=[-lse(a,h,-p,r,n),-lse(a,h,-r),-lse(a,h,-n),lse(a,h,-lse(p,r,n))]
                v=[1]+flags
                params=w[10:]
            else:
                logits=[0.]*4
                v=q+[x/5 for x in sc["zero"][0]]+[D.bits(sc["ptr"][4])/50]+flags
                if name in ("oof","insample"):
                    v+=[x/10 for x in sc["probe"][0]]
                v.append(1.)
                params=w
            need(len(params)==4*len(v),"readout shape")
            for k,z in enumerate(scores):
                truth=logits[k]+math.fsum(x*params[4*i+k] for i,x in enumerate(v))
                need(math.isclose(z,truth,abs_tol=1e-11,rel_tol=1e-12),"prediction "+name)

def verify_tape(s, p, tape, weights=None):
    ss = texts(s, p) if p else list(dict.fromkeys(t["text"] for t in pairs(s, 0)))
    same(list(tape), ss, "raw text order")
    encoded = tokenizer().encode_batch(ss, add_special_tokens=False)
    for t, enc in zip(ss, encoded, strict=True):
        schema(tape[t], t, p == 0)
        if p:
            check_predictions(tape[t], weights)
        same(tape[t][0], len(enc.ids), "clause BPE")
        need(t[-1] in ".!?" and not re.search("[.!?\n]", t[:-1]), "clause reset")
    if p < 5:
        ref = restore(PREV / tape_name(s, p))
        same(list(tape), list(ref), "historical fixtures")
        for t, (n, op, sc) in tape.items():
            same([n, op], ref[t][:2], "historical pointer")
            same(sc["probe"], ref[t][2]["probe"], "historical logits")
            same(sc["ptr"], ref[t][2]["ptr"], "historical raw pointer")
    if p:
        need(not any(tape[t][1][2] for t in fillers(p)), "filler proposals")


def refit(s,params,tape,vt,val):
    oof=restore(f"oof_{s}.json.gz")
    train=pairs(s,0)
    rows=pairs(s,1)
    crossing(rows)
    saved={}
    needed={r["text"] for r in rows}
    for name in HEADS[:2]:
        same(independent_sweep(rows,values(rows,vt,name),name),val["heads"][name],"fixed validation "+name)
    for name in HEADS[2:]:
        for l2,entry in zip(GRID[name],val["grid"][name],strict=True):
            w,stats=fit(train,tape,name,l2,oof)
            same(stats,entry["fit"],"CPU fit "+name)
            independent_objective(name,w,stats,tape,train,oof)
            local={t:[n,op,dict(sc)] for t,(n,op,sc) in vt.items() if t in needed}
            score(local.values(),w,name)
            for item in local.values():
                check_predictions(item,{name:w})
            result=independent_sweep(rows,values(rows,local,name),name)
            same(result,entry["validation"],"independent L2 sweep "+name)
            if l2==params["models"][name]["l2"]:
                same(stats,params["models"][name],"refit "+name)
                saved[name]=w
                same(result,independent_sweep(rows,values(rows,vt,name),name),"stored margin scores")
    same(set(saved),set(HEADS[2:]),"missing fit")
    return saved

def independent_objective(name,w,stats,tape,train,oof):
    # Independent flattened conjunction, reference labels and numerical stationarity.
    from scipy.special import logsumexp
    from scipy.optimize._numdiff import approx_derivative
    features=[]
    labels=[]
    for row in train:
        _,op,sc=tape[row["text"]]
        if not op[2]:
            continue
        state=point(row["prior"],op)
        v=[x/5 for x in sc["q"]]
        flags=[state!=0,state==1,state==2]
        if name=="gate":
            v+=[1]+flags
        else:
            v+=[x/5 for x in sc["zero"][0]]+[D.bits(sc["ptr"][4])/50]+flags
            if name in ("oof","insample"):
                v+=[x/10 for x in (oof[row["text"]] if name=="oof" else sc["probe"][0])]
            v.append(1)
        features.append(v)
        labels.append(GOLD[row["cls"]])
    x=np.asarray(features)
    labels=np.array(labels)
    def objective(z):
        if name=="gate":
            a,h,p,r,n=(x[:,:5]*(.05+np.log1p(np.exp(z[:5])))+z[5:10]).T
            def lse(*args):
                return logsumexp(np.stack(args),axis=0)
            q=np.array([-lse(a,h,-p,r,n),-lse(a,h,-r),-lse(a,h,-n),lse(a,h,-lse(p,r,n))]).T
            logits=q+x[:,5:]@z[10:].reshape(4,4)
        else:
            logits=x@z.reshape(-1,4)
        return (logsumexp(logits,axis=1)-logits[np.arange(len(x)),labels]).sum()/len(train)+stats["l2"]*np.square(z).sum()
    z=np.array(w)
    need(abs(objective(z)-stats["last_loss"])<1e-11,"train objective")
    need(abs(approx_derivative(objective,z)).max()<1.1e-6,"independent stationarity")
