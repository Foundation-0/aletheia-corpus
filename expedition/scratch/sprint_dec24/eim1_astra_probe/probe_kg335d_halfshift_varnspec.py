"""KG-335D. Local CPU only. Run with Python -I -B and CUDA_VISIBLE_DEVICES=""."""
import ast
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
import hashlib
import io
import itertools
import json
import math
import statistics
import os
from pathlib import Path
import random
import runpy
import sys
import tempfile
import tokenize

os.environ["CUDA_VISIBLE_DEVICES"] = ""
import torch
from torch import nn
from torch.nn import functional as fn

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CS = ROOT / "phase1_modal_crystalspec"
STAGE = ROOT / "probe_kg335_eim1_temporal_register.py"
DRAFTER = CS / "w4_manifold_drafter.py"
STEPS, BATCH, TEST = 600, 48, 2048
SEEDS = (33501, 33502, 33503)
TASKS = ("induction", "code", "fresh_rule", "fresh_null")
ARMS = ("std", "shift", "std_ptr", "shift_ptr", "perhead", "perhead_ptr")


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def setup():
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.set_default_device("cpu")
    check(os.environ["CUDA_VISIBLE_DEVICES"] == "" and not torch.cuda.is_initialized(), "CPU only")
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))),
          "R4 violation")


def batch(n, task, g):
    # Mode id + 20 history tokens + cue + four reference continuations.
    pool = torch.rand(n, 48, generator=g).argsort(1)
    mode = torch.full((n, 1), 56 + task)
    history = pool[:, :20]
    if task == 0:
        start = torch.randint(16, (n, 1), generator=g)
        answer = history.gather(1, start + torch.arange(5))
    elif task == 1:
        # Four statements: name = function argument ;  (small shared function set).
        block = history.clone().view(n, 4, 5)
        block[:, :, 1] = 48
        block[:, :, 2] = 49 + torch.randint(4, (n, 4), generator=g)
        block[:, :, 4] = 53
        history = block.flatten(1)
        start = torch.randint(4, (n, 1), generator=g) * 5
        answer = history.gather(1, start + torch.arange(5))
    elif task == 2:
        # A learnable no-copy law. Keep all answer tokens out of the history.
        answer = (pool[:, :1] + 7 * torch.arange(5)) % 48
        ok = (pool[:, :, None] != answer[:, None, :]).all(-1)
        history = pool[ok].view(n, 43)[:, :20]
    else:
        answer = pool[:, 20:25]
    return torch.cat([mode, history, answer], dim=1)


class Draft(nn.Module):
    """One block. Share attention scores with the output pointer to match budgets."""
    def __init__(self, arm):
        super().__init__()
        self.shift = arm.startswith("shift")
        self.perhead = arm.startswith("perhead")
        self.pointer = arm.endswith("ptr")
        self.emb = nn.Embedding(60, 64)
        self.pos = nn.Parameter(torch.randn(25, 64) * .1)
        self.qkv = nn.Linear(64, 192, bias=False)
        self.mix = nn.Linear(64, 64, bias=False)
        self.ff = nn.Sequential(nn.Linear(64, 128), nn.GELU(), nn.Linear(128, 64))
        self.out = nn.Linear(64, 60)

    def forward(self, ids, queries=4):
        b, t = ids.shape
        x = self.emb(ids) + self.pos[:t]
        q, raw, v = self.qkv(fn.layer_norm(x, (64,))).chunk(3, -1)
        key = (torch.cat((fn.pad(raw[:, :-1, :32], (0, 0, 1, 0)), raw[:, :, 32:]), -1)
               if self.shift else raw)
        if self.perhead:
            parts = raw.reshape(b,t,2,32)
            prev = fn.pad(parts[:, :-1, :, :16], (0,0,0,0,1,0))
            key = torch.cat((prev, parts[:, :, :, 16:]), -1).reshape(b,t,64)
        def heads(z):
            return z.reshape(b, -1, 2, 32).transpose(1, 2)
        score = heads(q[:, -queries:]) @ heads(key).transpose(-2, -1) / math.sqrt(32)
        mask = torch.ones(queries, t, dtype=torch.bool).triu(t - queries + 1)
        score = score.masked_fill(mask, -torch.inf)
        att = score.softmax(-1) @ heads(v)
        h = x[:, -queries:] + self.mix(att.transpose(1, 2).reshape(b, queries, 64))
        h = h + self.ff(fn.layer_norm(h, (64,)))
        logits = self.out(fn.layer_norm(h, (64,)))
        if not self.pointer:
            return logits.log_softmax(-1)
        joint = torch.cat((logits, score[:, 0]), -1).softmax(-1)
        prob = joint[:, :, :60].scatter_add(2, ids[:, None].expand(-1, queries, -1),
                                            joint[:, :, 60:])
        return prob.clamp_min(1e-35).log()


@torch.no_grad()
def evaluate(model, data):
    # Only a matching prefix can be accepted. Cross-check with free-running generation.
    lp = model(data[:, :-1])
    gold = data[:, -4:]
    check(torch.isfinite(lp).all() and (lp.exp().sum(-1)-1).abs().max() < 1e-5, "bad distribution")
    hits = lp.argmax(-1).eq(gold)
    lengths = hits.long().cumprod(1).sum(1)
    ctx = data[:, :-4]
    for j in range(4):
        pred = model(ctx, 1).squeeze(1).argmax(-1, keepdim=True)
        ctx = torch.cat([ctx, pred], 1)
    free = ctx[:, -4:].eq(gold).long().cumprod(1).sum(1)
    check(torch.equal(free, lengths), "prefix mismatch or future leak")
    nll = -lp.gather(-1, gold[..., None]).double().squeeze(-1)
    return dict(n=len(data), correct_by_step=hits.sum(0).tolist(),
                accuracy=hits.double().mean().item(), first_accuracy=hits[:, 0].double().mean().item(),
                mean_nll=nll.mean().item(), first_nll=nll[:, 0].mean().item(),
                accepted_hist=lengths.bincount(minlength=5).tolist(),
                accepted_q=str(F(int(lengths.sum()), len(data))),
                tau=1+lengths.double().mean().item())


@torch.no_grad()
def rank_counts(model, data):
    lp = model(data[:, :-1], 4)
    ranks = lp.argsort(dim=-1, descending=True, stable=True).argsort(-1)
    ref = ranks.gather(-1, data[:, -4:, None]).squeeze(-1)
    counts = Counter({"": len(data)})
    for row in ref.tolist():
        word = ""
        for rank in row:
            if rank >= 2:
                break
            word += str(rank)
            counts[word] += 1
    return counts


def experiment():
    learned = [Counter(), Counter()]
    calibration = batch(TEST, 1, torch.Generator().manual_seed(337789))
    test = [batch(TEST, j, torch.Generator().manual_seed(335700+j)) for j in range(4)]
    runs = []
    for seed in SEEDS:
        rng = torch.Generator().manual_seed(seed+10000)
        train = [torch.cat([batch(BATCH//4, j, rng) for j in range(4)]) for _ in range(STEPS)]
        initial = []
        for arm in ARMS:
            torch.manual_seed(seed)
            model = Draft(arm)
            initial.append(sha(b"".join(p.detach().numpy().tobytes() for p in model.parameters())))
            check(len(set(initial)) == 1, "unmatched initialization")
            opt = torch.optim.AdamW(model.parameters(), lr=.003, weight_decay=.01, foreach=False)
            for data in train:
                opt.zero_grad(set_to_none=True)
                lp = model(data[:, :-1])
                loss = -lp.gather(-1, data[:, -4:, None]).mean()
                loss.backward()
                nn.utils.clip_grad_norm_(model.parameters(), 1., error_if_nonfinite=True)
                opt.step()
            model.eval()
            metrics = {task: evaluate(model, d) for task, d in zip(TASKS, test)}
            if arm == "shift_ptr":
                for totals, data in zip(learned, (calibration, test[1])):
                    totals.update(rank_counts(model, data))
            print(seed, arm, [round(m["tau"], 4) for m in metrics.values()], flush=True)
            runs.append(dict(seed=seed, arm=arm, params=sum(p.numel() for p in model.parameters()),
                             init=initial[-1], metrics=metrics))
    check(len(set(r["params"] for r in runs)) == 1, "unmatched count")
    means = {task: {arm: {key: statistics.mean(r["metrics"][task][key] for r in runs
             if r["arm"] == arm) for key in ("accuracy","first_accuracy","mean_nll","first_nll","tau")}
             for arm in ARMS} for task in TASKS}
    return dict(runs=runs, means=means, learned_code_rank_counts=learned, steps=STEPS, batch=BATCH, test_per_task=TEST, torch=str(torch.__version__),
                test_hashes=[sha(x.numpy().tobytes()) for x in test])


def dump(obj):
    return json.dumps(obj, indent=2, allow_nan=False, sort_keys=True) + "\n"



# A word in {0,1}* denotes a string of top-two ranks. Missing mass exits the tree.
WORDS = [""] + ["".join(w) for d in range(1, 6) for w in itertools.product("01", repeat=d)]
KS = (2, 3, 4, 8)


def code_tokens(path):
    return [t.string for t in tokenize.generate_tokens(io.StringIO(path.read_text()).readline)
            if t.type in (tokenize.NAME, tokenize.NUMBER, tokenize.OP)]


def empirical():
    train = code_tokens(DRAFTER)
    held = code_tokens(STAGE)
    counts = defaultdict(Counter)
    for a, b in zip(train, train[1:]):
        counts[a][b] += 1
    base = Counter(train)
    # One pseudo-observation distributed according to the unigram base measure.
    def choices(a):
        row = counts[a]
        keys = sorted(set(row) | set(x for x, _ in base.most_common(2)),
                      key=lambda x: (-row[x], -base[x], x))[:2]
        return [(x, (row[x] + F(base[x], len(train)))/(row.total()+1)) for x in keys]
    seen = Counter(held[:-5])
    table = {s: choices(s) for s in set(train) | set(held)}
    n = seen.total()
    reach = Counter({"": n})
    for i in range(n):
        w = ""
        for j in range(i, i+5):
            ranks = [x for x, _ in table[held[j]]]
            if held[j+1] not in ranks:
                break
            w += str(ranks.index(held[j+1]))
            reach[w] += 1
    # Fixed rank tree shared across held-out roots. No reference lookahead in draft weights.
    q = Counter()
    for start, freq in seen.items():
        states = {"": (start, F(freq, n))}
        for w in WORDS:
            tok, mass = states[w]
            q[w] += mass
            if len(w) < 5:
                for i, (child, cond) in enumerate(table[tok]):
                    states[w+str(i)] = (child, mass*cond)
    return dict(q), {w: F(reach[w], n) for w in WORDS}, dict(train=len(train), roots=n)


def distribution(power):
    z = sum(F(1, i**power) for i in range(1, 33))
    return {w: F(1, 2**(power*w.count("1")))/z**len(w) for w in WORDS}


def dp(weights, depth, budget, cost):
    # Exact spend -> (objective including root, chosen words). Merge optional subtrees.
    def solve(w):
        tab = {cost(w): (weights[w], (w,))}
        if len(w) < depth:
            for side in "01":
                child = solve(w+side)
                nxt = dict(tab)
                for i, (a, left) in tab.items():
                    for j, (b, right) in child.items():
                        if i+j <= budget and (i+j not in nxt or a+b > nxt[i+j][0]):
                            nxt[i+j] = (a+b, left+right)
                tab = nxt
        return tab
    return solve("")


def rate_record(words, truth, k, slope, pad=None):
    s = set(words)
    check("" in s and all(w[:-1] in s for w in s) and len(s) <= 16, "invalid prefix tree")
    m, d = len(s), max(map(len, s))
    t = k + (pad if pad is not None else d) + (m-1)*slope
    e = sum(truth[w] for w in s)
    return dict(M=m, depth=d, E=str(e), T=str(t), rate_q=str(e/t), rate=float(e/t),
                words=sorted(s, key=lambda w: (len(w), w)))


def tree_case(q, p, k):
    for dist in (p, q):
        check(dist[""] == 1 and all(dist[w] >= dist[w+"0"]+dist[w+"1"] >= 0
              for w in WORDS if len(w)<5) and min(dist.values()) >= 0, "invalid path mass")
    def priority(w):
        return (w.count("0")+k*w.count("1"), -q[w], len(w), w)
    orders = {"symmetric": WORDS, "varn": sorted(WORDS, key=priority),
              "greedy": sorted(WORDS, key=lambda w: (-q[w], len(w), w)),
              "oracle": sorted(WORDS, key=lambda w: (-p[w], len(w), w))}
    # All receive a 15-row, five-level reservation. Symmetric uses the full binary depth-3 tree.
    iso = {name: rate_record(order[:15], p, k, F(1,16), pad=5) for name, order in orders.items()}
    # Each method may retune depth cap and M. Evaluate with actual depth, charging no unused levels.
    candidates = defaultdict(set)
    for depth in range(6):
        tab = dp(p, depth, 15, lambda w: int(bool(w)))
        for name, order in orders.items():
            allowed = [w for w in order if len(w) <= depth]
            for m in range(1, min(len(allowed), 16)+1):
                if name == "symmetric" and m not in (1, 3, 7, 15):
                    continue
                s = tuple(allowed[:m])
                if name == "oracle":
                    check(tab[m-1][0] == sum(p[w] for w in s), "unit DP disagreement")
                candidates[name].add(s)
    def tune(slope, eval_p):
        out = {}
        for name, sets in candidates.items():
            # "oracle" can only be tuned using gold masses.
            fit = p if name == "oracle" else eval_p
            def score(s):
                return (sum(fit[w] for w in s)/(k+max(map(len,s))+(len(s)-1)*slope),
                        -len(s), -max(map(len,s)), s)
            out[name] = rate_record(max(sets,key=score), p, k, slope)
        check(all(F(x["rate_q"]) <= F(out["oracle"]["rate_q"]) for x in out.values()),
              "oracle dominated")
        return out
    # Real unequal additive node costs are a different problem. Test that DP separately.
    def cost(w):
        return 0 if not w else (1 if w[-1]=="0" else k)
    additive = dp(p, 5, 15, cost)
    best = max(additive, key=lambda b: (additive[b][0], -b))
    picks = {}
    for name, order in orders.items():
        s, spent = set(), 0
        for w in order:
            if (not w or w[:-1] in s) and spent+cost(w)<=15:
                spent += cost(w)
                s.add(w)
        value = sum(p[w] for w in s)
        check(value <= additive[best][0], "weighted DP dominated")
        picks[name+"_scan"] = dict(value=str(value), spend=spent)
    picks["dp"] = dict(value=str(additive[best][0]), spend=best, words=additive[best][1])
    return dict(reserved=iso, tuned_flat=tune(F(0),p), tuned=tune(F(1,16),p),
                draft_tuned=tune(F(1,16),q), additive_budget=picks)


def trees(learned):
    q, p, metadata = empirical()
    z1, z2 = distribution(1), distribution(2)
    profiles = {"zipf1": (z1,z1), "zipf2": (z2,z2), "python": (q,p)}
    # The learned four-step code task has a hard stop after four edges.
    profiles["learned_code"] = tuple({w:F(c[w],c[""]) for w in WORDS} for c in learned)
    out = {}
    for name,(q,p) in profiles.items():
        out[name] = dict(masses={w:[str(q[w]),str(p[w])] for w in WORDS},
                         cases={str(k):tree_case(q,p,k) for k in KS})
    # Independent exhaustive check over all 676 subtrees at depth three.
    lib = runpy.run_path(str(CS/"weighted_tree_stopping_exact.py"))
    small = WORDS[:15]
    tree = lib["Tree"]([None]+[small.index(w[:-1]) for w in small[1:]],
                       [1]+[z2[w]/z2[w[:-1]] for w in small[1:]])
    subtrees = lib["rooted_subtrees"](tree)
    check(len(subtrees)==676, "wrong enumeration")
    for k in KS:
        def cost(w):
            return 0 if not w else (1 if w[-1]=="0" else k)
        tab = dp(z2, 3, 15, cost)
        brute = {}
        for s in subtrees:
            b = sum(cost(small[i]) for i in s)
            if b <= 15:
                brute[b] = max(brute.get(b,0), sum(tree.R[i] for i in s))
        check(brute == {b:v[0] for b,v in tab.items()}, "brute force DP mismatch")
    return dict(profiles=out, code=metadata, brute_subtrees=len(subtrees))


def replay(grid, order, gap, workload, policy):
    # Each trace entry stands for one atomic request step, or a chunk under the mixed model.
    # All times are integer model units. A wave completes all its rows together.
    streams = [deque() for _ in grid[0]]
    groups = defaultdict(list)
    for i, row in enumerate(grid):
        for c, m in enumerate(row):
            rank = 0
            for j, bit in enumerate(order):
                if m & (1 << bit):
                    tick = 8*i+j
                    kv = (1 << (c%4)) if workload != "fixed" else 0
                    pre = (workload in ("mixed", "stall") and (tick+7*c)%17 == 0)
                    item = (tick*gap, c, kv, int(pre))
                    streams[c].append(item)
                    key = (i, rank) if policy=="window" else (tick, 0)
                    groups[key].append(item)
                    rank += 1
    now = busy = waves = mixed = 0
    latency, decodes = [], []
    def issue(items, floor):
        nonlocal now, busy, waves, mixed
        check(0<len(items)<=16 and len({x[1] for x in items})==len(items), "invalid tile")
        now = max(now, floor)
        for x in items:
            check(x == streams[x[1]].popleft() and x[0]<=now, "order/release violation")
        npre = sum(x[3] for x in items)
        both = int(0 < npre < len(items))
        cost = 4 + max(x[2] for x in items) + 20*int(npre>0) + 40*both*(workload=="stall")
        mixed += both
        busy += cost
        now += cost
        waves += 1
        for release, _, _, pre in items:
            latency.append(now-release)
            if not pre:
                decodes.append(now-release)
    if policy in ("online", "split"):
        while any(streams):
            heads = sorted(s[0] for s in streams if s)
            now = max(now, heads[0][0])
            ready = [x for x in heads if x[0]<=now and
                     (policy=="online" or x[3]==heads[0][3])]
            issue(ready[:16], now)
    else:
        for (i,_), group in sorted(groups.items()):
            floor = ((8*i+7) if policy=="window" else i)*gap
            for j in range(0, len(group), 16):
                issue(group[j:j+16], floor)
    check(len(latency)==1038 and not any(streams), "event conservation")
    return dict(waves=waves, busy=busy, finish=now, mixed=mixed,
                mean_response_q=str(F(sum(latency),len(latency))),
                p99_decode=sorted(decodes)[math.ceil(.99*len(decodes))-1])


def audit():
    src = runpy.run_path(str(STAGE))
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp)/"stage.json"
        src["main"].__globals__["OUT_JSON_PATH"] = target
        check(src["main"]()==0 and target.read_bytes()==(ROOT/"KG335_STAGE1_VERDICT.json").read_bytes(),
              "stage replay differs")
    grid = src["validate_raster_geometry"](src["extract_verbatim_braille_raster"](
        src["RAW_PORTAL_PATH"]))["masks_grid"]
    # Independent prefix-code round trip with lexicographic rank of the nonzero masks.
    classes = {w: [m for m in range(256) if m.bit_count()==w] for w in range(1,9)}
    def binary(x,n):
        return format(x, "0%db"%n) if n else ""
    def encode(m):
        w = m.bit_count()
        return binary(w-1,3) + binary(classes[w].index(m),(len(classes[w])-1).bit_length())
    bits = "".join(str(int(any(row))) for row in grid)
    bits += "".join("".join(str(int(bool(m))) for m in row) +
                    "".join(encode(m) for m in row if m) for row in grid if any(row))
    stream = iter(bits)
    def take(n):
        return int("".join(next(stream) for _ in range(n)),2) if n else 0
    def decode():
        cls = classes[take(3)+1]
        return cls[take((len(cls)-1).bit_length())]
    flags = [take(1) for _ in grid]
    restored = [[decode() if flag else 0 for flag in [take(1) for _ in row]]
                if on else [0]*len(row) for on,row in zip(flags,grid)]
    check(restored==grid and next(stream,None) is None and len(bits)==6867, "codec")
    small = src["compute_coding_costs"]([[0]*20]+[[255]*20 for _ in range(7)])
    check(not small["above_crossover"] and small["bits_total"]["tbr8_skip"]==1268, "threshold")
    # Null preserving each row's event count, randomizing only within that row.
    null = []
    for seed in range(33500,33600):
        rng = random.Random(seed)
        rows = []
        for row in grid:
            r = [0]*20
            for x in rng.sample(range(160),sum(m.bit_count() for m in row)):
                r[x//8] |= 1 << (x%8)
            rows.append(r)
        null.append(src["compute_coding_costs"](rows)["bits_total"]["tbr8_skip"])
    sim = {f"{w}_{gap}": {policy:replay(grid, src["ORDER_ROW_MAJOR"], gap, w, policy)
                            for policy in ("tick","window","online","split")}
           for gap in (1,8,64) for w in ("fixed","kv","mixed","stall")}
    check(sim["fixed_64"]["window"]["waves"]==256 and sim["fixed_64"]["tick"]["waves"]==534,
          "unexpected stage counts")
    optimum = sum(max(max(m.bit_count() for m in row),
                      (sum(m.bit_count() for m in row)+15)//16) for row in grid)
    return dict(stage_sha=sha((ROOT/"KG335_STAGE1_VERDICT.json").read_bytes()),
                weighted_sha_ascii=sha(bits.encode()), crossover_witness=small["bits_total"],
                enumerative_bits=(math.comb(20640,1038)-1).bit_length(),
                row_null=dict(mean=str(F(sum(null),100)), minimum=min(null), wins=sum(x>7737 for x in null)),
                offline_optimal_per_window_sum=optimum, serving=sim)


def main():
    setup()
    inputs = [STAGE, DRAFTER, ROOT/"eim1_portal_raw.md", ROOT/"EIM1_PORTAL_EXCAVATION.md",
              ROOT/"KG335_STAGE1_VERDICT.json", CS/"weighted_tree_stopping_exact.py"]
    training = experiment()
    out = {"gate":"KG-335D", "cloud_usd":"0.00", "device":"cpu", "python":sys.version.split()[0],
           "inputs":{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in inputs},
           "audit":audit(), "trees":trees(training["learned_code_rank_counts"]), "training":training}
    check(not torch.cuda.is_initialized(), "CUDA initialization")
    dest = Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"KG335D_RESULTS.json"
    dest.write_text(dump(out))
    print(dest.name, sha(dest.read_bytes()))


if __name__=="__main__":
    main()
