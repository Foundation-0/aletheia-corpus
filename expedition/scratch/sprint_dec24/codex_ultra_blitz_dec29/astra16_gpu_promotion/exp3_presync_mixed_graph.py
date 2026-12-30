"""Typed host headers and a single padded GPU slab per batch."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from torch.nn import functional as F

from common import STEPS, digest, filehash, need, read
from graph_fixture import PRODUCT, best, fixtures, text_rows
from nvml_meter import cleanup, run, torch
from study import configure, data_for, state_sha, tensor_sha, train

BLOCKS = 8
CALLS = 80
REPEATS = 36


def pack(rows, device):
    headers = []
    width = max(map(len, rows))
    for row in rows:
        cue = row[0]
        if cue == 259:
            need(len(row) == 65 and all(0 <= t < 256 for t in row[1:]), "text schema")
            stride = 0
        else:
            need(cue in (256, 257, 258) and row[-1] == 600 and len(row) > 6, "cue")
            stride = 4 if row[6] < 256 else 3
            need((len(row) - 4) % stride == 0, "record width")
            if stride == 4:
                need(all(0 <= t < 256 for t in row[6:-1:4]), "interleave")
            need(
                all(
                    260 <= v < 326
                    for v in row[1:3] + row[3:-1:stride] + row[4:-1:stride]
                ),
                "node",
            )
            need(
                all(
                    (340 <= w < 364 if cue == 258 else 341 <= w <= 595)
                    for w in row[5:-1:stride]
                ),
                "weight",
            )
        headers.append((cue, len(row), stride))
    slab = torch.tensor([r + [-1] * (width - len(r)) for r in rows], device=device)
    return tuple(headers), slab


def execute(ids, cue, stride, group):
    s, t = ids[:, 1] - 260, ids[:, 2] - 260
    u, v, w = ids[:, 3:-1].reshape(len(ids), -1, stride)[:, :, :3].unbind(-1)
    u, v, w = u - 260, v - 260, w - 340
    n = len(ids)
    row = torch.arange(n, device=ids.device)
    good = (ids[:, 0] == cue) & (ids[:, -1] == 600)
    if cue == 258:
        nxt = ids.new_full((n, 66), -1).scatter_(1, u, v)
        label = ids.new_zeros(n, 66).scatter_(1, u, w)
        seen = ids.new_zeros(n, 66)
        cur = s
        p = torch.zeros_like(s)
        history = []
        for _ in range(u.size(1)):
            good = good & (cur >= 0) & (seen[row, cur] == 0)
            seen[row, cur] = 1
            k = label[row, cur]
            history.append(k)
            p = group[0][p, k]
            cur = nxt[row, cur]
        good = good & (cur == t) & (seen.gather(1, u) == 1).all(1) & (seen[row, t] == 0)
        check = p
        for k in reversed(history):
            check = group[0][check, group[1][k]]
        witness = F.pad(torch.stack(history, 1), (0, 66 - len(history)), value=-1)
        return p, good & (check == 0), witness
    if cue == 256:
        w = torch.ones_like(w)
    inf = 1000000
    dist = ids.new_full((n, 66), inf)
    dist[row, s] = 0
    for _ in range(u.size(1)):
        proposal = dist.gather(1, u) + w
        dist.scatter_reduce_(1, v, proposal, "amin", include_self=True)
    bound = dist.gather(1, u) + w
    dest = dist.gather(1, v)
    tight = ids.new_zeros(dist.shape).scatter_reduce_(
        1, v, (bound == dest).long(), "amax"
    )
    tight[row, s] = 1
    good = (
        good
        & (w > 0).all(1)
        & (dest <= bound).all(1)
        & ((dist == inf) | (tight == 1)).all(1)
        & (dist[row, s] == 0)
    )
    value = dist[row, t]
    return ((value < inf).long() if cue == 256 else value), good, dist


def dispatch(model, batch, group):
    headers, slab = batch
    # No CUDA scalar reads or device-side cue reductions.
    if all(h[0] == 259 for h in headers):
        return model.logits(slab[:, 1:65]), None, None, None
    buckets = {}
    for i, h in enumerate(headers):
        buckets.setdefault(h, []).append(i)
    n = len(headers)
    answers = slab.new_full((n,), -1)
    verified = slab.new_zeros(n, dtype=torch.bool)
    evidence = slab.new_full((n, 66), -1)
    logits = None
    for (cue, size, stride), indices in buckets.items():
        loc = torch.tensor(indices, dtype=torch.long, pin_memory=slab.is_cuda).to(
            slab.device, non_blocking=True
        )
        ids = slab.index_select(0, loc)[:, :size]
        if cue == 259:
            text = model.logits(ids[:, 1:])
            logits = text.new_zeros(n, 64, 256).index_copy_(0, loc, text)
        else:
            a, ok, proof = execute(ids, cue, stride, group)
            answers.index_copy_(0, loc, torch.where(ok, a, -1))
            verified.index_copy_(0, loc, ok)
            evidence.index_copy_(0, loc, proof)
    return logits, answers, verified, evidence


def table(device):
    product = torch.tensor(PRODUCT, device=device)
    return product, (product == 0).long().argmax(1)


def check_logits(x, y):
    need(torch.isfinite(x).all().item(), "nonfinite logits")
    ref, actual = tensor_sha(x), tensor_sha(y)
    need(ref == actual and torch.equal(x, y), "logit corruption")
    return dict(standalone=ref, routed=actual, values=x.numel())


@torch.no_grad()
def evaluate(board, model, windows, seed):
    group = table("cuda")
    rows = text_rows(windows)
    text = rows["wiki"] + rows["python"]
    batches = [
        pack([[259] + r[:64] for r in text[i : i + 32]], "cuda")
        for i in range(0, len(text), 32)
    ]
    pure = []
    for batch in batches:
        ref = model.logits(batch[1][:, 1:])
        pure.append(check_logits(ref, dispatch(model, batch, group)[0]))
    times = {"standalone": [], "routed": []}
    for i in range(BLOCKS):
        for arm in list(times) if i % 2 == 0 else list(times)[::-1]:

            def loop():
                for j in range(CALLS):
                    b = batches[j % len(batches)]
                    if arm == "routed":
                        dispatch(model, b, group)
                    else:
                        model.logits(b[1][:, 1:])

            _, m = board.measure(f"{seed}/{arm}/{i}", CALLS * 32 * 64, loop)
            times[arm].append(m["wall_s"])
    result = []
    for mixed in (False, True):
        cases = [
            (h, mode, rows, order, meta, pack(rows, "cuda"))
            for h, mode, rows, order, meta in fixtures(seed, windows)
            if mixed == (mode == "S_mixed_batch")
        ]

        def graph():
            out = []
            for _ in range(REPEATS):
                out = [dispatch(model, item[-1], group) for item in cases]
            return out

        tokens = sum(sum(map(len, item[2])) for item in cases) * REPEATS
        label = "mixed" if mixed else "structured"
        outputs, _ = board.measure(f"{seed}/{label}", tokens, graph)
        for (h, mode, rows, order, meta, batch), (x, a, ok, proof) in zip(
            cases, outputs
        ):
            text_indices = [i for i, v in enumerate(order) if v >= 96]
            bitwise = None
            if mixed:
                need(len(text_indices) == len(rows) // 2 == 96, "50/50")
                standalone = model.logits(
                    torch.tensor([rows[i][1:] for i in text_indices], device="cuda")
                )
                bitwise = check_logits(standalone, x[text_indices])
                need(
                    (a[text_indices] == -1).all().item()
                    and not ok[text_indices].any().item(),
                    "route overlap",
                )
            loc = [order.index(i) for i in range(96)]
            pred = a[loc].tolist()
            flags = ok[loc].tolist()
            witnesses = proof[loc].tolist()
            for j, m in enumerate(meta):
                sl = slice(j * 32, j * 32 + 32)
                m.update(pred=pred[sl], verified=flags[sl], witness=witnesses[sl])
            result.append(
                dict(
                    depth=h,
                    mode=mode,
                    slab=digest(rows),
                    order=order,
                    bitwise=bitwise,
                    cells=meta,
                )
            )
    return dict(pure=pure, times=times, batches=result)


def study(board, pre):
    configure()
    meta = read("STAGE1_VERDICT.json")["runs"]["E1"]
    need(
        meta["cleanup_bytes"] == 0 and filehash("E1.json") == meta["result"],
        "E1 receipt",
    )
    records = read("E1.json")
    arm = best(records)
    windows = read("windows.json")
    output = []
    for seed in pre["seeds"]:
        data, pin = data_for(seed, True)
        ref = next(r for r in records if r["seed"] == seed and r["arm"] == arm)
        model, losses, solves = train(seed, arm, "wave", data, STEPS)
        sha = state_sha(model)
        need(
            pin == ref["data_sha"]
            and sha == ref["state_sha"]
            and losses == ref["losses"]
            and solves == ref["train"],
            "E1 replay",
        )
        del data
        cleanup()
        # Integer min/max reductions are exact even when atomics are scheduled
        # differently. The logit checks independently enforce byte equality.
        torch.use_deterministic_algorithms(False)
        ev = evaluate(board, model, windows, seed)
        torch.use_deterministic_algorithms(True)
        output.append(dict(seed=seed, arm=arm, state_sha=sha, **ev))
        print(seed, arm, {k: sum(v) for k, v in ev["times"].items()}, flush=True)
        del model
        cleanup()
    return output


if __name__ == "__main__":
    run("E3", study)
