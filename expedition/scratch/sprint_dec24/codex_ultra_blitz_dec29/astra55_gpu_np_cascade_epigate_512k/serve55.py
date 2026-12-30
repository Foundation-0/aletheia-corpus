"""Token-exact paired prefill benchmark. Inputs prepared once, no model evaluation cached."""

from core55 import *
from fixtures48 import *


def prepare(enc, ss, lens):
    groups = []
    h = hashlib.sha256()
    for i in range(0, len(ss), WINDOW):
        part = ss[i : i + WINDOW]
        es = enc.encode(part)
        check([lens[s] for s in part] == [len(e.ids) for e in es], "token counts")
        h.update(np.array([x for e in es for x in e.ids], dtype="<i8").tobytes())
        groups.append((part, list(batches(part, es))))
    return groups, h.hexdigest()


def serving_features(enc, p, groups, n):
    # Reuse features from this prefill only. No cross-clause or cross-run memoization.
    out = [None] * n
    for js, (a, b, c, d) in groups:
        x = enc.embed(cuda(a), cuda(b), True)
        meta = cuda(c)
        cand = candidates(p["ptr"], x, meta)[: len(js)].tolist()
        ops = [operand(v, p["threshold"]) for v in cand]
        take = [i for i, op in enumerate(ops) if op[2]]
        for j, op in zip(js, ops, strict=True):
            out[j] = (op, None, None)
        if take:
            mask = meta[:, :, 2] > 0
            head = p["fact"] if p["arm"] in (PURE, HYBRID) else p["mix"]
            first = head(x, mask)[take].tolist()
            if p["arm"] == HYBRID:
                states = x[take, :3].cpu()
                masks = mask[take].cpu()
            for k, i in enumerate(take):
                aux = (states[k], masks[k]) if p["arm"] == HYBRID else None
                out[js[i]] = (ops[i], first[k], aux)
            del mask
        del x, meta
    return out


def complete(enc, p, items):
    arm = p["arm"]
    w = p["w"]
    if arm in (CTRL, NP):
        ps = enc.score([THREE.format(clause=s) for s, _, _, _ in items])
        for (_, l, _, ev), z in zip(items, ps, strict=True):
            ev[4] = decision(arm, hybrid(z, l), w)
        return
    f = (
        enc.score([FACT.format(clause=s) for s, _, _, _ in items], "AN")
        if arm == HYBRID
        else [None] * len(items)
    )
    passed = [x for x, z in zip(items, f, strict=True) if fact(arm, x[1], z, w) >= w["f"]]
    if not passed:
        return
    t = enc.score([TIME.format(clause=s) for s, _, _, _ in passed], "AR")
    h = [None] * len(passed)
    if arm == HYBRID:
        for k in sorted({len(a[1]) for _, _, a, _ in passed}):
            ix = [i for i, (_, _, a, _) in enumerate(passed) if len(a[1]) == k]
            a, b = zip(*(passed[i][2] for i in ix))
            z = p["time"](torch.stack(a).cuda(), torch.stack(b).cuda()).tolist()
            for i, v in zip(ix, z, strict=True):
                h[i] = v
    for (_, _, _, ev), u, v in zip(passed, h, t, strict=True):
        ev[4] = 0 if temporal(arm, u, v, w) >= w["a"] else 2


def evaluate(enc, chunks, p):
    state = empty(1) if p else None
    proposals = 0
    prompt_ns = 0
    initial = enc.calls
    events = []
    pending = []
    tape = hashlib.sha256()

    def flush():
        nonlocal prompt_ns
        if pending:
            t0 = time.monotonic_ns()
            complete(enc, p, pending)
            prompt_ns += time.monotonic_ns() - t0
            pending.clear()
        if events:
            tape.update(np.asarray(events, dtype="<i8").tobytes())
            scan_chunks(state, events)
            events.clear()

    for ss, groups in chunks:
        if p:
            for text, (op, first, aux) in zip(
                ss, serving_features(enc, p, groups, len(ss)), strict=True
            ):
                ev = op + [1]
                events.append(ev)
                if op[2]:
                    proposals += 1
                    pending.append((text, first, aux, ev))
                if len(pending) == 16 or len(events) == 4 * WINDOW:
                    flush()
        else:
            for js, (a, b, c, d) in groups:
                for j, h in enc.layers(cuda(a)):
                    pass
                enc.net.norm(h)
                del h
    flush()
    return state, proposals, prompt_ns, enc.calls - initial, tape.hexdigest()


@torch.inference_mode()
def run(stage, board, label):
    enc = Frozen("instruct", label)
    seed = SEEDS[0]
    lens = length_bank(seed)
    by = partitions(lens)
    rows = []
    for j in range(4) if stage == "ladder" else [{"first": 4, "second": 5, "dense": 6}[stage]]:
        n = LENGTHS[min(j, 4)]
        seq = (
            sum([next(episodes(trial(seed, 131072, i), lens, by))[1] for i in range(4)], [])
            if j == 6
            else next(episodes(trial(seed, n, 3), lens, by))[1]
        )
        size, pin = encoded_identity(seq, lens)
        check(n == size, "length")
        chunks, tokens = prepare(enc, seq, lens)
        padded = sum(data[0].size for ss, groups in chunks for js, data in groups)
        pair = ["LOCAL", "WINNER-512K"]
        for mode in pair if j % 2 == 0 else pair[::-1]:
            name = mode + "_" + str(n)
            gc.collect()
            torch.cuda.empty_cache()
            p = chosen("instruct", seed) if mode != "LOCAL" else None
            warm = prepare(enc, seq[:256], lens)[0]
            evaluate(enc, warm, p)
            torch.cuda.synchronize()
            torch.cuda.reset_peak_memory_stats()
            state, proposed, prompt_ns, calls, tape = board.measure(
                name, n, lambda: evaluate(enc, chunks, p)
            )
            row = dict(
                n=n,
                event_sha=tape,
                key=name,
                mode=mode,
                clauses=len(seq),
                padded=padded,
                proposed=proposed,
                prompt_ns=prompt_ns,
                prompt_batches=calls,
                allocated=torch.cuda.max_memory_allocated(),
                reserved=torch.cuda.max_memory_reserved(),
                pin=pin,
                token_sha=tokens,
                result=sha(state.cpu().numpy().tobytes()) if p else "",
            )
            rows.append(row)
            dump("raw/" + label + ".serving.json", rows)
            print(
                mode,
                n,
                row["allocated"] / 1048576,
                "MiB",
                len(seq),
                "clauses",
                proposed,
                "proposals",
                flush=True,
            )
            del p, state, warm
        del chunks
    enc.finish()
    del enc.net, enc
