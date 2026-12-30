from core55 import *
from fixtures48 import *


def trials(trs, ev, idx, lengths):
    by = partitions(lengths)
    for tr in trs:
        parts = list(episodes(tr, lengths, by))
        common = parts[0][1]
        j = 0
        tokens = 0
        while tokens < tr["t"] - 224:
            tokens += lengths[common[j]]
            j += 1
        check(tokens == tr["t"] - 224, "fork")

        def replay(state, seq):
            ids = [idx[s] for s in seq]
            ops = [[], []]
            for i in range(0, len(seq), 256):
                group = cuda(ev[ids[i : i + 256]])[None]
                for mode in (1, 2):
                    ops[mode - 1].append(scan(state[mode - 1 : mode], group, mode)[0].cpu().numpy())
            return [np.concatenate(z) if z else np.empty((0, 2), dtype=np.int64) for z in ops]

        base = empty(2)
        prefix = replay(base, common[:j])
        for b, seq, n in parts:
            check(seq[:j] == common[:j], "prefix")
            state = base.clone()
            before = replay(state, seq[j : -1 - n])
            pre = state.cpu().numpy().tobytes().hex()
            tail = replay(state, seq[-1 - n :])
            post = state.cpu().numpy().tobytes().hex()
            ops = [np.concatenate(parts) for parts in zip(prefix, before, tail)]
            size, pin = encoded_identity(seq, lengths)
            check(size == tr["t"], "length")
            yield [
                size,
                tr["i"],
                b,
                pin,
                len(seq),
                pre,
                post,
                [sha(z.tobytes()) for z in ops],
                [z.tolist() for z in tail],
            ]


@torch.no_grad()
def run(stage, board, label):
    m, seed = stage.split("0x")
    seed = int(seed)
    enc = Frozen(m, label)
    p = chosen(m, seed, True)
    base = root(m, seed)
    ss = [r[-1] for r in samples(seed, domain())]
    es = enc.encode(ss)
    values = stage1(enc, p, batches(ss, es), len(ss))
    if m == "base":
        source = next(load(root("instruct", seed) + ".ood.gz"))
        check(source["pin"] == sha("\n".join(ss).encode()), "same clauses")
        values = [(a, l, z) for (a, _, _), (_, l, z) in zip(source["stage"], values, strict=True)]
    params = {a: d["w"] for a, d in obj("LOCK.json")["choices"][m + str(seed)].items()}
    pr, routes = prompts(enc, p, ss, values, p["threshold"], ARMS, params)
    store(
        base + ".ood.gz",
        [
            dict(
                stage=values,
                prompts=pr,
                routes=routes,
                pin=sha("\n".join(ss).encode()),
                lens=[len(e.ids) for e in es],
            )
        ],
    )
    print(m, seed, "ood", len(ss), flush=True)
    del p
    if m == "instruct":
        p = chosen(m, seed)
        ss = textbank(m, seed)
        ev = []
        lengths = {}
        details = []
        scores = []
        for start in range(0, len(ss), WINDOW):
            group = ss[start : start + WINDOW]
            z = infer(enc, p, group)
            ev.extend(z["events"])
            lengths.update(zip(group, z["lens"], strict=True))
            details.extend(z["stage"])
            scores.extend([start + i, pr, u] for i, pr, u in z["scores"])
        store(base + ".stage.gz", details)
        store(base + ".scores.gz", scores)
        events = np.array(ev, dtype="<i8")
        Path(base + ".events.gz").write_bytes(gzip.compress(events.tobytes(), mtime=0))
        store(base + ".lengths.gz", [list(lengths.values())])
        print(seed, "classified", len(ss), "proposed", len(scores), flush=True)
        store(
            base + ".trials.gz",
            trials(tasks(m, seed), events, {s: i for i, s in enumerate(ss)}, lengths),
        )
        print(seed, "grid done", flush=True)
        del p
    enc.finish()
    del enc.net, enc
