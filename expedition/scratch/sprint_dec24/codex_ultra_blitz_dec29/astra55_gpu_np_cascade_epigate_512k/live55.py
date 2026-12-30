"""Raw-stream replay. Never consult the reference event bank in the inference path."""

from core55 import *
from causes48 import *
from pressure48 import pressure


def byte_run(enc, p, state, source):
    stream = (s for j, s in boundaries(source))
    out = []
    while True:
        ss = list(itertools.islice(stream, WINDOW))
        if not ss:
            break
        ev = infer(enc, p, ss)["events"]
        ops = scan_chunks(state, ev)
        out.extend(zip(ev, ops, strict=True))
    return out


def direct(enc, p, seed, index, sizes):
    lens = length_bank(seed)
    by = partitions(lens)
    for t in sizes:
        parts = list(episodes(trial(seed, t, index), lens, by))
        idx = 0
        count = 0
        common = parts[0][1]
        while count < t - 224:
            count += lens[common[idx]]
            idx += 1
        check(count == t - 224, "fork")

        def source(ss):
            for s in ss:
                yield from b" " + s.encode("ascii")

        state = empty(1)
        prefix = byte_run(enc, p, state, source(common[:idx]))
        check(len(prefix) == idx, "prefix size")
        for b, seq, n in parts:
            check(seq[:idx] == common[:idx], "branch")
            end = state.clone()
            tail = byte_run(enc, p, end, source(seq[idx:]))
            check(len(prefix) + len(tail) == len(seq), "trigger count")
            yield [
                t,
                b,
                encoded_identity(seq, lens)[1],
                prefix + tail,
                end.cpu().numpy().tobytes().hex(),
            ]
        print("direct", seed, index, t, idx)


def cuts(enc, seed):
    p = chosen(enc.kind, seed)
    sequences = []
    for left, a, b in counterfactuals(seed):
        for side in [a, b]:
            parts = list(boundaries(left + side))
            sequences.append(([s for j, s in parts], sum(j < len(left) for j, s in parts)))
    texts = [s for ss, n in sequences for s in ss]
    result = infer(enc, p, texts)
    offset = 0
    z = [[0.0, 0.0, 0.0] for s in texts]
    for i, pr, score in result["scores"]:
        z[i] = score
    extra = [m for a, l, m in result["stage"]]
    for ss, n in sequences:
        ev = result["events"][offset : offset + len(ss)]
        zz = z[offset : offset + len(ss)]
        offset += len(ss)
        t = empty(1)
        events = cuda(ev)[None]
        ops = scan(t, events[:, :n])[0].tolist()
        prior = t.cpu().numpy().tobytes().hex()
        ops += scan(t, events[:, n:])[0].tolist()
        yield [
            seed,
            sha(" ".join(ss).encode()),
            n,
            ev,
            zz,
            ops,
            prior,
            t.cpu().numpy().tobytes().hex(),
            extra[offset - len(ss) : offset],
        ]


@torch.no_grad()
def run(stage, board, label):
    enc = Frozen("instruct", label)
    if stage == "cuts":
        store(work() + "cuts.gz", chain.from_iterable(cuts(enc, s) for s in SEEDS))
        stress = []
        events = cuda([pressure(i) for i in range(32)])
        for mode in range(3):
            state = empty(32)
            ops = scan(state, events, mode)
            stress.append([ops.cpu().tolist(), state.cpu().numpy().tobytes().hex()])
        store(work() + "pressure.gz", stress)
        del state, ops, events
    else:
        idx = int(stage)
        seed = SEEDS[idx]
        store(
            work() + "live" + str(seed) + ".gz",
            direct(enc, chosen(enc.kind, seed), seed, idx or 3, LENGTHS if not idx else LENGTHS[-1:]),
        )
    enc.finish()
    del enc.net, enc
