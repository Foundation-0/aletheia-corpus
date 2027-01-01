#!/usr/bin/env python3
"""CPU-only, manufactured signed recall and frozen binary block decoding.

Run with Python 3.13 and NumPy 2.6.0. No training, model, external data or
project imports. --check runs independent small exact oracles only.
"""
import os

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"

import argparse
from array import array
from bisect import bisect_left
from fractions import Fraction
from itertools import product
import platform
from statistics import median
from time import perf_counter_ns

import numpy as np

SEEDS = (28, 103, 489)
LENGTHS = (256, 1024, 4096)
BUDGET = 640
SLOTS = BUDGET // 4
STREAMS = 128
BLOCKS = 4096
HOPS = 4


def pcg(*parts):
    return np.random.Generator(np.random.PCG64(np.random.SeedSequence(parts)))


# A. The only input to a memory is the chronological (key, signed destination)
# stream. The only input at read time is the initial key, never a gold next hop.
def recall_data(seed, length, k):
    """A randomly named directed ring, with stale edges for half the sources."""
    assert k % 2 == 0 and 3 * k // 2 <= length and 4 <= k <= 511
    rng = pcg(seed, 1, length, k)
    writes = np.empty((length, STREAMS, 2), dtype=np.int16)
    keys = np.empty((STREAMS, k), dtype=np.int16)
    oracle = np.empty((2, STREAMS, k), dtype=np.int16)
    half = k // 2
    for j in range(STREAMS):
        ids = rng.choice(511, k, replace=False) + 1
        keys[j] = ids
        signs = rng.choice([-1, 1], k)
        final = signs * np.roll(ids, -1)
        hot, cold = rng.permutation(k).reshape(2, half)
        # All hot keys first receive an obsolete target and opposite sign.
        obsolete = -signs * ids[(np.arange(k) + rng.integers(2, k, k)) % k]
        src = rng.choice(hot, length)
        src[:half], src[-half:] = hot, rng.permutation(hot)
        once = half + rng.choice(length - k, half, replace=False)
        src[once] = cold
        writes[:, j, 0] = ids[src]
        writes[:, j, 1] = obsolete[src]
        writes[once, j, 1] = final[cold]
        writes[-half:, j, 1] = final[src[-half:]]
        # Independent labels by ring offsets, without a memory lookup.
        oracle[0, j] = final
        oracle[1, j] = np.roll(ids, -HOPS) * np.prod(
            [np.roll(signs, -t) for t in range(HOPS)], axis=0)
    # Do not expose the ring via query order.
    for j in range(STREAMS):
        order = rng.permutation(k)
        keys[j] = keys[j, order]
        oracle[:, j] = oracle[:, j][:, order]
    return writes, keys, oracle


def graph_memory(events):
    """Sorted packed uint32 rows. Reject new keys at capacity, allow revisions."""
    vacant = 0xffffffff
    rows = array("I", [vacant]) * SLOTS
    view = memoryview(rows)
    assert view.nbytes == BUDGET
    for key, value in events:
        start = key << 16
        j = bisect_left(rows, start)
        if j == SLOTS:
            continue
        if rows[j] >> 16 != key:
            if rows[-1] != vacant:
                continue
            view[j+1:] = view[j:-1]
        rows[j] = start | (value & 0xffff)
    return rows


def graph_step(rows, signed_key):
    """Compose transport (node, sign) with the current outgoing edge."""
    key = abs(signed_key)
    j = bisect_left(rows, key << 16)
    if j == SLOTS or rows[j] >> 16 != key:
        return 0
    edge = ((rows[j] & 0xffff) ^ 0x8000) - 0x8000
    return edge if signed_key > 0 else -edge


def direct_memory(events):
    """Stronger control specialized to the entire known 9-bit key universe."""
    bits = bytearray(BUDGET)
    assert memoryview(bits).nbytes == BUDGET
    for key, value in events:
        pos, shift = divmod(10 * key, 8)
        code = abs(value) + (512 if value < 0 else 0)
        pair = bits[pos] | (bits[pos+1] << 8)
        pair = (pair & ~(1023 << shift)) | (code << shift)
        bits[pos], bits[pos+1] = pair & 255, pair >> 8
    return bits


def direct_step(bits, signed_key):
    pos, shift = divmod(10 * abs(signed_key), 8)
    word = ((bits[pos] + 256 * bits[pos+1]) >> shift) & 1023
    return -(word & 511) if (signed_key < 0) != (word >= 512) else word & 511


def symbolic(writes, keys, build, step):
    out = np.empty((2, *keys.shape), dtype=np.int16)
    for j, data in enumerate(writes.transpose(1, 0, 2)):
        memory = build(zip(map(int, data[:, 0]), map(int, data[:, 1])))
        for i, key in enumerate(map(int, keys[j])):
            node = step(memory, key)
            out[0, j, i] = node
            for _ in range(1, HOPS):
                node = step(memory, node)
            out[1, j, i] = node
    return out


def window(writes, keys):
    # Exact last-160 event KV. Materialize its final state in newest-first order.
    kv = writes[:-SLOTS-1:-1].transpose(1, 0, 2).copy()
    assert kv[0].nbytes == BUDGET
    cursor = keys
    for t in range(HOPS):
        match = np.abs(cursor)[:, :, None] == kv[:, None, :, 0]
        hit = match.argmax(axis=-1)
        value = np.take_along_axis(kv[:, :, 1], hit, axis=1)
        cursor = np.where(match.any(axis=-1), np.sign(cursor) * value, 0)
        if t == 0:
            first = cursor
    return np.stack((first, cursor))


def features():
    """Fixed random unit keys, with exact duplicates and antipodes excluded."""
    rng = pcg(103, 16)
    codes = set()
    table = np.zeros((512, 16), dtype=np.float32)
    for k in range(1, 512):
        while True:
            code = int(rng.integers(65536))
            if min(code, 65535-code) not in codes:
                codes.add(min(code, 65535-code))
                break
        table[k] = [0.25 if code >> i & 1 else -0.25 for i in range(16)]
    return table


def matrix(writes, keys, phi, delta):
    """Additive fast weights or unit-step normalized Delta rule, no decay."""
    state = np.zeros((len(keys), 16, 10), dtype=np.float32)
    assert state[0].nbytes == BUDGET
    weights = 1 << np.arange(9)
    for pair in writes:
        x = phi[pair[:, 0]]
        y = pair[:, 1]
        target = np.empty((len(y), 10), dtype=np.float32)
        target[:, :9] = np.where(np.abs(y[:, None]) & weights, 1, -1)
        target[:, 9] = np.sign(y)
        if delta:
            target -= np.einsum("bi,bij->bj", x, state)
        state += x[:, :, None] * target[:, None, :]
    cursor = keys
    for t in range(HOPS):
        logits = np.einsum("bki,bij->bkj", phi[np.abs(cursor)], state)
        dest = (logits[:, :, :9] >= 0) @ weights
        cursor = np.sign(cursor) * np.where(logits[:, :, 9] >= 0, dest, -dest)
        if t == 0:
            first = cursor
    return np.stack((first, cursor))


def run_a():
    phi = features()
    print("A | seed | L | K | state_bytes | add | delta | window | direct | graph")
    print("Each cell is 1-hop/4-hop signed endpoint accuracy (%)")
    for length, k in [(n, 32) for n in LENGTHS] + [(4096, 192)]:
        for seed in SEEDS:
            writes, keys, gold = recall_data(seed, length, k)
            add = matrix(writes, keys, phi, False)
            delta = matrix(writes, keys, phi, True)
            kv = window(writes, keys)
            direct = symbolic(writes, keys, direct_memory, direct_step)
            graph = symbolic(writes, keys, graph_memory, graph_step)
            assert np.array_equal(direct, gold)
            if k <= SLOTS:
                assert np.array_equal(graph, gold)
            else:
                assert np.all(np.count_nonzero(graph[0], axis=1) == SLOTS)
            cells = []
            for result in (add, delta, kv, direct, graph):
                a, b = (result == gold).mean(axis=(1, 2)) * 100
                cells.append(f"{a:.2f}/{b:.2f}")
            print(" | ".join(map(str, ("A", seed, length, k, BUDGET, *cells))), flush=True)


# B. Blocks have fixed cyclic order. Each site carries a logit difference h_i
# and a sign to its successor. Only the harness can see true token labels.
CASES = {"pair": 2, "mixed": 16, "skew": 16, "wrong": 16, "spike": 16}


def block_data(seed, case):
    m = CASES[case]
    rng = pcg(seed, 2, list(CASES).index(case))
    shape = (BLOCKS, m)
    if case in ("pair", "skew", "spike"):
        y = np.broadcast_to(rng.choice([-1, 1], (BLOCKS, 1)), shape).copy()
        if case == "spike":
            y[:, :5] *= -1
            y = rng.permuted(y, axis=1)
        else:
            y[np.arange(BLOCKS), rng.integers(m, size=BLOCKS)] *= -1
    else:
        y = rng.choice([-1, 1], shape)
        while (same := (np.abs(y.sum(axis=1)) == m)).any():
            y[same] = rng.choice([-1, 1], (int(same.sum()), m))
    bias = 0
    if case == "pair":
        bias = rng.choice([-6, 6], (BLOCKS, 1))
    elif case == "mixed":
        bias = rng.integers(-8, 9, (BLOCKS, 1))
    elif case == "spike":
        bias = rng.choice([-8, 8], (BLOCKS, 1))
    radius = {"skew": 9, "spike": 1}.get(case, 2)
    unary = bias + 3 * y + rng.integers(-radius, radius+1, shape)
    if case == "spike":
        unary[np.arange(BLOCKS), rng.integers(m, size=BLOCKS)] += rng.choice([-16, 16], BLOCKS)
    edges = y * np.roll(y, -1, axis=1)
    if case == "wrong":
        # A half-cycle cut reverses two constraints but passes the cycle check.
        edges[:, [m//2-1, m-1]] *= -1
    return unary.astype(np.int8), edges.astype(np.int8), y.astype(np.int8)


def independent(h, edges, out):
    """Full parallel quota. Tied logits favor the positive symbol."""
    np.greater_equal(h, 0, out=out)
    out *= 2
    out -= 1
    return len(h)


def confidence(h, edges, out):
    """Independent gate, |h|>=3 on pass one, relax to 0 on pass two."""
    np.abs(h, out=out)
    low = out < 3
    out[:] = np.where(low, 0, np.where(h >= 0, 1, -1))
    pending = low.any(axis=1)
    if pending.any():
        out[low] = np.where(h[low] >= 0, 1, -1)
    return len(h) + int(pending.sum())


def demean(h, edges, out):
    """Remove the offset, then decide locally without using any edges."""
    scaled = h.astype(np.int32) * h.shape[1]
    np.greater_equal(scaled, h.sum(axis=1, keepdims=True, dtype=np.int32), out=out)
    out *= 2
    out -= 1
    return len(h)


def anchor(h, edges, out):
    """Strongest absolute unary wins. Backward propagation by suffix products."""
    row = np.arange(len(h))
    idx = np.abs(h).argmax(axis=1)
    np.multiply.accumulate(edges[:, ::-1], axis=1, out=out[:, ::-1])
    invalid = out[:, 0] < 0
    root = out[row, idx] * np.where(h[row, idx] >= 0, 1, -1)
    root[invalid] = 0
    out *= root[:, None]
    return len(h)


def transport(h, edges, out, centered=True):
    """Sign transport in the output buffer, then integer reduction.

    Reject negative cycles. If the centered contrast is zero use the raw vote,
    breaking any remaining tie in favor of the first site +1.
    """
    out[:, 0] = 1
    np.cumprod(edges[:, :-1], axis=1, dtype=np.int8, out=out[:, 1:])
    conflict = out[:, -1] != edges[:, -1]
    vote = np.einsum("bi,bi->b", out, h, dtype=np.int32)
    if centered:
        u = out.sum(axis=1, dtype=np.int32)
        v = h.sum(axis=1, dtype=np.int32)
        score = h.shape[1] * vote - u * v
        vote = np.where(score == 0, vote, score)
    orientation = np.where(vote >= 0, 1, -1).astype(np.int8)
    orientation[conflict] = 0
    out *= orientation[:, None]
    return len(h)


def raw(h, edges, out):
    return transport(h, edges, out, centered=False)


DECODERS = (independent, confidence, demean, anchor, raw, transport)


def run_b():
    print("B | seed | case | L | state_bytes | full | confidence | demean | anchor | raw | centered")
    print("Each cell is token accuracy % / bad blocks % / tokens per step / valid tokens per step")
    for case, m in CASES.items():
        samples = {fn: [] for fn in DECODERS}
        for seed in SEEDS:
            h, edges, truth = block_data(seed, case)
            h.flags.writeable = edges.flags.writeable = False
            out = np.empty_like(h)
            state_bytes = sum(a[0].nbytes for a in (h, edges, out))
            assert state_bytes == 3 * m
            cells = []
            for fn in DECODERS:
                out.fill(0)
                steps = fn(h, edges, out)
                assert np.all(np.abs(out) == 1)
                if fn is independent:
                    greedy = out.copy()
                if fn is confidence:
                    assert np.array_equal(out, greedy)
                if fn is transport and case in ("pair", "mixed", "spike"):
                    assert np.array_equal(out, truth)
                if fn in (anchor, raw, transport):
                    assert np.array_equal(out * np.roll(out, -1, axis=1), edges)
                # Score *true* edges even if the supplied edges lie.
                gauge = out * truth
                ok = (gauge == gauge[:, :1]).all(axis=1)
                if fn is transport and case == "wrong":
                    assert not ok.any() and (gauge.sum(axis=1) == 0).all()
                acc = (out == truth).mean() * 100
                cells.append(f"{acc:.2f}/{100*(1-ok.mean()):.2f}/"
                             f"{out.size/steps:.2f}/{m*ok.sum()/steps:.2f}")
            print(" | ".join(map(str, ("B", seed, case, m, state_bytes, *cells))))
            # One warmup above. Rotate order. No data generation, validation,
            # model forward or I/O in the timed regions.
            for rep in range(11):
                j = rep % len(DECODERS)
                for fn in DECODERS[j:] + DECODERS[:j]:
                    before = perf_counter_ns()
                    fn(h, edges, out)
                    samples[fn].append((perf_counter_ns() - before) / BLOCKS)
        times = [f"{median(samples[fn]):.0f}" for fn in DECODERS]
        print(" | ".join(("median ns/block", case, *times)), flush=True)


# Independent exact checks. No benchmark generator used by the small oracles.
def ranking_check():
    """Rebuild the 24-site score fixture and sort directly, without swaps."""
    raw_scores, adjusted = [], []
    for i in range(24):
        good = i % 3 == 0
        direction = int(i >= 16 and not good) - int(i < 8 and good)
        gain = 1 + Fraction(i, 24)
        value = gain * (6 + Fraction(direction, 576)) + (1 if good else -1)
        raw_scores.append(value)
        adjusted.append(value / gain)
    truth = set(range(0, 24, 3))
    errors = [len(truth ^ set(sorted(range(24), key=score.__getitem__)[-8:]))
              for score in (raw_scores, adjusted)]
    gap = min(adjusted[i] for i in truth) - max(adjusted[i] for i in set(range(24))-truth)
    assert errors == [8, 0] and gap == Fraction(141077, 135360)


def check_memory():
    # Enumerate all three-node signed functions. Compare the compressed path
    # with full integer matrix powers after overwriting every key.
    count = 0
    for values in product((-3, -2, -1, 1, 2, 3), repeat=3):
        dense = np.zeros((3, 3), dtype=np.int64)
        for i, v in enumerate(values):
            dense[i, abs(v)-1] = np.sign(v)
        events = [(2, -2), (3, -3), (1, 1)] + list(enumerate(values, 1))
        graph = graph_memory(events)
        packed = direct_memory(events)
        for root in (1, 2, 3):
            g = d = root
            for power in range(1, 6):
                g = graph_step(graph, g)
                d = direct_step(packed, d)
                row = np.linalg.matrix_power(dense, power)[root-1]
                assert g == d == int(row @ [1, 2, 3])
                count += 1
    # Full-state admission, updates at capacity and overlapping packed fields.
    events = [(i, -i) for i in range(511, 0, -1)] + [(511, 1), (352, -11)]
    graph = graph_memory(events)
    assert graph_step(graph, 351) == 0 and graph_step(graph, 511) == 1
    assert graph_step(graph, -352) == 11
    packed = direct_memory(events)
    assert all(direct_step(packed, k) == v for k, v in dict(events).items())
    # Delta is exact with enough orthogonal keys, including signed rewrites.
    eye = np.zeros((512, 16), dtype=np.float32)
    eye[1:17] = np.eye(16)
    events = np.array([(k, k) for k in range(1, 17)] +
                      [(k, -(k % 16 + 1)) for k in range(1, 17)], dtype=np.int16)
    keys = np.arange(1, 17)[None, :]
    a, b = matrix(events[:, None, :], keys, eye, True)
    assert np.array_equal(a, -np.roll(keys, -1)) and np.array_equal(b, np.roll(keys, -4))
    return count


def check_cycles():
    # Oracle: enumerate ALL binary assignments, test constraints directly,
    # and minimize the sum of pairwise squared residual differences.
    count = rejected = 0
    for m in range(2, 7):
        words = np.array(list(product((-1, 1), repeat=m)), dtype=np.int8)
        h = np.array(list(product((-1, 0, 1), repeat=m)), dtype=np.int8)
        out = np.empty_like(h)
        for edge in words:
            allowed = words[(words * np.roll(words, -1, axis=1) == edge).all(axis=1)]
            transport(h, np.broadcast_to(edge, h.shape), out)
            count += len(h)
            if not len(allowed):
                assert not out.any()
                rejected += len(h)
                continue
            assert len(allowed) == 2
            assert (out * np.roll(out, -1, axis=1) == edge).all()

            def energy(candidate):
                residual = h.astype(np.int64) - 3 * candidate
                return ((residual[:, :, None] - residual[:, None, :])**2).sum(axis=(1, 2))

            best = np.minimum(energy(allowed[0]), energy(allowed[1]))
            assert np.array_equal(energy(out), best)
    assert rejected * 2 == count
    return count, rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="only run the exact checks")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Use Python without -O to keep all exact checks enabled")
    print(f"Python {platform.python_version()}, NumPy {np.__version__}, CPU only")
    ranking_check()
    paths = check_memory()
    cycles, rejected = check_cycles()
    print(f"PASS: rank-set errors 8/0, {paths} paths, {cycles} cycle cases ({rejected} rejected)")
    if not args.check:
        print(f"{STREAMS} streams and {BLOCKS} blocks per setting per seed")
        run_a()
        run_b()


if __name__ == "__main__":
    main()
