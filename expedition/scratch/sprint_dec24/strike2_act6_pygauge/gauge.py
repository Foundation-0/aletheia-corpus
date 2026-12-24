"""A prefix-free lexical model with constant-time point queries in document length."""

import math
from collections import Counter
from functools import lru_cache

import numpy as np
from tokenizers import Tokenizer, models, trainers

from codec import chunks, require, units
from data import T, W, describe, emit, sha

D = 0.5
THETA = 10.0
RHO = 0.97


def marked(u):
    return u[:-1].decode("latin1") + chr(256 + u[-1])


def lexicon(docs, name):
    counter = Counter(u for d in docs for b in chunks(d, W) for u in units(b))
    tok = Tokenizer(models.BPE())
    tr = trainers.BpeTrainer(
        vocab_size=2048,
        initial_alphabet=list(map(chr, range(512))),
        min_frequency=2,
        show_progress=False,
    )
    tok.train_from_iterator(
        (marked(u) for u, n in counter.items() for _ in range(n)), tr
    )
    require(tok.get_vocab_size() == 2048, "gauge vocab")
    book = [tok.id_to_token(i) for i in range(2048)]
    require(all(all(ord(c) < 256 for c in word[:-1]) for word in book), "end marker")
    emit("gauge_vocab", case=name, sha256=sha(tok.to_str().encode()))

    @lru_cache(maxsize=200000)
    def spelling(u):
        txt = marked(u)
        ids = tuple(tok.encode(txt).ids)
        require("".join(book[x] for x in ids) == txt, "gauge bytes")
        return ids

    return spelling


class Memory:
    # Keys reference lexical units. Each value is (count,last open-unit time).
    # Z is the sum of rho**age over distinct types. Updating one entry
    # refreshes its weight to 1 and multiplies every other weight by rho.
    def __init__(self):
        self.items = {}
        self.n = 0
        self.Z = 0.0

    def prior(self):
        k = len(self.items)
        return math.log((self.n - D * k) / (THETA + D * k)) if k else -math.inf

    def lookup(self, u):
        if u not in self.items:
            return 0.0, 0.0, 1
        c, t = self.items[u]
        age = self.n - t
        return (
            (c - D) / (self.n - D * len(self.items)),
            RHO**age / self.Z,
            2 + int(age > 0) + int(age >= 8) + int(age >= 64),
        )

    def update(self, u):
        c, t = self.items.get(u, (0, 0))
        old = RHO ** (self.n - t) if c else 0.0
        self.Z = 1.0 + RHO * (self.Z - old)
        self.n += 1
        self.items[u] = (c + 1, self.n)


def trace(words, direct, mem):
    for u in words:
        odds = mem.prior()
        c, r, tag = mem.lookup(u)
        if u not in direct:
            mem.update(u)
        else:
            tag = 0
        yield odds, c, r, tag


def build(name, split, docs, direct, spell, carry):
    n = sum((len(d) + W - 1) // W for d in docs)
    y = np.full((n, T), -100, dtype=np.int32)
    # token -> first position of lexical unit, log prior odds, two point masses, end tag
    features = np.zeros((n, T, 5), dtype=np.float32)
    features[:, :, 1] = -np.inf
    i = 0
    lookups = hits = 0
    peak = 0
    for d in docs:
        mem = Memory()
        for b in chunks(d, W):
            if not carry:
                mem = Memory()
            words = list(units(b))
            ids = []
            idx = []
            tags = []
            starts = []
            values = []
            for u, (odds, c, r, tag) in zip(words, trace(words, direct, mem)):
                a = spell(u)
                starts.append(len(ids))
                values.append((odds, c, r))
                idx.extend([len(ids)] * len(a))
                ids.extend(a)
                tags.extend([0] * (len(a) - 1))
                tags.append(tag)
                lookups += 1
                hits += int(c > 0)
            peak = max(peak, len(mem.items))
            require(b"".join(words) == b and len(ids) <= W, "recovery")
            y[i, : len(ids)] = ids
            features[i, : len(ids), 0] = idx
            features[i, starts, 1:4] = values
            features[i, : len(ids), 4] = tags
            i += 1
    arm = "py_doc" if carry else "py_reset"
    describe(name, split, arm, y)
    emit(
        "point_queries",
        case=name,
        split=split,
        arm=arm,
        queries=lookups,
        hits=hits,
        max_entries=peak,
        feature_sha256=sha(features.tobytes()),
    )
    return y, features


def tests(direct):
    def check(seq, values):
        seen = []
        counts = Counter()
        for u, (odds, pc, pr, tag) in zip(seq, values, strict=True):
            # Independent O(K) reference, including the full normalizer.
            last = {w: t for t, w in enumerate(seen)}
            weights = {w: RHO ** (len(seen) - 1 - t) for w, t in last.items()}
            c = counts[u]
            n = len(seen)
            k = len(last)
            ref = math.log((n - D * k) / (THETA + D * k)) if k else -math.inf
            require(
                odds == ref
                and math.isclose(pc, (c - D) / (n - D * k) if c else 0.0)
                and math.isclose(pr, weights[u] / sum(weights.values()) if c else 0.0),
                "point mass",
            )
            age = n - 1 - last[u] if c else -1
            expect = (
                0
                if u in direct
                else (1 if not c else 2 + int(age > 0) + int(age >= 8) + int(age >= 64))
            )
            require(tag == expect, "tag")
            if u not in direct:
                counts[u] += 1
                seen.append(u)

    a, b, c = b"x00000", b"y00000", b"z00000"
    seq = (
        [a, b, a, c, c, b, b" ", a]
        + [str(i + 10000000).encode() for i in range(100)]
        + [a, c]
    )

    def run(s):
        return list(trace(s, direct, Memory()))

    base = run(seq)
    check(seq, base)
    for i in range(len(seq)):
        alt = run(seq[:i] + [b"unseen999"] * (len(seq) - i))
        require(alt[:i] == base[:i] and alt[i][0] == base[i][0], "future cache")
    caught = []
    for label, i, col, value in [
        ("self_copy", 0, 1, 1.0),
        ("count", 2, 1, 0.1),
        ("decay", 2, 2, 1.0),
        ("rank_tag", 2, 3, 1),
        ("reset_leak", 0, 0, 0.0),
        ("future_odds", 1, 0, base[2][0]),
        ("stale_mass", 4, 2, 0.0),
        ("eviction", -1, 1, 0.0),
    ]:
        bad = [list(x) for x in base]
        bad[i][col] = value
        try:
            check(seq, bad)
        except ValueError:
            caught.append(label)
        else:
            raise ValueError("undetected " + label)
    probs = [run(s + [a])[-1][1] for s in ([a, a, b, a], [b, b, b, a])]
    require(probs[0] > probs[1], "multiplicity")
    # Mutate every byte of two preceding chunks. Reset features must stay identical.
    raw = b"ab cd " * 26 + b"abcd"
    for i in range(320):
        prefix = bytearray(raw * 2)
        prefix[i] ^= 255
        result = [run(list(units(block))) for block in chunks(bytes(prefix) + raw, W)]
        require(result[-1] == run(list(units(raw))), "reset")
    return dict(
        suffix_mutations=len(base),
        reset_mutations=320,
        faults=caught,
        count_example=probs,
    )
