"""Deterministic paired corpus and independent CPU certificate."""

import heapq
import itertools
import random
from collections import Counter

from common import digest, need

GROUP = list(itertools.permutations(range(4)))
PRODUCT = [[GROUP.index(tuple(b[i] for i in a)) for b in GROUP] for a in GROUP]
TASKS = ("reach", "distance", "S4")
SERIAL = ("canonical", "S_perm", "S_relabel", "S_interleave", "S_mixed_batch")
DEPTHS = (4, 8, 16, 32)


def oracle(task, edges, s, t, n):
    if task == "S4":
        links = {u: (v, w) for u, v, w in edges}
        p = tuple(range(4))
        for _ in range(n):
            if s == t:
                return GROUP.index(p)
            s, w = links[s]
            p = tuple(GROUP[w][i] for i in p)
        raise ValueError("word path")
    dist = [1000000] * n
    dist[s] = 0
    todo = [(0, s)]
    while todo:
        cost, x = heapq.heappop(todo)
        if cost != dist[x]:
            continue
        for u, v, w in edges:
            if u == x and cost + w < dist[v]:
                dist[v] = cost + w
                heapq.heappush(todo, (dist[v], v))
    return int(dist[t] < 1000000) if task == "reach" else dist[t]


def pair(r, h, task):
    while True:
        if task == "S4":
            n = h + 1
            a = [(i, i + 1, r.randrange(24)) for i in range(h)]
            i = r.randrange(h - 1)
            b = a.copy()
            b[i] = (i, i + 1, a[i + 1][2])
            b[i + 1] = (i + 1, i + 2, a[i][2])
        else:
            n = 2 * h + 2 if task == "reach" else 2 * h + 1
            lanes = [
                list(range(h + 1)),
                [n - h - 1 if task == "reach" else 0] + list(range(n - h, n)),
            ]
            a = [
                (u, v, r.randint(1, 7))
                for lane in lanes
                for u, v in zip(lane, lane[1:])
            ]
            if task == "distance":
                a.append((0, h, 255))
            i = r.randrange(1, h)
            b = a.copy()
            u, v, w = a[i]
            x, y, z = a[h + i]
            b[i] = (u, y, w)
            b[h + i] = (x, v, z)
            need(
                len({u, v, x, y}) == 4 and len(set(a) ^ set(b)) == 4, "critical switch"
            )
        a.sort()
        b.sort()
        gold = [oracle(task, e, 0, h, n) for e in (a, b)]
        if gold[0] == gold[1] or (task == "distance" and gold[0] % 2 == gold[1] % 2):
            continue
        need(
            len(a) == len(b)
            and all(Counter(p) == Counter(q) for p, q in zip(zip(*a), zip(*b))),
            "degree or weight",
        )
        need(set(sum(([u, v] for u, v, w in a), [])) == set(range(n)), "node count")
        return n, [a, b], gold


def corpus(seed, h, task, text):
    r = random.Random(f"16-{seed}-{task}-{h}")
    seen = set()
    plans = {k: [] for k in ("train",) + SERIAL}
    labels = []
    while len(labels) < 96:
        n, graphs, gold = pair(r, h, task)
        if any(tuple(g) in seen for g in graphs):
            continue
        seen.update(map(tuple, graphs))
        if r.randrange(2):
            graphs.reverse()
            gold.reverse()
        cases = ("train",) if len(labels) < 64 else SERIAL
        labels += gold
        for mode in cases:
            perm = list(range(n))
            order = list(range(len(graphs[0])))
            noise = []
            if mode in ("S_relabel", "S_mixed_batch"):
                while perm[0] == 0:
                    r.shuffle(perm)
            if mode in ("S_perm", "S_mixed_batch"):
                while order == sorted(order):
                    r.shuffle(order)
            if mode in ("S_interleave", "S_mixed_batch"):
                noise = r.choice(text) + r.choice(text)
            rows = []
            for edges, y in zip(graphs, gold):
                e = [(perm[edges[j][0]], perm[edges[j][1]], edges[j][2]) for j in order]
                s, t = perm[0], perm[h]
                need(oracle(task, e, s, t, n) == y, "serialization")
                tok = [256 + TASKS.index(task), 260 + s, 260 + t]
                for j, (u, v, w) in enumerate(e):
                    tok.extend([260 + u, 260 + v, 340 + w])
                    if noise:
                        tok.append(noise[j])
                rows.append(tok + [600])
            need(Counter(rows[0]) == Counter(rows[1]), "token histogram")
            plans[mode].extend(rows)
    return plans, labels[:64], labels[64:], digest([plans, labels])


def text_rows(windows):
    return {
        tag: [list(bytes.fromhex(h)) for _, _, h in windows[tag + "_test"]]
        for tag in ("wiki", "python")
    }


def bag(train, labels, tests):
    """1-nearest training histogram. Ties use the first canonical row."""
    bank = list(map(Counter, train))

    def classify(tokens):
        c = Counter(tokens)

        def score(i):
            return sum(min(n, bank[i].get(k, 0)) for k, n in c.items())

        return labels[max(range(len(bank)), key=score)]

    return [classify(x) for x in tests]


def fixtures(seed, windows):
    text = text_rows(windows)
    pool = text["wiki"] + text["python"]
    rng = random.Random(f"mix-{seed}")
    for h in DEPTHS:
        sets = [corpus(seed, h, task, pool) for task in TASKS]
        for mode in SERIAL[1:]:
            rows = []
            meta = []
            for task, (plans, train, gold, pin) in zip(TASKS, sets):
                cases = plans[mode]
                meta.append(
                    dict(
                        task=task,
                        gold=gold,
                        fixture=pin,
                        bag=bag(plans["train"], train, cases),
                    )
                )
                rows += cases
            if mode == "S_mixed_batch":
                rows += [
                    [259] + x[:64]
                    for tag in ("wiki", "python")
                    for x in rng.sample(text[tag], 48)
                ]
            order = list(range(len(rows)))
            rng.shuffle(order)
            yield h, mode, [rows[i] for i in order], order, meta


def best(rows):
    from common import WAVES

    return min(
        WAVES[1:],
        key=lambda arm: sum(
            r["evaluation"]["scores"]["wiki_validation"]["nll"]
            for r in rows
            if r["arm"] == arm
        ),
    )
