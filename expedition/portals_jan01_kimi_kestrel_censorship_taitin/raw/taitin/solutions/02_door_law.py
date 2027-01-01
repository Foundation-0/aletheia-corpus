import random, time, json, csv, statistics, math
from pathlib import Path
import numpy as np

# Python 3.12.3, numpy 1.26.4; rest standard library.
# Same generator as subset-door-20261230: weights uniform 1..W,
# planted key random half, target = key sum.
# S = exact subset count at target by full DP counting over sums <= target.
# Effort = distinct subset sums <= target visited by the DP.
# Dense numpy uint64 counting when target <= 20_000_000 (counts <= 2^44,
# exact), sparse dict counting otherwise; identical S and effort.

HERE = Path(__file__).parent


def dp_dense(weights, target):
    counts = np.zeros(target + 1, dtype=np.uint64)
    counts[0] = 1
    for wi in weights:
        if wi <= target:
            counts[wi:] = counts[wi:] + counts[: target + 1 - wi]
    return int(counts[target]), int(np.count_nonzero(counts))


def dp_sparse(weights, target):
    counts = {0: 1}
    for wi in weights:
        for s, c in list(counts.items()):
            ns = s + wi
            if ns <= target:
                counts[ns] = counts.get(ns, 0) + c
    return counts.get(target, 0), len(counts)


def self_test():
    # Both DP forms must match brute force on small cases.
    rng = random.Random(1)
    for _ in range(50):
        n = rng.randint(1, 14)
        w = [rng.randint(1, 50) for _ in range(n)]
        target = rng.randint(0, sum(w))
        brute_S = sum(
            1 for mask in range(1 << n)
            if sum(w[i] for i in range(n) if mask >> i & 1) == target
        )
        brute_effort = len({
            s for mask in range(1 << n)
            if (s := sum(w[i] for i in range(n) if mask >> i & 1)) <= target
        })
        assert dp_dense(w, target) == (brute_S, brute_effort)
        assert dp_sparse(w, target) == (brute_S, brute_effort)
    print("self-test ok: dense and sparse DP match brute force (50 cases)")


def case(part, n, W, seed, label):
    rng = random.Random(seed)
    w = [rng.randint(1, W) for _ in range(n)]
    key = [rng.random() < 0.5 for _ in range(n)]
    if not any(key):
        key[0] = True
    target = sum(wi for wi, k in zip(w, key) if k)
    t0 = time.time()
    if target <= 20_000_000:
        S, effort = dp_dense(w, target)
    else:
        S, effort = dp_sparse(w, target)
    dt = time.time() - t0
    predicted = (1 << n) / (W * math.sqrt(n))
    return dict(
        part=part, label=label, n=n, W=W, seed=seed, S=S, effort=effort,
        dp_time=round(dt, 6), target=target,
        predicted_S=predicted, ratio=S / predicted,
        ceiling_nW=n * W, effort_ratio=effort / (n * W),
    )


def main():
    self_test()
    rows = []

    # Part A: W = c * 2^n / sqrt(n), c in {0.1, 1, 10}, n in {14,18,22,24}
    for ci, c in enumerate([0.1, 1, 10]):
        for n in [14, 18, 22, 24]:
            W = int(c * (1 << n) / math.sqrt(n) + 0.5)
            for rep in range(10):
                r = case("A", n, W, 6000 + ci * 100000 + n * 100 + rep, f"c={c}")
                rows.append(r)
                print("A", r["label"], n, rep, "W", W, "S", r["S"],
                      "effort", r["effort"], flush=True)

    # Part B: fixed W; W=1,000,000 only to n=32
    for wi, (W, ns) in enumerate([
        (100, [20, 28, 36, 44]),
        (10000, [20, 28, 36, 44]),
        (1000000, [20, 28, 32]),
    ]):
        for n in ns:
            for rep in range(10):
                r = case("B", n, W, 6000 + 1000000 + wi * 100000 + n * 100 + rep,
                         f"W={W}")
                rows.append(r)
                print("B", r["label"], n, rep, "S", r["S"],
                      "effort", r["effort"], flush=True)

    with open(HERE / "results.json", "w") as f:
        json.dump(rows, f, indent=1)
    with open(HERE / "results.csv", "w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        wr.writeheader()
        wr.writerows(rows)

    print("\nPART A  label n W median_S predicted_S median_ratio S_eq_1 median_effort mean_time")
    for c in [0.1, 1, 10]:
        for n in [14, 18, 22, 24]:
            sub = [r for r in rows if r["part"] == "A" and r["label"] == f"c={c}" and r["n"] == n]
            print(f"c={c}", n, sub[0]["W"],
                  statistics.median(r["S"] for r in sub),
                  round(sub[0]["predicted_S"], 4),
                  round(statistics.median(r["ratio"] for r in sub), 4),
                  sum(1 for r in sub if r["S"] == 1),
                  int(statistics.median(r["effort"] for r in sub)),
                  round(statistics.mean(r["dp_time"] for r in sub), 4))

    print("\nPART B  label n median_S median_ratio median_effort nW median_effort_ratio max_effort_ratio mean_time")
    for W, ns in [(100, [20, 28, 36, 44]), (10000, [20, 28, 36, 44]),
                  (1000000, [20, 28, 32])]:
        for n in ns:
            sub = [r for r in rows if r["part"] == "B" and r["label"] == f"W={W}" and r["n"] == n]
            print(f"W={W}", n,
                  statistics.median(r["S"] for r in sub),
                  round(statistics.median(r["ratio"] for r in sub), 4),
                  int(statistics.median(r["effort"] for r in sub)),
                  n * W,
                  round(statistics.median(r["effort_ratio"] for r in sub), 4),
                  round(max(r["effort_ratio"] for r in sub), 4),
                  round(statistics.mean(r["dp_time"] for r in sub), 4))

    print("\ncases", len(rows), "effort_over_ceiling",
          sum(1 for r in rows if r["effort"] > r["ceiling_nW"]))


if __name__ == "__main__":
    main()
