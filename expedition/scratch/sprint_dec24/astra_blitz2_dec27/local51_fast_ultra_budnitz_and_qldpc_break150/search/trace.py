from collections import Counter, defaultdict


def moments(A, p, power=8):
    by_col = defaultdict(list)
    for i, row in enumerate(A):
        for j, s in row:
            by_col[j].append((i, s))
    adj = [[(l, (s-t) % p) for j, s in row for l, t in by_col[j] if l != i]
           for i, row in enumerate(A)]
    sums = [0]*power
    for root in range(len(adj)):
        frontier = {(root, 0): 1}
        for r in range(power):
            new = defaultdict(int)
            for (u, d), val in frontier.items():
                for v, e in adj[u]:
                    new[v, (d+e) % p] += val
            frontier = new
            sums[r] += p*frontier[root, 0]
    return sums


if __name__=='__main__':
    from twosix import build
    for t in [False,True]:
        c,X,Z=build(t)
        print(t,moments(c['rows'],185))
