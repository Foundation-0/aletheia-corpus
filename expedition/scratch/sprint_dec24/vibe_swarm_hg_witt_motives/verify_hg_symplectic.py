"""Exact invariant dimensions for the signed permutation and symplectic witnesses."""
from itertools import combinations, product, permutations

checks = 0


def check(ok):
    global checks
    if not ok:
        raise ArithmeticError(checks)
    checks += 1


def parity(v):
    return (-1)**sum(a > b for i, a in enumerate(v) for b in v[i+1:])


def signed(special):
    for pi in permutations(range(4)):
        for signs in product((1, -1), repeat=4):
            if special and parity(pi)*signs[0]*signs[1]*signs[2]*signs[3] != 1:
                continue
            yield tuple(signs[i]*(1+pi[i]) for i in range(4))


def symplectic(cyclic):
    perms = [tuple((j+i) % 4 for i in range(4)) for j in range(4)] if cyclic else permutations(range(4))
    for pi in perms:
        for angles in product(range(4), repeat=4):
            g = []
            for block, a in zip(pi, angles):
                x = 2*block+1
                g.extend(((x,x+1), (x+1,-x), (-x,-x-1), (-x-1,x))[a])
            yield tuple(g)


def test(group, expected, symp):
    mats = set(group)
    size = len(mats)
    totals = [0,0,0]
    for g in sorted(mats):
        d = len(g)
        check(sorted(map(abs,g)) == list(range(1,d+1)))
        if symp:
            check(all((abs(x)-1)//2 == (abs(y)-1)//2 and
                      (x*y > 0) == (abs(x) < abs(y)) for x,y in zip(g[::2],g[1::2])))
        tr = sum((1 if x>0 else -1) for i,x in enumerate(g,1) if abs(x)==i)
        totals[0] += tr*tr
        for j,k in enumerate((2,4),1):
            for subset in combinations(range(1,d+1),k):
                image = [g[i-1] for i in subset]
                v = tuple(map(abs,image))
                if tuple(sorted(v)) == subset:
                    totals[j] += parity(v)*(-1)**sum(x<0 for x in image)
    check(size == expected[0] and totals == [size*x for x in expected[1:]])
    print("order, tensor2, exterior2, exterior4", expected)


test(signed(False), (384,1,0,0), False)
test(signed(True), (192,1,0,1), False)
test(symplectic(True), (1024,2,1,2), True)
test(symplectic(False), (6144,2,1,1), True)
print("PASS", checks)
