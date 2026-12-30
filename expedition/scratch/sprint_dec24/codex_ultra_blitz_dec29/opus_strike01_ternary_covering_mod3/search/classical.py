"""Classical lower bounds for mixed ternary/binary covering codes (exact ints).

sphere(t,b,R)  : ceil(3^t 2^b / V(t,b,R))
vlvw(t,b,R)    : van Lint--van Wee 1991, Theorem 5 (JCTA 57, 130-143)
"""
from math import comb


def V(t, b, r):
    return sum(comb(t, i) * 2 ** i * comb(b, j)
               for i in range(t + 1) for j in range(b + 1) if i + j <= r)


def sphere(t, b, R):
    X = 3 ** t * 2 ** b
    v = V(t, b, R)
    return -(-X // v)


def vlvw_ok(t, b, R, M):
    X = 3 ** t * 2 ** b
    VR = V(t, b, R)
    P = M * VR - X
    if P < 0:
        return False
    tau = [(1 + 2 * t + b + j) % (R + 1) for j in range(R + 1)]
    T = [comb(t, tj) * 2 ** tj * comb(b, R - tj) if 0 <= R - tj <= b and tj <= t else 0
         for tj in tau]
    Lj = [max(0, X - M * (VR - T[j])) for j in range(R + 1)]
    L = max(0, X - M * (V(t, b, R - 1) + T[0]))
    # j*
    if P > sum(Lj[1:]):
        js = 1
    else:
        js = None
        for jj in range(1, R + 1):
            if sum(Lj[jj + 1:]) <= P <= sum(Lj[jj:]):
                js = jj
                break
        assert js is not None
    lhs = (2 * t + b - R + js - 1) * P
    rhs = L + sum((j - 1) * Lj[j] for j in range(1, js)) + (js - 1) * sum(Lj[js:])
    return lhs >= rhs


def vlvw(t, b, R):
    lo = sphere(t, b, R)
    M = lo
    while not vlvw_ok(t, b, R, M):
        M += 1
    return M


if __name__ == "__main__":
    import sys
    sys.path.insert(0, __file__.rsplit("/", 1)[0])
    from keri_parse import parse_mixed
    rows = parse_mixed(sys.argv[1])
    bad = 0
    for (t, b, R), e in sorted(rows.items()):
        if R > 3 or e["kind"] != "range":
            continue
        s, w = sphere(t, b, R), vlvw(t, b, R)
        tag = ""
        if e["lower_key"] == "a" and s != e["lo"]:
            tag = "MISMATCH-a"
        if e["lower_key"] == "b" and w != e["lo"]:
            tag = "MISMATCH-b"
        if e["lo"] < w:
            tag += " TABLE<VLVW"
        if tag:
            bad += 1
        print(t, b, R, e["lower_key"], e["lo"], e["hi"], "sphere", s, "vlvw", w, tag)
    print("flags", bad)
