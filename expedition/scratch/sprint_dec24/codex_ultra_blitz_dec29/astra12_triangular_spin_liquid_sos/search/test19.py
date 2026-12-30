from bundle import run
import geometry as C

orig = C.terms


def restrict(n, d):
    pts = C.shape(n)
    core = set(C.shape(13))

    def ok(g):
        return all(pts[i] in core for e in g[0] for i in e)

    T = []
    for k, v in orig(n, d):
        if len(k) > 1:
            v = [g for g in v if ok(g)]
            if len(v) < 2:
                continue
        T.append((k, v))
    return T


C.terms = restrict
run(19, 2, [0.0], 105)
