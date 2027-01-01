"""Regression tests for ASTRA_THEOREMS.md. Requires NumPy, no bench imports."""
from fractions import Fraction as F
from math import gcd, sqrt, hypot, floor
import numpy as np

rng = np.random.default_rng(483)
op = lambda x: np.linalg.norm(x, 2)


def thresholds(x, y):
    qr = (1-x*x)*(1-y*y)/(x-y)**2
    return qr, qr*(1+x*x)*(1+y*y)/y**2


def retrace():
    assert thresholds(F(1, 2), F(1, 4)) == (F(45, 4), F(3825, 16))
    assert thresholds(F(2, 3), F(1, 3))[0] == F(40, 9)
    for n in range(2, 10):
        for _ in range(20):
            d = np.diag(rng.uniform(.05, .99, size=n))
            u = rng.normal(size=(n, n))
            r = np.linalg.solve(u, d @ u)
            for t, core in [(r, u), (r @ d, u @ d)]:
                defect = u @ u.T - d @ core @ core.T @ d
                assert (op(t) <= 1) == (np.linalg.eigvalsh(defect)[0] >= 0)
            i = n // 2
            x, y = np.diag(d)[:i], np.diag(d)[i:]
            b = rng.normal(size=(i, n-i))
            c = (x[:, None] - y) * b
            for p, h, q in [(x, c, y), (x*x, c*y, y*y)]:
                z = h / np.sqrt((1-p[:, None]**2)*(1-q**2))
                for ratio in [.99, 1.01]:
                    t = np.diag(np.r_[p, q])
                    t[:i, i:] = h * ratio / op(z)
                    assert (op(t) > 1) == (ratio > 1)
    print("Retracing: exact thresholds, 320 dense and 640 block tests passed")


def kreiss(p, q, c):
    m, delta = p+q, hypot(p-q, c)
    f = m*m+c*c
    if c*c <= 4*p*q:
        return 1., 0.
    return f/(2*c*sqrt(p*q)+m*delta), 2*(c*delta/(2*sqrt(p*q))-m)/f


def generators():
    for p, q, c in [(1, 1, 2), (.05, .2, 3), (.5, 2, 3), (1, 4, 3),
                    *np.exp(rng.uniform(-2, 2, (200, 3)))]:
        l = np.array([[-p, c], [0, -q]])
        k, h = kreiss(p, q, c)
        assert np.isclose(op(np.linalg.inv(np.eye(2)-h*l)), k)
        x = sqrt(p*q)
        assert np.isclose(x*np.linalg.inv(x*np.eye(2)-l)[0, 1], c/(sqrt(p)+sqrt(q))**2)
        for z in np.exp(rng.uniform(-5, 5, 12)) * (1+1j*rng.normal(size=12)):
            assert z.real*op(np.linalg.inv(z*np.eye(2)-l)) <= k+1e-11
    for nu in [.05, .5, .75, 1]:
        p, q = nu, 4*nu
        t = np.log(q/p)/(q-p)
        peak = 3*(np.exp(-p*t)-np.exp(-q*t))/(q-p)
        assert np.isclose(nu*peak, .4724703937105774)
        print(f"nu={nu} nu*K_entry={1/3:.8f} nu*K_full={nu*kreiss(p,q,3)[0]:.8f}")
    l = np.diag(np.ones(2), 1) - .5*np.eye(3)
    assert np.isclose(.25*np.linalg.inv(.25*np.eye(3)-l)[0, 2], 4/(27*.5**2))


def observations():
    count = 0
    for base in [2, 3, 5, 6, 10]:
        for m in range(1, 5):
            mod = base**m
            for r in range(m+1):
                h = base**r
                for s in [0, 1, 2, 3, 4, 5, 15, -7]:
                    for n in [1, 2, 3, mod//gcd(mod, h*s)]:
                        labels = {n*s*y % mod for y in range(0, mod, h)}
                        assert len(labels) == mod//gcd(mod, n*s*h)
                        count += 1
    mod = 4096
    bits = [(len({s*pow(3, -1, mod)*y % mod for y in range(0, mod, 16)})).bit_length()-1
            for s in [1, 3, 4]]
    assert bits == [8, 8, 6]
    def bins(width):
        return floor((1+width)/2)-floor((1-width)/2)+1
    assert [bins(F(x, 8)) for x in [7, 8, 9]] == [1, 2, 3]
    assert [bins(9.449407874/2**b) for b in [3, 4]] == [3, 1]
    flux = [F(0), F(2, 3), F(-3, 5), F(0)]
    loss = [F(2, 100)*4**j*(j+1) for j in range(3)]
    dt = [flux[j]-flux[j+1]-loss[j] for j in range(3)]
    assert sum(dt) == -sum(loss) < 0
    assert all(sum(dt[:j])+sum(loss[:j]) == -flux[j] for j in range(4))
    print(f"Projection: {count} counts, damped twin bits {bits}, endpoints and shell budgets passed")


def rot(t):
    c, s = np.cos(t), np.sin(t)
    return np.array([[c, s], [-s, c]])


def blocks(*mats):
    out = np.zeros((sum(map(len, mats)),)*2)
    i = 0
    for a in mats:
        out[i:i+len(a), i:i+len(a)] = a
        i += len(a)
    return out


def rms(x):
    return x / np.sqrt(np.mean(x*x, axis=1, keepdims=True)+1e-6)


def attention():
    q, k = rng.normal(size=(2, 19, 6))
    def position(x):
        return np.stack([v @ blocks(np.eye(2), rot(i), rot(.1*i)) for i, v in enumerate(x)])
    def scores(q, k):
        return position(q) @ position(k).T
    d = np.diag([4., .25])
    bad = blocks(np.eye(2), d, np.eye(2))
    assert not np.allclose(scores(q @ bad, k @ np.linalg.inv(bad).T), scores(q, k))
    assert not np.allclose(rms(q @ bad) @ rms(k @ np.linalg.inv(bad).T).T, rms(q) @ rms(k).T)
    g = blocks(rot(.42) @ d, 3*rot(.55), .5*rot(.2))
    def fold(x, gain, target):
        a = np.diag(gain) @ target
        new_gain = np.linalg.norm(a, axis=0)
        orth = a / new_gain
        assert np.allclose(orth.T @ orth, np.eye(6))
        return rms(x @ orth)*new_gain
    gains = np.array([1, 1, 2, 2, 3, 3])
    qg = fold(q, gains, g)
    kg = fold(k, gains, np.linalg.inv(g).T)
    assert np.allclose(scores(qg, kg), scores(rms(q)*gains, rms(k)*gains))
    assert abs((rot(.55).T @ d @ rot(.55))[0, 1]) > .1
    # Static conditioning and the best pure-plane scaling.
    a, b = q[:, 2:], k[:, 2:]
    norms = lambda x: np.linalg.norm(x.reshape(-1, 2, 2), axis=(0, 2))
    r = np.repeat(np.sqrt(norms(b)/norms(a)), 2)
    assert np.isclose(np.linalg.norm(a*r)*np.linalg.norm(b/r), norms(a) @ norms(b))
    assert np.isclose(op(d @ rot(.7))*op(np.linalg.inv(d @ rot(.7))), 16)
    # Centering and box routing. An adjacent key rounds onto the first in FP16.
    kr, qr = position(k), position(q)
    shift = qr @ kr.mean(0)
    assert np.allclose(qr @ (kr-kr.mean(0)).T, qr @ kr.T-shift[:, None])
    x = np.array([1., 1.+2**-13])
    approx = x.astype(np.float16).astype(float)
    assert approx.argmax() != x.argmax()
    e = 2**-11 * np.abs(x)
    assert approx[0]-e[0] <= approx[1]+e[1]
    repaired = approx + (x-approx).astype(np.float16).astype(float)
    assert np.array_equal(x, repaired)
    print("Attention: hybrid RMS, illegal folds, plane bound, centering and FP16 tie passed")


if __name__ == "__main__":
    retrace()
    generators()
    observations()
    attention()
