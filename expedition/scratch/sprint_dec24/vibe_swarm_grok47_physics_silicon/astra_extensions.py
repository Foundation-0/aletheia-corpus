"""Independent matrix checks for the reverse-coupling and RMS optimum proofs."""
import numpy as np

rng = np.random.default_rng(484)
norm = np.linalg.norm


def reverse():
    count = off = 0
    cases = [(1, 1, 100, -90), (1, 1, 1, -1), (.05, .2, 3, 0),
             (1, 4, 5, .75), (1, 4, 0, 0)]
    for p, q, c, e in np.exp(rng.uniform(-2, 2, (400, 4))):
        cases.append((p, q, c, -e))
        cases.append((p, q, c, min(e, .95*p*q/c)))
    for p, q, c, e in cases:
        m, det = p+q, p*q-c*e
        b, delta = abs(c-e), np.hypot(p-q, c+e)
        L = np.array([[-p, c], [e, -q]])
        full, h = 1., 0.
        if delta > m:
            full = (m*m+b*b)/(2*b*np.sqrt(det)+m*delta)
            h = 2*(b*delta/(2*np.sqrt(det))-m)/(m*m+b*b)
        entry = abs(c)/(m+2*np.sqrt(det))
        I = np.eye(2)
        assert np.isclose(norm(np.linalg.inv(I-h*L), 2), full)
        assert np.isclose(abs(np.linalg.inv(I-L/np.sqrt(det))[0, 1]), entry)
        for x in np.exp(rng.uniform(-6, 5, 6)):
            t = x+m/2
            y2 = max(0., b*b/4-delta**2*(t*t/b**2+.25)) if b else 0.
            off += int(y2 > 0)
            yentry2 = max(0., det-m*m/4-t*t)
            ys = np.array([0., np.sqrt(y2), np.sqrt(yentry2), *rng.normal(size=5)])
            R = x*np.linalg.inv((x+1j*ys[:, None, None])*I-L)
            vals, ent = norm(R, 2, axis=(1, 2)), np.abs(R[:, 0, 1])
            assert vals.max() <= full+1e-9 and ent.max() <= entry+1e-9
            assert vals.max() <= vals[1]+1e-9 and ent.max() <= ent[2]+1e-9
            count += len(R)
    assert off > 0
    print(f"{len(cases)} real pairs, {count} resolvents, {off} off-axis optima at fixed x")


def nuclear(q, k):
    return np.linalg.svd(q @ k.T, compute_uv=False).sum()


def rms_optimum():
    for _ in range(80):
        a = np.exp(rng.uniform(-1, 1, 6))
        b = np.array([1., 2., 1., 3., 2., 1.])/a
        q, k = rng.normal(size=(2, 17, 6))
        q *= a
        k *= b
        G = np.zeros((6, 6))
        lower = 0.
        for idx in [[0, 2, 5], [1, 4], [3]]:
            u, v = q[:, idx], k[:, idx]
            lower += nuclear(u, v)
            r = np.linalg.qr(u, mode="r")
            w, s, _ = np.linalg.svd(r @ v.T, full_matrices=False)
            ideal = np.linalg.solve(r, w*np.sqrt(s))
            # Remove the right orthogonal factor of A @ ideal.
            o, t, _ = np.linalg.svd(a[idx, None]*ideal)
            G[np.ix_(idx, idx)] = o*t/a[idx, None]
        H = np.linalg.inv(G).T
        for gain, target in [(a, G), (b, H)]:
            col = gain[:, None]*target
            orth = col/norm(col, axis=0)
            assert np.allclose(orth.T @ orth, np.eye(6))
        assert np.allclose(q @ G @ (k @ H).T, q @ k.T)
        assert np.isclose(norm(q @ G)*norm(k @ H), lower)
        assert nuclear(q, k) <= lower+1e-9 <= norm(q, axis=0) @ norm(k, axis=0)+2e-9
    print("80 RMS folds attain the gain-product group bound with both Grams diagonal")



def flags():
    s = np.zeros((4, 4))
    s[0, 1:3] = 1
    s[1:3, 3] = [1, -1]
    assert not (s @ s).any()
    for rate, degree in [(1, 1), (2, 2)]:
        A = np.diag([1, 1, rate, 1])
        B = np.linalg.inv(np.eye(4)+A)
        assert bool((B @ s @ B @ s @ B).any()) == (degree == 2)
        for nu in [.5, .25]:
            exact = nu*np.linalg.inv(nu*(np.eye(4)+A)-s)
            assert np.allclose(exact, sum(B @ np.linalg.matrix_power(s @ B/nu, j)
                                          for j in range(degree+1)))
    for n in range(2, 10):
        for _ in range(10):
            d = 1+rng.random(n)
            f = -rng.random(n-1)
            t = np.diag(d)+np.diag(f, 1)
            lam = rng.random()
            prev, cur = 1., d[0]**2-lam
            for i in range(1, n):
                prev, cur = cur, (d[i]**2+f[i-1]**2-lam)*cur-(d[i-1]*f[i-1])**2*prev
            assert np.isclose(cur, np.linalg.det(t.T @ t-lam*np.eye(n)))
    print("Signed diamond and 80 chain determinant recurrences passed")


if __name__ == "__main__":
    reverse()
    rms_optimum()
    flags()
