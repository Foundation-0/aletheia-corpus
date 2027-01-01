"""Exact rational G2 band certificates and NumPy checks of G2/G3 optima."""
from fractions import Fraction as F
import numpy as np
from astra_replay import data, rotate, norm, nuclear


def defect_sign(matrix, weight):
    """Return +1 for strict contraction, -1 for gain, reject singular cases."""
    n = len(matrix)
    g = [[int(i == j) - weight * sum(row[i]*row[j] for row in matrix)
          for j in range(n)] for i in range(n)]
    a = g[0][0]
    b = a*g[1][1]-g[0][1]**2
    minors = [a, b]
    if n == 3:
        minors.append(b*g[2][2] + 2*g[0][1]*g[0][2]*g[1][2]
                      - a*g[1][2]**2 - g[1][1]*g[0][2]**2)
    assert all(minors)
    return 1 if min(minors) > 0 else -1


def bands():
    v, w = F(99,100), F(32,33)
    s, t = F(4,3), F(7,3)
    # Squared Frobenius bounds valid on the entire remaining tail.
    assert (2+s*s)*v**160 < 1
    assert 4*(3+2*t*t+t**4/4)*w**160 < 1
    observed = [[], [], [], []]
    for k in range(1,40):
        u, z = v**k, w**k
        for j, (x,y) in enumerate(((u**9,u), (u,u**9))):
            if defect_sign([[x*x, s*y*(x-y)], [0,y*y]], 1) < 0:
                observed[j].append(k)
        m = [[z**22, t*(z**15-z**8), t*t/2*(z**12-2*z**5+z**2)],
             [0,z**8,t*(z**5-z**2)], [0,0,z**2]]
        for j, weight in enumerate((1,4), 2):
            if defect_sign(m, weight) < 0:
                observed[j].append(k)
    assert observed == [list(range(4,18)), [], [2,*range(8,14)], list(range(1,32))]
    print("Exact gain sets for all positive integers", observed)


def pseudospectrum():
    delta = np.hypot(.15,3)
    expected = [.132099111596, .272884886567, .437138564695,
                .678974210927, 1.200706916927, 1.877341793794]
    for eps, target in zip((.02,.05,.1,.2,.5,1),expected):
        x = (np.sqrt((delta+2*eps)**2-9)-.25)/2
        assert abs(x-target) < 1e-12
        a = np.array([[x+.05,-3],[0,x+.20]])
        assert abs(np.linalg.svd(a, compute_uv=False)[-1]-eps) < 1e-14
    print("Six pseudospectral boundaries passed")


def folded_tables(q, k, qr, kr):
    """Construct full-rank plane optimizers and apply precomputed tables."""
    out_q, out_k = np.empty_like(q), np.empty_like(k)
    for i in range(0, q.shape[1], 2):
        sl = slice(i,i+2)
        r = np.linalg.qr(qr[:,sl], mode="r")
        u, sigma, _ = np.linalg.svd(r @ kr[:,sl].T, full_matrices=False)
        h = np.linalg.solve(r, u*np.sqrt(sigma))
        if np.linalg.det(h) < 0:
            h[:,0] *= -1
        scale = np.sqrt(np.linalg.det(h))
        t = np.arange(len(q)) * 1e4**(-i/q.shape[1])
        c, s = np.cos(t), np.sin(t)
        rotation = np.stack([c,s,-s,c],axis=1).reshape(-1,2,2)
        # Offline coefficients. A determinant-one table suffices with
        # reciprocal scalar scales already folded into Q and K weights.
        table = rotation @ (h/scale)
        dual = table[:,::-1,::-1].copy()
        dual[:,0,1] *= -1
        dual[:,1,0] *= -1
        assert np.allclose(scale*table,rotation@h)
        assert np.allclose(dual/scale,rotation@np.linalg.inv(h).T)
        out_q[:,sl] = np.einsum("ni,nij->nj",q[:,sl]*scale,table)
        out_k[:,sl] = np.einsum("ni,nij->nj",k[:,sl]/scale,dual)
    return out_q, out_k


def post():
    print("Post-RoPE     raw        fold        diagonal     plane_GL     GL")
    for name, q, k in data():
        q0, k0 = q, k
        q, k = rotate(q), rotate(k)
        score = q @ k.T
        a, b = norm(q,axis=0), norm(k,axis=0)
        scale = np.sqrt(b/a)
        assert norm((q*scale)@(k/scale).T-score) < 1e-13*norm(score)
        assert np.isclose(norm(q*scale)*norm(k/scale),a@b, rtol=1e-13)
        planes = [(q[:,i:i+2],k[:,i:i+2]) for i in range(0,64,2)]
        vals = np.array([norm(q)*norm(k),sum(norm(u)*norm(v) for u,v in planes),
                         a@b,sum(nuclear(u,v) for u,v in planes),nuclear(q,k)])/norm(score)
        fq, fk = folded_tables(q0,k0,q,k)
        residual = norm(fq@fk.T-score)/norm(score)
        assert residual < 1e-11
        assert np.isclose(norm(fq)*norm(fk)/norm(score),vals[3],rtol=1e-12)
        print(f"table score residual {residual:.3g}")
        assert np.all(np.diff(vals) <= 1e-10)
        if name == "intraplane":
            assert vals[-1] > vals[0]/2 and abs(vals[2]-7.542505) < 1e-6
        print(f"{name:11s}",*(f"{x:11.6f}" for x in vals))


if __name__ == "__main__":
    bands()
    pseudospectrum()
    post()
