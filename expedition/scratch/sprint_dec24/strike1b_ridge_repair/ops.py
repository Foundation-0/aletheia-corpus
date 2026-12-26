"""Chunked updates. Leading dimensions denote independent streams (e.g. batch, head)."""

import torch as t


def T(x):
    return x.transpose(-1, -2)


def eye(x, n=None):
    return t.eye(n or x.size(-1), dtype=x.dtype, device=x.device)


def factor(a):
    return t.linalg.cholesky_ex(a).L


def solve(a, b):
    return t.cholesky_solve(b, factor(a))


def discounted(x, gamma):
    # Prefix along chunk axis. Doubling avoids inverse powers of gamma.
    if not t.is_tensor(gamma) and gamma == 1:
        return x.cumsum(-3)
    s = 1
    while s < x.size(-3):
        x = t.cat(
            [x[..., :s, :, :], x[..., s:, :, :] + gamma**s * x[..., :-s, :, :]], -3
        )
        s *= 2
    return x


def prior(x, gamma):
    return t.cat(
        [t.zeros_like(x[..., :1, :, :]), discounted(x, gamma)[..., :-1, :, :] * gamma],
        -3,
    )


def whiten_right(x, l):
    return T(t.linalg.solve_triangular(l, T(x), upper=False))


def innovations(q, k, v, l, w, leak=False):
    # l l' = A_prior. Each column j after the triangular solves uses only
    # observations through j. The top-left block of chol(G) is chol(G_prefix).
    u = whiten_right(k, l)
    h = factor(eye(k, k.size(-2)) + u @ T(u))
    r = t.linalg.solve_triangular(h, v - k @ w, upper=False)
    z = whiten_right(whiten_right(q, l) @ T(u), h)
    return q @ w + (z if leak else z.tril()) @ r


def ridge(q, k, v, C=64, gamma=1.0, lam=0.01, leak=False):
    shape = (*q.shape[:-1], v.size(-1))
    q, k, v = [x.unflatten(-2, (-1, C)) for x in (q, k, v)]
    reg = lam * eye(k)
    a = prior(T(k) @ k + reg, gamma) + reg
    b = prior(T(k) @ v, gamma)
    l = factor(a)
    w = t.cholesky_solve(b, l)
    return innovations(q, k, v, l, w, leak).reshape(shape)


def delta_blocks(k, v, beta):
    # Solve for the writes e_i = beta*(v_i - k_i S_in - sum_{j<i} k_i k_j' e_j)
    c = k.size(-2)
    m = (beta * (k @ T(k))).tril(-1) + eye(k, c)
    a, b = t.linalg.solve_triangular(
        m, beta * t.cat((k, v), -1), upper=False, unitriangular=True
    ).split([k.size(-1), v.size(-1)], -1)
    return a, b


def delta(q, k, v, C=64, beta=1.0):
    shape = (*q.shape[:-1], v.size(-1))
    q, k, v = [x.unflatten(-2, (-1, C)) for x in (q, k, v)]
    a, b = delta_blocks(k, v, beta)
    # Parallel prefix of affine maps S -> M S + D.
    m = eye(k) - T(k) @ a
    d = T(k) @ b
    s = 1
    while s < k.size(-3):
        right = m[..., s:, :, :]
        d = t.cat((d[..., :s, :, :], d[..., s:, :, :] + right @ d[..., :-s, :, :]), -3)
        m = t.cat((m[..., :s, :, :], right @ m[..., :-s, :, :]), -3)
        s *= 2
    state = t.cat((t.zeros_like(d[..., :1, :, :]), d[..., :-1, :, :]), -3)
    return (q @ state + (q @ T(k)).tril() @ (b - a @ state)).reshape(shape)


GAMMA = (0.25, 0.70, 0.96)


def decay(device, dtype=t.float32):
    return t.tensor(GAMMA, device=device, dtype=dtype).view(1, 3, 1, 1, 1)


class SymmetricSolve(t.autograd.Function):
    """For SPD A only. dW=A^-1(dB-dA W), with symmetric dA."""

    @staticmethod
    def forward(ctx, a, b):
        l = factor(a)
        w = t.cholesky_solve(b, l)
        ctx.save_for_backward(l, w)
        return w

    @staticmethod
    def backward(ctx, dy):
        l, w = ctx.saved_tensors
        db = t.cholesky_solve(dy, l)
        da = -db @ T(w)
        return (da + T(da)) * 0.5, db


def boundary(q, k, v, gamma, lam=0.01, C=128, mixed=False):
    """Only preceding chunks. Strike 1 prior adds lambda I at each chunk start.
    Discard final unused write. No token-level innovation or current-chunk K/V path.
    """
    qb, kb, vb = [x.unflatten(-2, (-1, C)) for x in (q, k, v)]
    kb, vb = kb[:, :, :-1], vb[:, :, :-1]
    reg = lam * eye(k)
    gram = T(kb) @ kb
    cross = (T(kb.bfloat16()) @ vb.bfloat16()).float() if mixed else T(kb) @ vb
    ab = gamma * discounted(t.cat((gram + reg, cross), -1), gamma)
    a, b = ab.split((k.size(-1), v.size(-1)), -1)
    w = SymmetricSolve.apply(a + reg, b.contiguous())
    qry = qb[:, :, 1:]
    read = (qry.bfloat16() @ w.bfloat16()).float() if mixed else qry @ w
    return t.nn.functional.pad(read.flatten(2, 3), (0, 0, C, 0))
