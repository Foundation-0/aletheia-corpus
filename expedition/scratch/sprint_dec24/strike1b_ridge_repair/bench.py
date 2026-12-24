import statistics

from common import SEEDS, emit, sync, t
from models import F, flash, local, window_mask
from ops import boundary, decay, delta, ridge


def measure(seed, n):
    t.manual_seed(seed)
    q, k, v, dy = [t.randn(2, 3, n, 64, device="cuda") for _ in range(4)]
    q, k = [F.normalize(x, dim=-1) for x in (q, k)]
    inputs = (q, k, v)
    for x in inputs:
        x.requires_grad_()
    g = decay(q.device)
    mask = window_mask(n, 2).cuda()
    mixers = dict(
        flash=lambda: flash(q * 8, k * 8, v),
        window=lambda: local(q * 8, k * 8, v, mask),
        delta=lambda: delta(q, k, v),
        ridge64=lambda: ridge(q, k, v, gamma=0.98),
        boundary=lambda: boundary(q, k, v, g),
        mixed=lambda: boundary(q, k, v, g, mixed=True),
    )
    with t.no_grad():
        ref = mixers["boundary"]()
        mixed_error = float((mixers["mixed"]() - ref).norm() / ref.norm())

    def step(fn):
        for x in inputs:
            x.grad = None
        out = fn()
        out.backward(dy)
        return out

    names = list(mixers)
    i = SEEDS.index(seed) * 2
    for kind in names[i:] + names[:i]:
        fn = mixers[kind]
        for _ in range(6):
            step(fn)
        times = []
        for _ in range(21):
            start = sync()
            y = step(fn)
            times.append(1000 * (sync() - start))
        assert all(t.isfinite(x).all() for x in (y, q.grad, k.grad, v.grad))
        emit(
            "bench",
            seed=seed,
            L=n,
            kind=kind,
            ms=statistics.median(times),
            samples=times,
            mixed_relative_l2=mixed_error if kind == "mixed" else None,
        )


def run():
    for seed in SEEDS:
        for n in [4096, 8192]:
            measure(seed, n)
