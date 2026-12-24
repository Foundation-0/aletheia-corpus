import json
import os
from pathlib import Path

from corpus import corpus
from language import encode
from models import LM
from ops import T, boundary, decay, eye, ridge, t
from recall import batch, snippets


def serial(q, k, v, g, c=128, lam=0.01):
    a = b = 0
    reads = []
    for qi, ki, vi in zip(*(x.split(c, 2) for x in (q, k, v))):
        a = g * a + lam * eye(k)
        b = g * b
        if not reads:
            b = t.zeros_like(T(ki) @ vi)
        reads.append(qi @ t.linalg.solve(a, b))
        a = a + T(ki) @ ki
        b = b + T(ki) @ vi
    return t.cat(reads, 2)


def check(device):
    t.manual_seed(17)
    q, k, v = [
        t.randn(2, 3, 512, 8, dtype=t.float64, device=device) / 3 for _ in range(3)
    ]
    g = decay(device, q.dtype)
    ref = serial(q, k, v, g.squeeze(2))
    out = boundary(q, k, v, g)
    error = float((ref - out).abs().max())
    assert error < 1e-10 and not out[:, :, :128].count_nonzero()
    differences = []
    for i in range(0, 512, 128):
        kk, vv = k.clone(), v.clone()
        kk[:, :, i:] += 1
        vv[:, :, i:] += 2
        differences.append(
            float(
                (boundary(q, kk, vv, g)[:, :, : i + 128] - out[:, :, : i + 128])
                .abs()
                .max()
            )
        )
    assert not any(differences)

    def err(x):
        return float((x - ref).abs().max())

    future = v.clone()
    future[:, :, 16:] += 1
    faults = dict(
        inclusive_chunk=err(out.roll(-128, 2)),
        swapped_heads=err(boundary(q, k, v, g.flip(1))),
        flattened_decay=err(boundary(q, k, v, 0.98)),
        shuffled_writes=err(boundary(q, k, v.roll(1, 2), g)),
        wrong_regularizer=err(boundary(q, k, v, g, lam=1.0)),
        unmasked_innovations=float(
            (
                ridge(q, k, v, gamma=g, leak=True)[:, :, :16]
                - ridge(q, k, future, gamma=g, leak=True)[:, :, :16]
            )
            .abs()
            .max()
        ),
    )
    assert all(value > 1e-5 for value in faults.values()), faults
    return dict(
        reference_error=error,
        current_and_future_kv_diffs=differences,
        faults=faults,
        threshold=1e-5,
    )


def cpu():
    assert os.environ.get("CUDA_VISIBLE_DEVICES") == "" and not t.cuda.is_initialized()
    t.set_num_threads(2)
    report = check("cpu")
    args = tuple(
        t.randn(1, 3, 12, 4, dtype=t.double, requires_grad=True) for _ in range(3)
    )
    report["gradcheck"] = t.autograd.gradcheck(
        lambda *a: boundary(*a, decay("cpu", t.double), C=4), args, fast_mode=True
    )
    g = decay("cpu")
    q, k, v = [t.randn(1, 3, 512, 8) for _ in range(3)]
    y = boundary(q, k, v, g)
    for i in range(1, 512):
        u = [x.clone() for x in (q, k, v)]
        for x in u:
            x[:, :, i:] += 1
        assert t.equal(boundary(*u, g)[:, :, :i], y[:, :, :i])
    report["exact_prefix"] = 511
    docs = corpus()
    train, test = [docs[k][0] for k in ("train", "test")]
    report["tiles"] = {
        n: [len(encode(ds, n, 8192 // n, "cpu")) for ds in (train, test)]
        for n in (2048, 4096)
    }
    report["params"] = {}
    for kind in ["repaired", "nope", "gamma", "window", "delta", "hybrid"]:
        model = LM(kind, 512, 1)
        report["params"][kind] = model.params
        loss = model(t.randint(256, (1, 512))).square().mean()
        loss.backward()
        assert all(
            p.grad is not None and p.grad.isfinite().all() for p in model.parameters()
        )
        if kind == "hybrid":
            assert all(b.gate.grad.abs().min() > 0 for b in model.blocks)
        if kind in ("window", "hybrid", "delta"):
            model = LM(kind, 4096, 2, True)
            report["params"][kind + "_recall"] = model.params
            x, k, q, y = batch(
                model, snippets(train, "cpu"), t.Generator().manual_seed(17)
            )
            assert (k @ k.mT - (0.8 + 0.2 * t.eye(48))).abs().max() < 1e-5
            assert int(model.queries.min() - model.definitions.max()) > 3 * 511
            with t.no_grad():
                z = model(x, k, q)
                assert z.shape == (2, 48, 256) and z.isfinite().all()
                if kind == "window":
                    x[:, model.definitions] += 1
                    assert t.equal(z, model(x % 256, k, q))
    report.update(
        cuda_visible_devices=os.environ["CUDA_VISIBLE_DEVICES"],
        cuda_initialized=t.cuda.is_initialized(),
    )
    assert not report["cuda_initialized"]
    Path("cpu_checks.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    cpu()
