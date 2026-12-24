"""Replay Strike 3 Eq only. Score all clauses, including the signed-graph pin."""

import sys, shutil, hashlib
from pathlib import Path

here = Path(__file__).resolve().parent
prior = here.parent / "strike3_orthogonal_primitives"
sys.path[:0] = [str(here), str(prior)]
from meter import t, finish
import equilibrium as eq
from torch.nn import functional as F

precision = sys.argv[1:] == ["precision"]


def train(seed):
    eq.setup(seed)
    m = eq.Eq().cuda()
    # Match Strike 3 RNG consumption when creating the unused baseline.
    eq.Fixed()
    opt = t.optim.AdamW(m.parameters(), lr=0.002, fused=True)
    for _ in range(500):
        inputs, y, order, _ = eq.family(12, 128)
        target = (y.scatter(1, order, y) > 0).float()
        opt.zero_grad(set_to_none=True)
        loss = sum(F.binary_cross_entropy_with_logits(m(*inputs, k), target) for k in (12, None)) * 0.5
        loss.backward()
        t.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
        opt.step()
    return m.eval(), float(loss.detach())


def signed(m, n, b, cycle):
    (feat, H), truth, order, edges = eq.family(n, b)
    if cycle:
        r = t.arange(b, device="cuda")
        a, z = order[:, 0], order[:, -1]
        H[r, a, z] = H[r, z, a] = (truth[:, 0] * truth[:, -1]).float()
        feat = t.stack([feat[:, :, 0], H.abs().sum(-1), H.sum(-1)], -1)
    if precision:
        feat, H = feat.double(), H.double()

    def assess(z):
        logits = m.decoder(z).squeeze(-1).gather(1, order)
        y = t.where(logits > 0, 1, -1)
        good = (y[:, 0] == truth[:, 0]) & ((y[:, 1:] * y[:, :-1]) == edges).all(1)
        if cycle:
            good &= y[:, 0] * y[:, -1] == truth[:, 0] * truth[:, -1]
        if not t.equal(good, (y == truth).all(1)):
            raise ValueError("signed clauses")
        return good, (y == truth).float().mean(), logits

    return *m.system(feat, H), assess


def general(n, b, model):
    # Planted satisfiable 2-CNF. Randomly ordered cycle plus 2n extra edges.
    # Literal values u,v in {-1,1}. (u+v-1)^2 = 1+8*[both false].
    # Continuous ridge relaxation has a monotone operator, no learned decoder.
    def draw(k, *dims):
        return t.randint(k, (b, *dims), device="cuda")

    pin = draw(2, n) * 2 - 1
    order = t.rand(b, n, device="cuda").argsort(1)
    i = draw(n, 2 * n)
    j = (i + 1 + draw(n - 1, 2 * n)) % n
    i, j = t.cat([order, i], 1), t.cat([order.roll(1, 1), j], 1)
    mode = draw(3, 3 * n)
    a = pin.gather(1, i) * t.where(mode == 0, -1, 1)
    c = pin.gather(1, j) * t.where(mode == 1, -1, 1)

    def sat(y):
        return (y.gather(1, i) * a > 0) | (y.gather(1, j) * c > 0)

    if not sat(pin).all():
        raise ValueError("invalid planting")
    M = t.zeros(b, 3 * n, n, device="cuda").scatter_(2, i[:, :, None], a.float()[:, :, None])
    M.scatter_(2, j[:, :, None], c.float()[:, :, None])

    def assess(z):
        logits = z.squeeze(-1)
        ok = sat(t.where(logits > 0, 1, -1))
        return ok.all(1), ok.float().mean(), logits

    if precision:
        lap = M.mT @ M
        degree = lap.diagonal(dim1=-2, dim2=-1)
        H = t.diag_embed(degree) - lap
        feat = t.stack((M.sum(1), degree, H.sum(-1)), -1)
        return *model.system(feat, H), lambda z: assess(model.decoder(z))
    return M.mT @ M + 0.01 * t.eye(n, device="cuda"), M.sum(1).unsqueeze(-1), assess


def measure(A, b, assess):
    def score(z):
        good, fraction, logits = assess(z)
        residual = (A @ z - b).norm(dim=(1, 2)).mean()
        if not t.isfinite(residual) or not t.isfinite(logits).all():
            raise ValueError("nonfinite")
        return dict(
            correct=int(good.sum()),
            fraction=float(fraction),
            zeros=int((logits == 0).sum()),
            residual=float(residual),
        )

    report = {"direct": score(t.linalg.solve(A, b))}
    for alpha in (0.01, 0.05, 1.0):
        inv, info = t.linalg.inv_ex(t.eye(A.size(-1), device="cuda") + alpha * A)
        if info.any():
            raise ValueError("singular")
        z = t.zeros_like(b)
        steps = []
        for k in range(1, 65):
            z = inv @ (z + alpha * b)
            if k in (8, 16, 32, 64):
                steps.append(score(z))
        counts = [r["correct"] for r in steps]
        report[str(alpha)] = dict(steps=steps, strict=all(x < y for x, y in zip(counts, counts[1:])))
    return report


def profiler():
    flags = [x for x in Path("/proc/driver/nvidia/params").read_text().splitlines() if "Profiling" in x]
    out = dict(
        ncu=shutil.which("ncu"),
        nsys=shutil.which("nsys"),
        driver=flags,
        activities=sorted(str(a) for a in t.profiler.supported_activities()),
    )
    try:
        with t.profiler.profile(
            activities=[t.profiler.ProfilerActivity.CPU, t.profiler.ProfilerActivity.CUDA]
        ) as prof:
            x = t.ones(64, 64, device="cuda")
            x @ x
            t.cuda.synchronize()
        out["cuda_events"] = sum("CUDA" in str(e.device_type) for e in prof.events())
        out["cpu_events"] = sum("CPU" in str(e.device_type) for e in prof.events())
    except Exception as err:
        out["error"] = str(err)
    return out


rows = []
for seed in (17, 29, 43):
    model, loss = train(seed)
    with t.no_grad():
        for n in (64, 128):
            for kind in ("path", "cycle", "general"):
                eq.setup(seed * 10000 + n)
                if kind == "general":
                    args = general(n, 512, model.float())
                else:
                    args = signed(model.double() if precision else model, n, 512, kind == "cycle")
                result = measure(*args)
                rows.append(dict(seed=seed, n=n, batch=512, kind=kind, train_loss=loss, results=result))
                print(
                    seed,
                    n,
                    kind,
                    result["direct"]["correct"],
                    [[s["correct"] for s in result[a]["steps"]] for a in ("0.01", "0.05", "1.0")],
                    flush=True,
                )
finish(
    "precision" if precision else "hard",
    dict(
        profiler={} if precision else profiler(),
        rows=rows,
        prior_sha256={
            p: hashlib.sha256((prior / p).read_bytes()).hexdigest() for p in ("common.py", "equilibrium.py")
        },
        fraction="variable accuracy on signed families, clause accuracy on general",
    ),
)
