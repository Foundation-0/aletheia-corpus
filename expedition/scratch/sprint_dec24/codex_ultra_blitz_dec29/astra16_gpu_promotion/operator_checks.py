"""Post-seal CPU cross-checks. No data-dependent threshold or selection changes."""

from common import C, need


def checks():
    import torch

    from equilibrium import optimum, solve

    gen = torch.Generator().manual_seed(16001)
    f64 = torch.float64
    # Compare the adaptive formula with the other representation of the root.
    b = torch.tensor([-2.5, -1.0, -0.19, 0.0, 0.19, 1.0, 2.5], dtype=f64)
    a = torch.linspace(0.95, 1.05, len(b), dtype=f64)
    q = C * C * (a * a + b * b)
    g = optimum(a, b)
    residual = b * q * g * g - 2 * a * q * g - b * (1 + q)
    need(
        residual.abs().max().item() < 1e-14 and g[3].item() == 0.0,
        "adaptive stationary point",
    )

    def rho(z):
        u = C * (1 + 1j * z) * (a + 1j * b)
        return abs((1 - u) / (1 + u))

    nz = b != 0
    need(
        (g[nz] * b[nz] < 0).all().item() and (rho(g)[nz] < rho(0.0)[nz]).all().item(),
        "optimal sign",
    )
    need((rho(g) <= rho(-2.0)).all().item(), "fixed competitor")
    n = 23
    rhs = torch.randn((1, n, 1), dtype=torch.complex128, generator=gen)
    a = torch.full(rhs.shape, 1.025, dtype=f64)
    b = 0.12 + 0.14 * torch.rand(rhs.shape, dtype=f64, generator=gen)
    eye = torch.eye(n, dtype=torch.complex128)

    class Capture:
        fixed = False

        def __init__(self):
            self.samples = []

        def tick(self, adj, k, norm, err, done, rescued):
            self.samples.append((norm, err))

    count = 0
    for d in (1, 2, 4, 8):
        for adj in (False, True):
            L = 1.025 * eye - torch.diag(b[0, d:, 0], -d)
            if adj:
                L = L.T
            r = rhs.flatten()
            # Reference at every recorded tick via direct dense operators.
            for arm, scale in [
                ("DilatedDiff", None),
                ("DilatedInertial", 1.0),
                ("DilatedUnderdamped", 0.7),
            ]:
                mon = Capture()
                output = solve(rhs, a, b, arm, d, "wave", adj, mon)
                x = torch.zeros_like(r)
                v = torch.zeros_like(r)
                for norm, err in mon.samples:
                    if scale is None:
                        x = torch.linalg.solve(
                            eye + C * L, (eye - C * L) @ x + 2 * C * r
                        )
                    else:
                        half = v + C * (r - L @ x)
                        damp = half * torch.exp(
                            torch.tensor(-4 * C * scale * 1.025**0.5, dtype=f64)
                        )
                        x = x + C * (half + damp)
                        v = damp + C * (r - L @ x)
                    need(
                        abs(norm - (x.norm() / r.norm()).item()) < 1e-12
                        and abs(err - ((r - L @ x).norm() / r.norm()).item()) < 1e-12,
                        "dense reference trace",
                    )
                need(
                    torch.allclose(x, output.flatten(), atol=1e-12, rtol=0),
                    "dense reference",
                )
                count += 1
    return count
