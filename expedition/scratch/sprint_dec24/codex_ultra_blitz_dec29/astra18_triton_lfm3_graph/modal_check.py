"""Additional offline control of the modal algebra, independent of CUDA code."""

import numpy as np
from protocol import C, need


def check():
    n = 128
    k = np.arange(1, n + 1)
    theta = k * np.pi / (n + 1)
    Q = (
        (1j ** ((k - 1) % 4))[:, None]
        * np.sin(np.outer(k, theta))
        * np.sqrt(2 / (n + 1))
    )
    S = np.eye(n, k=-1)
    J = (S - S.T) / 2
    omega = -np.cos(theta)
    need(np.max(np.abs(J @ Q - Q * (1j * omega))) < 1e-12, "skew eigenbasis")
    need(np.max(np.abs(Q.conj().T @ Q - np.eye(n))) < 1e-12, "unitary")
    gen = np.random.default_rng(18025)
    a = 1.0
    b = 1.63
    table = {}
    for label, A, B, freq in [
        (
            "paired",
            np.array([[0.0, -1.0], [1.0, 0.0]]),
            np.array([[1.0, 1.0], [-1j, 1j]]) / np.sqrt(2),
            np.array([1.0, -1.0]),
        ),
        ("coupled", J, Q, omega),
    ]:
        op = a * np.eye(len(A)) + b * A
        r = gen.standard_normal((len(A), 16))
        g = gen.standard_normal(r.shape)
        x = np.linalg.solve(op, r)
        y = np.linalg.solve(op.T, g)
        w = b * freq
        if label == "paired":
            need(
                np.max(np.abs(x - (a * r - b * A @ r) / (a * a + b * b))) < 1e-13,
                "paired inverse",
            )
        for target, rhs, d in [(x, r, 1), (y, g, -1)]:
            rec = (B @ ((B.conj().T @ rhs) / (a + d * 1j * w)[:, None])).real
            need(np.max(np.abs(target - rec)) < 1e-12, "direct modal check")
        # Directional derivative of the objective along simultaneous changes in a,b.
        da, db = 0.5, -0.3
        tangent = -np.sum(y * (da * x + db * A @ x))

        def objective(h):
            return np.sum(
                g * np.linalg.solve(op + h * (da * np.eye(len(A)) + db * A), r)
            )

        need(
            abs((objective(1e-5) - objective(-1e-5)) / 2e-5 - tangent) < 1e-7,
            "skew VJP",
        )
        q = C * C * (a * a + w * w)
        u = (1 + q) / q
        gamma = -w * u / (a + np.sqrt(a * a + w * w * u))
        need(
            np.max(np.abs(w * q * gamma**2 - 2 * a * q * gamma - w * (1 + q))) < 1e-12,
            "stationary root",
        )
        for mode, z in [("base", np.zeros_like(w)), ("adaptive", gamma)]:
            z = C * (1 + 1j * z) * (a + 1j * w)
            M = (1 - z) / (1 + z)
            rho = np.abs(M)
            if mode == "base":
                previous = rho
            else:
                need((rho < previous).all(), "contraction")
            weights = np.abs(B.conj().T @ r) ** 2
            times = []
            for tol in [1e-4, 1e-6]:
                times.append(
                    next(
                        t
                        for t in range(1, 65)
                        if np.sum((rho ** (2 * t))[:, None] * weights)
                        < tol**2 * np.sum(weights)
                    )
                )
            table[label + "_" + mode] = times
    return table
