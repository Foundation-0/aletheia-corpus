"""Replay G3 skew_decomposition with corrected nuclear norms. NumPy only."""
import numpy as np

norm = np.linalg.norm


def nuclear(q, k):
    r, s = (np.linalg.qr(x, mode="r") for x in (q, k))
    return np.linalg.svd(r @ s.T, compute_uv=False).sum()


def rotate(x):
    z = x[:, ::2] + 1j * x[:, 1::2]
    z *= np.exp(1j * np.outer(np.arange(len(x)), 1e4 ** (-np.arange(32) / 32)))
    return np.stack((z.real, z.imag), axis=2).reshape(x.shape)


def data():
    rng = np.random.default_rng(482)

    def pair(n):
        return rng.normal(scale=1/8, size=(2, n, 64))

    # Consume the initial commutant study's random draws.
    rng.normal(size=(64, 64))
    pair(128)
    u = np.linalg.qr(rng.normal(size=(64, 64)))[0]
    if np.linalg.det(u) < 0:
        u[:, 0] *= -1
    yield "uniform", *pair(256)
    q, k = pair(256)
    scale = np.repeat(np.exp(2.5 * rng.normal(size=32)), 2)
    yield "interplane", q * scale, k / scale
    q, k = pair(256)
    scale = np.tile([np.sqrt(1000), 1 / np.sqrt(1000)], 32)
    yield "intraplane", q * scale, k / scale
    scale = np.r_[np.full(4, np.sqrt(1000)), np.ones(60)]
    for label, mix in (("aligned", np.eye(64)), ("mixed", u)):
        q, k = pair(256)
        yield label, (q * scale) @ mix, (k / scale) @ mix


def main():
    print("ensemble   static_raw static_sim static_GL2 static_GL gamma rotated_raw rotated_sim post_GL")
    for name, q, k in data():
        s = q @ k.T
        f = norm(s)
        raw = norm(q) * norm(k)
        sim = sum(norm(q[:, i:i+2]) * norm(k[:, i:i+2]) for i in range(0, 64, 2))
        gl2 = sum(nuclear(q[:, i:i+2], k[:, i:i+2]) for i in range(0, 64, 2))
        gl = nuclear(q, k)
        assert np.isclose(gl, np.linalg.svd(s, compute_uv=False).sum())
        assert np.all(np.diff([gl, gl2, sim, raw]) >= -1e-8)
        qr, kr = rotate(q), rotate(k)
        fr = norm(qr @ kr.T)
        if name == "intraplane":
            assert abs(raw/f - 3970.55) < .001 and abs(sim/f - 3963.658) < .001
        print(f"{name:10s}", *(f"{x:.7f}" for x in
              (raw/f, sim/f, gl2/f, gl/f, raw/gl, raw/fr, sim/fr, nuclear(qr, kr)/fr)))


if __name__ == "__main__":
    main()
