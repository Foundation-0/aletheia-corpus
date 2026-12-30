"""Build memory circuits using the pin's observables and noise on an explicit shared schedule."""

import sys, json
from pathlib import Path
import numpy as np
import stim

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "official" / "verify"))
import circuit_tools as ct


def build(source):
    a = json.loads(source.read_text())
    n = len(a["coordinates"])
    d = int(source.stem.split("-")[2])
    out = ROOT / "inputs" / source.stem.removesuffix("-single")
    out.mkdir(parents=True, exist_ok=True)

    def matrix(rows):
        return np.array([[i in row for i in range(n)] for row in rows], dtype=np.uint8)

    hx, hz = map(matrix, (a["X"], a["Z"]))
    np.savez(
        out / "code.npz", hx=hx, hz=hz, coords=np.asarray(a["coordinates"], dtype=float)
    )
    for basis in "XZ":
        anchor = ct.build_css_memory(hx, hz, d, basis)
        c = stim.Circuit()
        x = list(range(n, n + len(hx)))
        z = list(range(n + len(hx), n + len(hx) + len(hz)))
        g = a["flags"]
        f = (len(x) + len(z)) * g

        def flag(i, h):
            return n + len(x) + len(z) + i * g + h

        xf = [flag(i, h) for i in range(len(x)) for h in range(g)]
        zf = [flag(i, h) for i in range(len(x), len(x) + len(z)) for h in range(g)]
        suffix = "X" if basis == "X" else ""
        c.append("R" + suffix, range(n))
        for _ in range(d):
            c.append("TICK")
            c.append("RX", x)
            c.append("R", z)
            if f:
                c.append("R", xf)
                c.append("RX", zf)
            for layer, boundary in zip(a["schedule"], a["flag_schedule"], strict=True):
                c.append("TICK")
                gates = layer + [[i, flag(i, h)] for i, h in boundary]
                c.append(
                    "CX",
                    [
                        q
                        for i, j in gates
                        for q in ((n + i, j) if i < len(hx) else (j, n + i))
                    ],
                )
            c.append("TICK")
            c.append("MX", x)
            c.append("M", z)
            if f:
                c.append("M", xf)
                c.append("MX", zf)
                for i in range(-f, 0):
                    c.append("DETECTOR", [stim.target_rec(i)])
        c.append("TICK")
        c.append("M" + suffix, range(n))
        for gate in anchor:
            if gate.name in ("DETECTOR", "OBSERVABLE_INCLUDE"):
                if not f:
                    c.append(gate)
                else:

                    def adjust(t):
                        r = len(x) + len(z)
                        pos = t.value + d * r + n
                        return stim.target_rec(
                            t.value if pos >= d * r else t.value - (d - pos // r) * f
                        )

                    c.append(
                        gate.name,
                        [adjust(t) for t in gate.targets_copy()],
                        gate.gate_args_copy(),
                    )
        noisy = ct.apply_noise(c, n)
        noisy.to_file(out / f"memory_{basis.lower()}.stim")
        dem = ct.derive_dem(noisy)
        h, l = ct.dem_matrices(dem)
        table = {}
        for i, (syndrome, logical) in enumerate(zip(h.T, l.T)):
            table.setdefault(syndrome.tobytes(), {}).setdefault(logical.tobytes(), i)
        bad = [list(t.values()) for t in table.values() if len(t) > 1]
        print(
            source,
            basis,
            dem.num_errors,
            "one-fault logical",
            any(any(key) for key in table.get(bytes(h.shape[0]), {})),
            "two-fault collisions",
            len(bad),
            bad[:2],
            flush=True,
        )
    return out


if __name__ == "__main__":
    for file in sys.argv[1:]:
        build(Path(file))
