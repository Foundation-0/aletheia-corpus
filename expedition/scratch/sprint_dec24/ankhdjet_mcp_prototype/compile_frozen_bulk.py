"""Compile the frozen ternary bulk through the real ankhdjet compiler.

Runs with a numpy-capable interpreter against the read-only portal checkout.
Emits .wmat mask programs and layer/model manifests consumed by the pure-stdlib
ankhdjet_mcp_prototype.py verifier. Never writes inside the portal.
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PORTAL = HERE.parents[1] / "portals" / "ankhdjet_portal"
sys.path.insert(0, str(PORTAL))

import numpy as np
from ankhdjet.backend.macro_grid import emit_layer_grid
from ankhdjet.backend.wmat import emit_wmat, load_wmat
from ankhdjet.frontend.ir import Layer, LayerType, QuantScheme, WeightTensor


def lcg(seed: int, count: int):
    state = seed & 0xFFFFFFFFFFFFFFFF
    out = []
    for _ in range(count):
        state = (6364136223846793005 * state + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        out.append(((state >> 33) & 0xFFFFFFFF) / 4294967296.0)
    return out


def main() -> None:
    d = 128
    r = np.random.default_rng(325)
    W_fp = r.normal(0.0, 1.0, size=(d, d))
    # Structured low-rank context-shift basis so real tasks have signal.
    u = np.cos(np.linspace(0.0, 3.0 * np.pi, d))
    v = np.sin(np.linspace(0.0, 2.0 * np.pi, d))
    W_fp += 0.35 * np.outer(u, v)
    # BitNet b1.58 absmean-style threshold tuned to 0.422 zero fraction
    # (the published microsoft/bitnet-b1.58-2B-4T zero fraction).
    absmean = float(np.mean(np.abs(W_fp)))
    thresh = 0.55 * absmean
    W = np.zeros((d, d), dtype=np.int8)
    W[W_fp > thresh] = 1
    W[W_fp < -thresh] = -1
    # Frozen additive-key dictionary rows (compiled into the same mask):
    # row p in 0..7 holds +1 at col p; row 8+q holds +1 at col 8+q.
    for p in range(8):
        W[p, :] = 0
        W[8 + p, :] = 0
        W[p, p] = 1
        W[8 + p, 8 + p] = 1
        W_fp[p, :] = 0.0
        W_fp[8 + p, :] = 0.0
        W_fp[p, p] = 1.0
        W_fp[8 + p, 8 + p] = 1.0
    # Embed the real signed-off quantized weight tile verbatim in chunk (1,1).
    real_tile = load_wmat(PORTAL / "weights" / "test0.wmat")
    W[64 : 64 + real_tile.shape[0], 32 : 32 + real_tile.shape[1]] = real_tile
    W_fp[64 : 64 + real_tile.shape[0], 32 : 32 + real_tile.shape[1]] = real_tile.astype(np.float64)

    layer = Layer(
        name="frozen_bulk",
        layer_type=LayerType.LINEAR,
        weights={"weight": WeightTensor(name="weight", data=W, scheme=QuantScheme.TERNARY)},
        input_dim=d,
        output_dim=d,
    )
    out_wmat = emit_wmat(W, HERE / "frozen_bulk.wmat")
    grid_dir = HERE / "compiled_grid"
    man = emit_layer_grid(layer, grid_dir, macro_rows=64, macro_cols=32)
    rt = load_wmat(out_wmat)
    if not np.array_equal(rt, W):
        raise RuntimeError("emit_wmat round-trip mismatch")
    for i in range(man.grid_r):
        for j in range(man.grid_c):
            chunk = load_wmat(grid_dir / "frozen_bulk" / f"r{i}_c{j}.wmat")
            ref = W[i * 64 : (i + 1) * 64, j * 32 : (j + 1) * 32]
            if not np.array_equal(chunk, ref):
                raise RuntimeError(f"chunk r{i}_c{j} mismatch")

    # Deterministic fp64 pre-quantization reference (exact decimal text).
    fp_lines = [" ".join(format(float(x), ".12g") for x in row) for row in W_fp]
    (HERE / "fp64_bulk.txt").write_text("\n".join(fp_lines) + "\n")

    counts = {str(k): int(np.count_nonzero(W == k)) for k in (-1, 0, 1)}
    summary = {
        "compiler": "ankhdjet.backend.wmat.emit_wmat + ankhdjet.backend.macro_grid.emit_layer_grid",
        "shape": [d, d],
        "counts": counts,
        "wmat_sha256": hashlib.sha256(out_wmat.read_bytes()).hexdigest(),
        "grid": {
            "macro_rows": man.macro_rows, "macro_cols": man.macro_cols,
            "grid_r": man.grid_r, "grid_c": man.grid_c,
            "n_macros": man.n_macros, "weights": man.weights,
            "padded_positions": man.padded_positions, "wmat_bytes": man.wmat_bytes,
        },
        "real_tile": {
            "source": "weights/test0.wmat",
            "shape": list(real_tile.shape),
            "counts": {str(k): int(np.count_nonzero(real_tile == k)) for k in (-1, 0, 1)},
        },
    }
    (HERE / "compiled_summary.json").write_text(json.dumps(summary, indent=1))
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
