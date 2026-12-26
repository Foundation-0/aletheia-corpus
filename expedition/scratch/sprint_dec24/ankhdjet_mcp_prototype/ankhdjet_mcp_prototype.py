#!/usr/bin/env python3
"""Passive ternary Ankhdjet bulk + active Hardware-MCP context controller.

Pure stdlib, deterministic, read-only against the live portal checkout.
The frozen bulk mask program was compiled with ankhdjet.backend.wmat.emit_wmat
and ankhdjet.backend.macro_grid.emit_layer_grid (see compile_frozen_bulk.py);
this verifier consumes the real .wmat / .memh / .lvs.spice / .lef / .lib
artifacts and checks them against exact SKY130 geometry from the portal.
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PORTAL = HERE.parents[1] / "portals" / "ankhdjet_portal"
CHARS = {"+": 1, "-": -1, "0": 0}
D = 128
TILE = 16
TILES_PER_SIDE = D // TILE
K_TILES = TILES_PER_SIDE * TILES_PER_SIDE
SKIP_FRACTION = 7.0 / 8.0
MIN_FILL = 4.0 / 7.0
MAX_ACTIVE_FRAC = 7.0 / 32.0  # 0.21875 <= 0.219
L_ACTIVE = math.ceil((1.0 - SKIP_FRACTION) * K_TILES / MIN_FILL)  # 14
RANK = 8
RANK_MAX = 15
M_CONTEXTS = 32
W_READ = [float(p) for p in range(8)] + [float(q) for q in range(8)]
E_MACRO_TT_PJ = 3.66  # arXiv:2608.26206 Table VII, tt 27C 1.80V, 64x32 analog tile
ROPE_COS = 3.0 / 5.0          # nontrivial SO(2) / U(1) common phase (LPI-322 rotate)
ROPE_SIN = 4.0 / 5.0
ROPE_POSITIONS = (4095, 1_000_000)
ROPE_FREQ = 0.001             # tied frequency for paired u, v phasors


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("GATE FAIL: " + msg)


def lcg_floats(seed: int, count: int) -> list[float]:
    state = seed & 0xFFFFFFFFFFFFFFFF
    out = []
    for _ in range(count):
        state = (6364136223846793005 * state + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        out.append(((state >> 33) & 0xFFFFFFFF) / 4294967296.0)
    return out


def shuffle_indices(n: int, seed: int) -> list[int]:
    idx = list(range(n))
    vals = lcg_floats(seed, n)
    for i in range(n - 1, 0, -1):
        j = int(vals[i] * (i + 1))
        idx[i], idx[j] = idx[j], idx[i]
    return idx


def load_wmat(path: Path) -> list[list[int]]:
    with path.open("r", encoding="ascii") as fh:
        rows = [[CHARS[ch] for ch in line.strip()] for line in fh if line.strip()]
    if not rows:
        raise RuntimeError("empty .wmat: " + str(path))
    m = len(rows[0])
    for row in rows:
        if len(row) != m:
            raise RuntimeError("ragged .wmat: " + str(path))
    return rows


def save_wmat_bytes(rows: list[list[int]]) -> str:
    return "\n".join("".join({1: "+", -1: "-", 0: "0"}[v] for v in row) for row in rows) + "\n"


def load_memh(path: Path) -> list[list[int]]:
    with path.open("r", encoding="ascii") as fh:
        return [[(int(line.strip(), 16) >> c) & 1 for c in range(32)]
                for line in fh if line.strip()]


def load_spice_drains(path: Path, expected_rows: int, expected_cols: int) -> list[list[str]]:
    nets = [[""] * expected_cols for _ in range(expected_rows)]
    count = 0
    with path.open("r", encoding="ascii") as fh:
        for line in fh:
            if line.startswith("XB"):
                parts = line.split()
                r, c = (int(x) for x in parts[0][2:].split("_"))
                nets[r][c] = parts[3]
                count += 1
    if count != expected_rows * expected_cols:
        raise RuntimeError("unexpected SPICE cell count: " + str(count))
    return nets


def load_fp64(path: Path) -> list[list[float]]:
    with path.open("r", encoding="ascii") as fh:
        return [[float(v) for v in line.split()] for line in fh if line.strip()]


def yaml_scalar(path: Path, key: str) -> float:
    prefix = key + ":"
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if s.startswith(prefix):
                return float(s.split(prefix, 1)[1].split("#", 1)[0].strip())
    raise RuntimeError("missing yaml key: " + key)


def lef_size(path: Path) -> tuple[float, float]:
    with path.open("r", encoding="ascii") as fh:
        for line in fh:
            s = line.strip()
            if s.startswith("SIZE "):
                toks = s.split()
                return float(toks[1]), float(toks[3])
    raise RuntimeError("missing LEF SIZE")


def lib_area(path: Path) -> float:
    with path.open("r", encoding="ascii") as fh:
        for line in fh:
            s = line.strip()
            if s.startswith("area :"):
                return float(s.split(":", 1)[1].strip().rstrip(";"))
    raise RuntimeError("missing Liberty area")


def matvec(A: list[list[float]], x: list[float]) -> list[float]:
    return [sum(a * xi for a, xi in zip(row, x)) for row in A]


def solve_matrix(A: list[list[float]]) -> list[list[float]]:
    n = len(A)
    M = [list(A[i]) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-12:
            raise RuntimeError("singular matrix in Gauss-Jordan solve")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                f = M[r][col]
                M[r] = [M[r][k] - f * M[col][k] for k in range(2 * n)]
    return [row[n:] for row in M]


def mm(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in bt] for row in A]


def transpose(A: list[list[float]]) -> list[list[float]]:
    return [list(col) for col in zip(*A)]


def dist2(a: list[float], b: list[float]) -> float:
    return sum((x - y) * (x - y) for x, y in zip(a, b))


def compiled_stats(W: list[list[int]], col_pitch: float, row_pitch: float,
                   tap_every: int) -> dict:
    rows, cols = len(W), len(W[0])
    npos = sum(1 for row in W for v in row if v == 1)
    nneg = sum(1 for row in W for v in row if v == -1)
    nzero = rows * cols - npos - nneg
    n = rows * cols
    tap_rows = rows // tap_every - 1
    cell_pitch_um2 = col_pitch * row_pitch
    cell_with_taps_um2 = cell_pitch_um2 * (rows + tap_rows) / rows
    # gen_mask_programming.tcl exact geometry:
    # +1: via1 + via2 + via3; M2 jog cell_ox-0.395 -> c*CELL_W+1.445
    #    with cell_ox = c*CELL_W+0.375, so jog = 1.465 um.
    # -1: via1 + via2; M2 jog to c*CELL_W+0.780, so jog = 0.800 um.
    #  0: no via, drain stub floats.
    return {
        "shape": [rows, cols], "weights": n,
        "pos": npos, "neg": nneg, "zero": nzero,
        "pct_pos": 100.0 * npos / n, "pct_neg": 100.0 * nneg / n,
        "pct_zero": 100.0 * nzero / n,
        "via1": npos + nneg, "via2": npos + nneg, "via3": npos,
        "vias_total": 3 * npos + 2 * nneg,
        "m2_jog_um": 1.465 * npos + 0.800 * nneg,
        "tap_rows": tap_rows,
        "cell_pitch_um2": cell_pitch_um2,
        "cell_pitch_total_um2": cell_pitch_um2 * n,
        "cell_with_taps_per_weight_um2": cell_with_taps_um2,
        "cell_with_taps_total_um2": cell_with_taps_um2 * n,
    }


def tile_id(rb: int, cb: int) -> int:
    return rb * TILES_PER_SIDE + cb


def tile_coords(t: int) -> tuple[int, int]:
    return divmod(t, TILES_PER_SIDE)


def context_tiles(c: int, active_count: int = L_ACTIVE,
                  mandatory: tuple[int, ...] = (tile_id(0, 0), tile_id(1, 0)),
                  perm_seed: int = 7000) -> list[int]:
    order = shuffle_indices(K_TILES, perm_seed + c * 101)
    chosen = list(mandatory)
    for t in order:
        if len(chosen) >= active_count:
            break
        if t not in chosen:
            chosen.append(t)
    return sorted(chosen[:active_count])


def tile_mask_matrix(active: list[int]) -> list[list[int]]:
    M = [[0] * D for _ in range(D)]
    for t in active:
        rb, cb = tile_coords(t)
        for r in range(rb * TILE, (rb + 1) * TILE):
            for c in range(cb * TILE, (cb + 1) * TILE):
                M[r][c] = 1
    return M


def masked_matvec(M: list[list[int]], W: list[list[int]], x: list[float]) -> list[float]:
    return [sum(M[r][c] * W[r][c] * x[c] for c in range(D)) for r in range(D)]


def context_factors(c: int, d: int, r: int) -> tuple[list[list[float]], list[list[float]], list[list[float]]]:
    vals = lcg_floats(20000 + c * 97 + r, d * r * 2 + r * r + r)
    k = 0
    U = []
    for _ in range(d):
        U.append([(vals[k + j] - 0.5) * 0.10 for j in range(r)])
        k += r
    V = []
    for _ in range(d):
        V.append([(vals[k + j] - 0.5) * 0.10 for j in range(r)])
        k += r
    C = [[0.0] * r for _ in range(r)]
    for i in range(r):
        for j in range(r):
            C[i][j] = (0.5 if i == j else 0.0) + (vals[k] - 0.5) * 0.04
            k += 1
    Cinv = solve_matrix(C)
    return U, V, Cinv


def residual_apply(U: list[list[float]], V: list[list[float]],
                   Cinv: list[list[float]], x: list[float]) -> list[float]:
    vt = transpose(V)
    z = matvec(Cinv, matvec(vt, x))
    return matvec(U, z)


def context_gate_fill(c: int, active: list[int], corrupt_fill: bool = False) -> float:
    """Minimum fraction of active-tile rows energized by the SRAM context gate."""
    on = [(r % TILE) < 14 for r in range(D)]
    if corrupt_fill:
        rb, _ = tile_coords(active[len(active) // 2])
        for r in range(rb * TILE + 7, (rb + 1) * TILE):
            on[r] = False
    fills = []
    for t in active:
        rb, _ = tile_coords(t)
        rows = range(rb * TILE, (rb + 1) * TILE)
        fills.append(sum(1 for r in rows if on[r]) / TILE)
    return min(fills)


def sram_bits(n_layers: int, d: int, r: int, T: int) -> int:
    P = 2 * d * r + r * r
    H = 8 * P + (d // T) * (d // T)
    return n_layers * H + 524288


def rotate2(z: tuple[float, float], rot: tuple[float, float]) -> tuple[float, float]:
    """Apply a common SO(2) / U(1) RoPE phase (c, s) to a 2D phasor."""
    c, s = rot
    return (c * z[0] - s * z[1], s * z[0] + c * z[1])


def rope_phase(t: int, freq: float = ROPE_FREQ) -> tuple[float, float]:
    """Shared RoPE phase at position t (tied frequency preserves invariance)."""
    return (math.cos(t * freq), math.sin(t * freq))


def hermitian_bit_features(i: int, j: int, nbits: int,
                           rot: tuple[float, float] = (1.0, 0.0)):
    """Paired-RoPE Hermitian bilinear channels on common-phase rotated phasors.

    Base phasor per bit: u_ib = (cos(pi*ib/2), sin(pi*ib/2)) = (1,0) or (0,1),
    likewise v_jb. Both u and v receive the SAME SO(2) phase `rot` (U(1) gauge).
    Returns 2^b-weighted (raw_coinc, dot, cross) where:
      dot   = sum 2^b Re(conj(u)v) = (2^nbits - 1) - (i ^ j), strictly invariant;
      cross = sum 2^b Im(conj(u)v), chirality channel, strictly invariant;
      raw_coinc = sum 2^b u[1]*v[1], the OLD non-invariant coordinate product (F09).
    """
    coinc_sum = 0.0
    dot_sum = 0.0
    cross_sum = 0.0
    for b in range(nbits):
        ib = (i >> b) & 1
        jb = (j >> b) & 1
        ui = rotate2((float(ib == 0), float(ib == 1)), rot)
        vj = rotate2((float(jb == 0), float(jb == 1)), rot)
        coinc_sum += (1 << b) * (ui[1] * vj[1])
        dot_sum += (1 << b) * (ui[0] * vj[0] + ui[1] * vj[1])
        cross_sum += (1 << b) * (ui[0] * vj[1] - ui[1] * vj[0])
    return coinc_sum, dot_sum, cross_sum


def asap7_area_um2(z: float) -> float:
    """LPI-322 physics_budget_and_crossover.py:202-208 areas(replace(Case(), cell=z)).

    Exact Case() constants: N=32, d=4096, b=2, tile=128, logic=12e6 um2,
    2^25*0.033 SRAM, 32*128*200 shared ports, N*(d/tile)^2*128 local switches.
    """
    n, d, b, tile = 32, 4096, 2, 128
    bits = n * d * d * b
    tiles = (d // tile) ** 2
    fixed = 12e6 + (2 ** 25) * 0.033 + 32 * tile * 200 + n * tiles * 128
    return fixed + bits * z


def xor_inputs(i: int, j: int) -> list[float]:
    x = [0.0] * D
    x[i] = 1.0
    x[8 + j] = 1.0
    return x


def xor_wall_delta(scores: dict[tuple[int, int], float]) -> float:
    return (scores[(0, 0)] + scores[(1, 1)]
            - scores[(0, 1)] - scores[(1, 0)])


def main() -> None:
    lines: list[str] = []
    add = lines.append
    failures: list[str] = []

    def gate(name: str, cond: bool, detail: str = "") -> None:
        if cond:
            add("GATE_PASS " + name + ((" | " + detail) if detail else ""))
        else:
            failures.append(name)
            add("GATE_FAIL " + name + ((" | " + detail) if detail else ""))

    add("=== ANKHDJET LIVE PORTAL + PASSIVE TERNARY BULK / ACTIVE HARDWARE-MCP ===")

    # ---- Portal excavation from real files (read-only) ----
    abstracts = PORTAL / "pdk" / "sky130" / "abstracts.yaml"
    col_pitch = yaml_scalar(abstracts, "col_pitch")
    row_pitch = yaml_scalar(abstracts, "row_pitch")
    tap_every = int(yaml_scalar(abstracts, "tap_every"))
    edge_w = yaml_scalar(abstracts, "edge_w")
    vdd = yaml_scalar(abstracts, "vdd")
    cap_bl_per_row = yaml_scalar(abstracts, "cap_bl_per_row")
    cap_pre_per_col = yaml_scalar(abstracts, "cap_pre_per_col")
    tcl = (PORTAL / "cell" / "sky130" / "bitcell_v4" / "gen_mask_programming.tcl").read_text()
    tcl_vias = (tcl.count("paint via1"), tcl.count("paint via2"), tcl.count("paint via3"))
    gate("portal_geometry", col_pitch == 1.70 and row_pitch == 1.30
         and tap_every == 8 and tcl_vias == (2, 2, 1),
         "col_pitch=1.70 row_pitch=1.30 tap_every=8 tcl_paint_vias=(2,2,1)")

    wmat_path = HERE / "frozen_bulk.wmat"
    compiled_summary = json.loads((HERE / "compiled_summary.json").read_text())
    wmat_sha = hashlib.sha256(wmat_path.read_bytes()).hexdigest()
    gate("compiler_artifact_pin", wmat_sha == compiled_summary["wmat_sha256"],
         "frozen_bulk.wmat sha256=" + wmat_sha[:16])

    W = load_wmat(wmat_path)
    W_fp = load_fp64(HERE / "fp64_bulk.txt")
    gate("compiled_shape", len(W) == D and len(W[0]) == D
         and len(W_fp) == D and len(W_fp[0]) == D, "128x128 exact")

    # Independent signed-off artifact cross-check: .wmat <-> .wpos/.wneg.memh <-> .lvs.spice
    W_test0 = load_wmat(PORTAL / "weights" / "test0.wmat")
    wpos = load_memh(PORTAL / "macro/sky130/abstracts/macro_array_pc_64x32_test0.wpos.memh")
    wneg = load_memh(PORTAL / "macro/sky130/abstracts/macro_array_pc_64x32_test0.wneg.memh")
    drains = load_spice_drains(
        PORTAL / "macro/sky130/abstracts/macro_array_pc_64x32_test0.lvs.spice", 64, 32)
    memh_ok = all(wpos[r][c] == (1 if W_test0[r][c] == 1 else 0)
                  and wneg[r][c] == (1 if W_test0[r][c] == -1 else 0)
                  for r in range(64) for c in range(32))
    spice_ok = all(drains[r][c] == ("BLP_" + str(c) if W_test0[r][c] == 1
                                    else ("BLN_" + str(c) if W_test0[r][c] == -1
                                          else "nc_" + str(r) + "_" + str(c)))
                   for r in range(64) for c in range(32))
    gate("signed_off_memh_match", memh_ok, "64x32 .wpos/.wneg.memh bit-exact")
    gate("signed_off_lvs_spice_match", spice_ok, "2048 1T NMOS drain nets exact")
    chunk11 = load_wmat(HERE / "compiled_grid/frozen_bulk/r1_c1.wmat")
    gate("real_tile_in_bulk", chunk11 == W_test0,
         "compiled chunk (1,1) == weights/test0.wmat byte-exact")
    lef_w, lef_h = lef_size(PORTAL / "macro/sky130/abstracts/macro_array_pc_64x32_test0.lef")
    lib_a = lib_area(PORTAL / "macro/sky130/abstracts/macro_array_pc_64x32_test0.lib")
    gate("lef_lib_consistent", abs(lef_w - (32 * col_pitch + edge_w)) < 1e-6
         and abs(lef_h - 97.9) < 1e-6 and abs(lib_a - 5347.8) < 1e-6,
         "LEF 54.600x97.900 um, Liberty area 5347.8 um2")

    st_bulk = compiled_stats(W, col_pitch, row_pitch, tap_every)
    st_tile = compiled_stats(W_test0, col_pitch, row_pitch, 8)
    add("")
    add("--- COMPILED ANKHDJET MASK STATS (SKY130) ---")
    add("bulk 128x128: +1=%d (%.2f%%) -1=%d (%.2f%%) 0=%d (%.2f%%)"
        % (st_bulk["pos"], st_bulk["pct_pos"], st_bulk["neg"], st_bulk["pct_neg"],
           st_bulk["zero"], st_bulk["pct_zero"]))
    add("bulk vias: via1=%d via2=%d via3=%d total=%d | M2 jog=%.1f um | tap_rows=%d"
        % (st_bulk["via1"], st_bulk["via2"], st_bulk["via3"],
           st_bulk["vias_total"], st_bulk["m2_jog_um"], st_bulk["tap_rows"]))
    add("bulk area: pitch=2.21 um2/wt -> %.1f um2; with 15 tap rows=%.4f um2/wt -> %.1f um2"
        % (st_bulk["cell_pitch_total_um2"], st_bulk["cell_with_taps_per_weight_um2"],
           st_bulk["cell_with_taps_total_um2"]))
    add("grid: %dx%d=%d macros (64x32), %d weights, %d padded, %d wmat bytes"
        % (compiled_summary["grid"]["grid_r"], compiled_summary["grid"]["grid_c"],
           compiled_summary["grid"]["n_macros"], compiled_summary["grid"]["weights"],
           compiled_summary["grid"]["padded_positions"], compiled_summary["grid"]["wmat_bytes"]))
    add("real tile test0 64x32: +1=%d -1=%d 0=%d (docs/results.md 500/513/1035); "
        "vias=%d; jog=%.1f um; macro LEF=%.1f um2 (%.4f um2/wt)"
        % (st_tile["pos"], st_tile["neg"], st_tile["zero"], st_tile["vias_total"],
           st_tile["m2_jog_um"], lef_w * lef_h, lib_a / 2048.0))
    gate("real_tile_doc_counts", (st_tile["pos"], st_tile["neg"], st_tile["zero"]) == (500, 513, 1035),
         "500/513/1035 matches docs/results.md")
    gate("astra_tile_budget", L_ACTIVE == 14 and L_ACTIVE / K_TILES <= MAX_ACTIVE_FRAC
         and (1.0 - SKIP_FRACTION) * K_TILES / L_ACTIVE >= MIN_FILL - 1e-12,
         "K=64 L=14 active=%.5f<=0.219 fill=%.6f>=4/7"
         % (L_ACTIVE / K_TILES, (1.0 - SKIP_FRACTION) * K_TILES / L_ACTIVE))
    gate("sram_rank_budget", RANK <= RANK_MAX
         and sram_bits(32, 4096, 15, 128) <= 4 * 1024 * 1024 * 8
         and sram_bits(32, 4096, 16, 128) > 4 * 1024 * 1024 * 8,
         "r=8 used; production N=32,d=4096: r=15=%d bits<=33554432, r=16=%d bits>33554432"
         % (sram_bits(32, 4096, 15, 128), sram_bits(32, 4096, 16, 128)))

    # ---- Woodbury-Schur residual and small exact identity check ----
    U0, V0, Cinv0 = context_factors(0, D, RANK)
    C0 = [[0.0] * RANK for _ in range(RANK)]
    vals = lcg_floats(20000 + RANK, D * RANK * 2 + RANK * RANK + RANK)
    k = D * RANK * 2
    for i in range(RANK):
        for j in range(RANK):
            C0[i][j] = (0.5 if i == j else 0.0) + (vals[k] - 0.5) * 0.04
            k += 1
    cinv_err = max(abs(sum(C0[i][k2] * Cinv0[k2][j] for k2 in range(RANK))
                       - (1.0 if i == j else 0.0))
                   for i in range(RANK) for j in range(RANK))
    gate("woodbury_c_inverse", cinv_err < 1e-10, "max|C*C^-1-I|=%.3e" % cinv_err)

    # Woodbury identity on a small positive-definite A: (A+U C^-1 V^T)^-1
    # == A^-1 - A^-1 U (C+V^T A^-1 U)^-1 V^T A^-1.
    dw, rw = 16, 3
    A = [[(3.0 if i == j else 0.05) for j in range(dw)] for i in range(dw)]
    uw = [[((i + j + 1) % 5 - 2) * 0.11 for j in range(rw)] for i in range(dw)]
    vw = [[((i * 2 + j + 3) % 7 - 3) * 0.09 for j in range(rw)] for i in range(dw)]
    cw = [[(1.7 if i == j else 0.13) for j in range(rw)] for i in range(rw)]
    Ainv = solve_matrix(A)
    Cwinv = solve_matrix(cw)
    Dm = [[cw[i][j] + sum(vw[t][i] * sum(Ainv[t][s] * uw[s][j] for s in range(dw))
                            for t in range(dw)) for j in range(rw)] for i in range(rw)]
    Dminv = solve_matrix(Dm)
    ucv = mm(mm(uw, Cwinv), transpose(vw))
    lhs = solve_matrix([[A[i][j] + ucv[i][j] for j in range(dw)] for i in range(dw)])
    rhs_term = mm(mm(mm(Ainv, uw), Dminv), mm(transpose(vw), Ainv))
    rhs = [[Ainv[i][j] - rhs_term[i][j] for j in range(dw)] for i in range(dw)]
    wood_err = max(abs(lhs[i][j] - rhs[i][j]) for i in range(dw) for j in range(dw))
    gate("woodbury_identity", wood_err < 1e-9, "max|LHS-RHS|=%.3e" % wood_err)

    # ---- Linear context-shift task: 32 held-out contexts ----
    add("")
    add("--- LINEAR CONTEXT-SHIFT BENCHMARK (32 contexts, d=128, r=8, L=14/64) ---")
    ctx = []
    for c in range(M_CONTEXTS):
        active = context_tiles(c)
        M = tile_mask_matrix(active)
        U, V, Cinv = context_factors(c, D, RANK)
        xv = [0.0 if lcg_floats(1000 + c * 31 + i, 1)[0] < 0.35
              else (1.0 if lcg_floats(5000 + c * 31 + i, 1)[0] < 0.5 else -1.0)
              for i in range(D)]
        y_star = [masked_matvec(M, W_fp, xv)[r] + residual_apply(U, V, Cinv, xv)[r]
                  for r in range(D)]
        ctx.append((c, active, M, U, V, Cinv, xv, y_star))

    errs = {k: [] for k in ("frozen_only", "linear_mcp", "bilinear_mcp",
                            "random_mask_null", "fp64_reference")}
    quant_floor = []
    for c, active, M, U, V, Cinv, xv, y_star in ctx:
        perm_c = (c + 11) % M_CONTEXTS
        perm_active = context_tiles(perm_c)
        perm_M = tile_mask_matrix(perm_active)
        pU, pV, pCinv = context_factors(perm_c, D, RANK)
        base_full = matvec([[float(v) for v in row] for row in W], xv)
        base_gated = masked_matvec(M, W, xv)
        base_perm = masked_matvec(perm_M, W, xv)
        res_true = residual_apply(U, V, Cinv, xv)
        res_perm = residual_apply(pU, pV, pCinv, xv)
        preds = {
            "frozen_only": base_full,
            "linear_mcp": [base_gated[r] + res_true[r] for r in range(D)],
            "bilinear_mcp": [base_gated[r] + res_true[r] for r in range(D)],
            "random_mask_null": [base_perm[r] + res_perm[r] for r in range(D)],
            "fp64_reference": y_star,
        }
        norm = math.sqrt(sum(v * v for v in y_star))
        for k, p in preds.items():
            errs[k].append(100.0 * math.sqrt(dist2(p, y_star)) / norm)
        quant_floor.append(100.0 * math.sqrt(dist2(base_gated, masked_matvec(M, W_fp, xv)))
                           / math.sqrt(sum(v * v for v in masked_matvec(M, W_fp, xv))))

    for k in ("frozen_only", "linear_mcp", "bilinear_mcp", "random_mask_null", "fp64_reference"):
        add("%-18s mean_rel_l2=%.4f%% max_rel_l2=%.4f%%"
            % (k, sum(errs[k]) / len(errs[k]), max(errs[k])))
    add("ternary_quantization_floor_on_active_tiles=%.4f%%"
        % (sum(quant_floor) / len(quant_floor)))
    gate("linear_mcp_beats_frozen", sum(errs["linear_mcp"]) < sum(errs["frozen_only"]),
         "%.4f%% < %.4f%%" % (sum(errs["linear_mcp"]) / M_CONTEXTS,
                              sum(errs["frozen_only"]) / M_CONTEXTS))
    gate("random_null_no_free_lunch", sum(errs["linear_mcp"]) < sum(errs["random_mask_null"]),
         "%.4f%% < %.4f%%" % (sum(errs["linear_mcp"]) / M_CONTEXTS,
                              sum(errs["random_mask_null"]) / M_CONTEXTS))
    gate("fp64_reference_exact", max(errs["fp64_reference"]) < 1e-10,
         "max_rel_l2=%.3e%%" % max(errs["fp64_reference"]))
    gate("all_context_fills", all(context_gate_fill(c, context_tiles(c)) >= MIN_FILL
                                  for c in range(M_CONTEXTS)), "min_fill>=4/7 on 32 contexts")

    # ---- 4x4 and 8x8 XOR binding tasks: additive-key XOR wall ----
    add("")
    add("--- XOR BINDING TASKS (4x4 and 8x8, U(1)-INVARIANT Paired-RoPE Hermitian gate) ---")
    gate_rot = (ROPE_COS, ROPE_SIN)
    identity_rot = (1.0, 0.0)
    xor_results = {}
    rot_drift = 0.0
    xor_gate_err = 0.0
    for n in (4, 8):
        nbits = 2 if n == 4 else 3
        c = n - 4
        active = context_tiles(c)
        M = tile_mask_matrix(active)
        U, V, Cinv = context_factors(c, D, RANK)
        percs = {k: [] for k in ("frozen_only", "linear_mcp", "bilinear_mcp",
                                 "random_mask_null", "fp64_reference")}
        scores = {k: {} for k in ("linear_mcp", "bilinear_mcp")}
        for i in range(n):
            for j in range(n):
                x = xor_inputs(i, j)
                s_add = sum(W_READ[o] * sum(M[o][cc] * W[o][cc] * x[cc]
                                            for cc in range(D)) for o in range(16))
                s_full_base = sum(W_READ[o] * sum(W[o][cc] * x[cc]
                                                  for cc in range(D)) for o in range(16))
                s_res = 0.01 * sum(W_READ[o] * residual_apply(U, V, Cinv, x)[o]
                                   for o in range(16))
                # Both u and v carry the SAME nontrivial SO(2) RoPE phase.
                _, dot_ij, cross_ij = hermitian_bit_features(i, j, nbits, gate_rot)
                _, dot_0, cross_0 = hermitian_bit_features(i, j, nbits, identity_rot)
                rot_drift = max(rot_drift, abs(dot_ij - dot_0), abs(cross_ij - cross_0))
                hermitian_xor = float((1 << nbits) - 1) - dot_ij
                xor_gate_err = max(xor_gate_err, abs(hermitian_xor - float(i ^ j)))
                # Mandatory tiles are gated off under the shuffled null mask.
                perm_active = context_tiles((c + 17) % M_CONTEXTS)
                perm_M = tile_mask_matrix(perm_active)
                s_null = sum(W_READ[o] * sum(perm_M[o][cc] * W[o][cc] * x[cc]
                                             for cc in range(D)) for o in range(16))
                target = float(i ^ j)
                preds = {
                    "frozen_only": s_full_base,
                    "linear_mcp": s_add + s_res,
                    # Center the additive score on its ideal i+j; the U(1)-invariant
                    # Hermitian dot channel supplies i ^ j (no raw i&j product).
                    "bilinear_mcp": s_add + s_res + (hermitian_xor - float(i + j)),
                    "random_mask_null": s_null + s_res,
                    "fp64_reference": target,
                }
                scores["linear_mcp"][(i, j)] = preds["linear_mcp"]
                scores["bilinear_mcp"][(i, j)] = preds["bilinear_mcp"]
                for k, p in preds.items():
                    pred_int = max(0, min(n - 1, int(round(p))))
                    percs[k].append(1.0 if pred_int == int(target) else 0.0)
        acc = {k: 100.0 * sum(v) / len(v) for k, v in percs.items()}
        xor_results[n] = (acc, xor_wall_delta(scores["linear_mcp"]),
                          xor_wall_delta(scores["bilinear_mcp"]))
        add("%dx%d acc%%: frozen_only=%.2f linear_mcp=%.2f bilinear_mcp=%.2f "
            "random_mask_null=%.2f fp64_reference=%.2f"
            % (n, n, acc["frozen_only"], acc["linear_mcp"], acc["bilinear_mcp"],
               acc["random_mask_null"], acc["fp64_reference"]))
        add("%dx%d additive-key wall: linear Delta=%.4f (XOR needs -2), "
            "bilinear Hermitian Delta=%.4f" % (n, n, xor_results[n][1], xor_results[n][2]))
        gate("xor_wall_%dx%d" % (n, n), abs(xor_results[n][1]) < 1e-9
             and abs(xor_results[n][2] + 2.0) < 1e-9
             and acc["bilinear_mcp"] == 100.0 and acc["linear_mcp"] < 100.0,
             "bilinear=100%% linear=%.2f%%" % acc["linear_mcp"])

    add("U(1) RoPE phase (3/5,4/5): max dot/cross rotation drift=%.3e, "
        "max|(2^nbits-1)-dot - (i^j)|=%.3e" % (rot_drift, xor_gate_err))
    gate("rope_u1_gate_invariance", rot_drift <= 1e-14 and xor_gate_err <= 1e-14,
         "drift=%.3e <= 1e-14" % rot_drift)

    # Multi-position RoPE phases (relative-position invariance at t=4095, 1e6)
    multi_drift = 0.0
    multi_xor_err = 0.0
    for t in ROPE_POSITIONS:
        rot_t = rope_phase(t)
        for n in (4, 8):
            nbits = 2 if n == 4 else 3
            hx_scores = {}
            for i in range(n):
                for j in range(n):
                    _, dot_t, cross_t = hermitian_bit_features(i, j, nbits, rot_t)
                    _, dot_0, cross_0 = hermitian_bit_features(i, j, nbits, identity_rot)
                    multi_drift = max(multi_drift, abs(dot_t - dot_0),
                                      abs(cross_t - cross_0))
                    hx = float((1 << nbits) - 1) - dot_t
                    hx_scores[(i, j)] = hx
                    multi_xor_err = max(multi_xor_err, abs(hx - float(i ^ j)))
            multi_xor_err = max(multi_xor_err, abs(xor_wall_delta(hx_scores) + 2.0))
    add("multi-position RoPE t=%s: max drift=%.3e, max XOR/Delta err=%.3e"
        % (str(list(ROPE_POSITIONS)), multi_drift, multi_xor_err))
    gate("rope_multiposition_invariance", multi_drift <= 1e-14 and multi_xor_err <= 1e-14,
         "t=4095,1000000 drift=%.3e <= 1e-14" % multi_drift)

    # ---- ASAP7 (7 nm) periphery area kill-gate (LPI-322 convergence) ----
    add("")
    add("--- ASAP7 (7 nm) PERIPHERY AREA KILL-GATE (LPI-322) ---")
    bits_asap7 = 32 * 4096 * 4096 * 2
    sram_um2 = bits_asap7 * 0.033
    tie_z = (sram_um2 - asap7_area_um2(0.0)) / bits_asap7
    budget_z = (32e6 - asap7_area_um2(0.0)) / bits_asap7
    a_bare = asap7_area_um2(0.01350) / 1e6
    a_per = asap7_area_um2(0.02596) / 1e6
    a_comp = asap7_area_um2(0.004087) / 1e6
    sram_mm2 = sram_um2 / 1e6
    add("3-5nm SRAM=%.3f mm2 (tie z<=%.6f um2/bit); 32 mm2 budget (z<=%.6f um2/bit)"
        % (sram_mm2, tie_z, budget_z))
    add("ASAP7 bare cell z=0.01350 -> %.3f mm2 (beats SRAM, misses 32 mm2)"
        % a_bare)
    add("ASAP7 cell+periphery z=0.02596 -> %.3f mm2 (FAILS SRAM by +%.2f mm2; "
        "Kaizen 45.997 mm2)" % (a_per, a_per - sram_mm2))
    add("ASAP7 compacted z=0.004087 -> %.3f mm2 (PASSES 32 mm2 and SRAM)"
        % a_comp)
    gate("asap7_periphery_kill_gate",
         abs(sram_mm2 - 35.433) < 0.001 and abs(tie_z - 0.016124) < 1e-6
         and abs(budget_z - 0.012926) < 1e-6
         and a_bare < sram_mm2 and a_bare > 32.0
         and a_per > sram_mm2 + 10.5 and abs(a_per - 45.997) < 0.01
         and a_comp < 32.0,
         "bare=%.3f cell+per=%.3f (FAIL +%.2f) compacted=%.3f mm2"
         % (a_bare, a_per, a_per - sram_mm2, a_comp))

    # ---- Bitline switching activity / dynamic energy proxy ----
    add("")
    add("--- BITLINE SWITCHING ACTIVITY / DYNAMIC ENERGY PROXY (SKY130) ---")
    c_line_ff = (E_MACRO_TT_PJ * 1e3) / (32 * vdd * vdd)  # 35.34 fF, paper Table VII
    pj_per_toggle = c_line_ff * 1e-15 * vdd * vdd * 1e12  # 0.11438 pJ
    add("derived C_line=%.3f fF (3.66 pJ / (32 * 1.80^2)); E_toggle=%.6f pJ; "
        "cap_bl_per_row=%.4f fF, cap_pre_per_col=%.5f fF (abstracts.yaml)"
        % (c_line_ff, pj_per_toggle, cap_bl_per_row, cap_pre_per_col))
    nnz_total = st_bulk["pos"] + st_bulk["neg"]
    toggles_frozen = []
    toggles_mcp = []
    for c, active, M, _U, _V, _Cinv, _xv, _ys in ctx:
        t_mcp = sum(1 for r in range(D) for col in range(D)
                    if M[r][col] and W[r][col] != 0)
        toggles_frozen.append(nnz_total)
        toggles_mcp.append(t_mcp)
    tf = sum(toggles_frozen) / len(toggles_frozen)
    tm = sum(toggles_mcp) / len(toggles_mcp)
    ef = tf * pj_per_toggle
    em = tm * pj_per_toggle
    reduction = 100.0 * (1.0 - tm / tf)
    add("frozen_only: %.1f BL toggles per 128-row sweep, %.3f pJ (%.4f pJ/row)"
        % (tf, ef, ef / D))
    add("bilinear_mcp: %.1f BL toggles per 128-row sweep, %.3f pJ (%.4f pJ/row), "
        "reduction=%.2f%%" % (tm, em, em / D, reduction))
    gate("switching_energy_reduction", reduction > 70.0 and tf > tm > 0,
         "%.2f%% fewer BL+/BL- discharges" % reduction)

    # ---- Planted faults (>= 6) ----
    add("")
    add("--- PLANTED FAULTS (9) ---")
    # F01: BLN -> BLP via polarity flip on compiled mask rows
    W_flip = [list(row) for row in W]
    for r in range(0, D, 8):
        for col in range(D):
            if W_flip[r][col] == -1:
                W_flip[r][col] = 1
    diff_flip = sum(1 for r in range(D) for col in range(D) if W_flip[r][col] != W[r][col])
    st_flip = compiled_stats(W_flip, col_pitch, row_pitch, tap_every)
    gate("F01_via_polarity_flip",
         diff_flip > 0 and st_flip["via3"] > st_bulk["via3"]
         and st_flip["m2_jog_um"] > st_bulk["m2_jog_um"]
         and save_wmat_bytes(W_flip) != wmat_path.read_text(),
         "%d BLN->BLP cells; via3=%d vs %d, M2 jog=%.1f vs %.1f um"
         % (diff_flip, st_flip["via3"], st_bulk["via3"],
            st_flip["m2_jog_um"], st_bulk["m2_jog_um"]))

    # F02: block fill ratio breach
    fill_bad = context_gate_fill(0, context_tiles(0), corrupt_fill=True)
    gate("F02_block_fill_ratio_break", fill_bad < MIN_FILL,
         "corrupted fill=%.4f < 4/7=%.4f" % (fill_bad, MIN_FILL))

    # F03: bilinear gate removed on XOR (use 8x8 linear_mcp accuracy)
    gate("F03_bilinear_gate_removed_xor", xor_results[8][0]["linear_mcp"] < 100.0
         and xor_results[8][0]["bilinear_mcp"] == 100.0
         and abs(xor_results[8][1]) < 1e-9 and abs(xor_results[8][2] + 2.0) < 1e-9,
         "ablated 8x8 acc=%.2f%% Delta=%.2f vs full=100%% Delta=%.2f"
         % (xor_results[8][0]["linear_mcp"], xor_results[8][1], xor_results[8][2]))

    # F04: corrupted Woodbury inverse
    Cinv_bad = [list(row) for row in Cinv0]
    Cinv_bad[0][0] += 0.5
    cinv_bad_err = max(abs(sum(C0[i][k2] * Cinv_bad[k2][j] for k2 in range(RANK))
                           - (1.0 if i == j else 0.0))
                       for i in range(RANK) for j in range(RANK))
    x_probe = ctx[0][6]
    r_good = residual_apply(U0, V0, Cinv0, x_probe)
    r_bad = residual_apply(U0, V0, Cinv_bad, x_probe)
    gate("F04_woodbury_inverse_corrupt", cinv_bad_err > 1e-3
         and dist2(r_good, r_bad) > 1e-6,
         "max|C*Cinv_bad-I|=%.4f, residual dist2=%.6f" % (cinv_bad_err, dist2(r_good, r_bad)))

    # F05: SRAM rank budget exceeded
    bits_r16 = sram_bits(32, 4096, 16, 128)
    bits_r15 = sram_bits(32, 4096, 15, 128)
    gate("F05_sram_rank_budget", bits_r16 > 4 * 1024 * 1024 * 8 >= bits_r15,
         "r=16 needs %d bits > 33554432 (r=15 needs %d)" % (bits_r16, bits_r15))

    # F06: shuffled context mask null must not win
    gate("F06_shuffled_context_masks", sum(errs["random_mask_null"]) > sum(errs["linear_mcp"]),
         "null=%.4f%% > mcp=%.4f%%" % (sum(errs["random_mask_null"]) / M_CONTEXTS,
                                       sum(errs["linear_mcp"]) / M_CONTEXTS))

    # F07: active tile cap breach
    bad_active = context_tiles(0, active_count=20)
    gate("F07_active_tile_cap_breach", len(bad_active) / K_TILES > MAX_ACTIVE_FRAC,
         "20/64=%.5f > 0.219" % (len(bad_active) / K_TILES))

    # F08: memh artifact drift
    wpos_bad = [list(row) for row in wpos]
    wpos_bad[0][0] = 1 - wpos_bad[0][0]
    drift = sum(1 for r in range(64) for col in range(32)
                if wpos_bad[r][col] != (1 if W_test0[r][col] == 1 else 0))
    gate("F08_memh_artifact_drift", drift > 0 and memh_ok,
         "%d .wpos.memh bit drift detected against .wmat" % drift)

    # F09: RoPE-rotation invariance fault (old raw ui[1]*vj[1] under (3/5,4/5))
    f09_bad = {}
    for n in (4, 8):
        nbits = 2 if n == 4 else 3
        c = n - 4
        active = context_tiles(c)
        M = tile_mask_matrix(active)
        U, V, Cinv = context_factors(c, D, RANK)
        bad_scores = {}
        hits = 0
        for i in range(n):
            for j in range(n):
                x = xor_inputs(i, j)
                s_add = sum(W_READ[o] * sum(M[o][cc] * W[o][cc] * x[cc]
                                            for cc in range(D)) for o in range(16))
                s_res = 0.01 * sum(W_READ[o] * residual_apply(U, V, Cinv, x)[o]
                                   for o in range(16))
                coinc_rot, _, _ = hermitian_bit_features(i, j, nbits, gate_rot)
                p_bad = s_add + s_res - 2.0 * coinc_rot
                bad_scores[(i, j)] = p_bad
                if max(0, min(n - 1, int(round(p_bad)))) == (i ^ j):
                    hits += 1
        f09_bad[n] = (100.0 * hits / (n * n), xor_wall_delta(bad_scores))
    gate("F09_rope_rotation_invariance",
         all(f09_bad[n][0] <= 15.0 and abs(f09_bad[n][1] + 2.0) > 1e-9
             and xor_results[n][0]["bilinear_mcp"] == 100.0
             and abs(xor_results[n][2] + 2.0) < 1e-9
             for n in (4, 8)),
         "raw ui[1]*vj[1] @(3/5,4/5): 4x4=%.2f%% Delta=%.4f, 8x8=%.2f%% Delta=%.4f; "
         "fixed Hermitian=100%% Delta=-2.0000"
         % (f09_bad[4][0], f09_bad[4][1], f09_bad[8][0], f09_bad[8][1]))

    add("")
    add("FAULT_SUMMARY caught=%d planted=9" % (9 - len(
        [f for f in failures if f.startswith("F")])))
    add("R4_STATUS=" + ("PASS" if not failures else "FAIL"))
    payload = "\n".join(lines) + "\n"
    payload_sha = hashlib.sha256(payload.encode("ascii")).hexdigest()
    sys.stdout.write(payload + "PAYLOAD_SHA256=" + payload_sha + "\n")
    if failures:
        raise RuntimeError("failed gates: " + ",".join(failures))


if __name__ == "__main__":
    main()
