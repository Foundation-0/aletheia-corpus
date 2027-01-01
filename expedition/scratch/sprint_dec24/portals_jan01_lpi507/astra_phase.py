"""CPU, NumPy-only phase tests. Reads the supplied Python codec and v9 shader text.
Run from this directory using python -B astra_phase.py. No model files required.
"""
import itertools
import json
import math
from pathlib import Path
import re
import runpy
import numpy as np

BASE = Path(__file__).resolve().parent
REPO = BASE / "raw_t0/phase_attn/repo"
CODEC = runpy.run_path(str(REPO / "python/phase_attn/cartridge.py"))
# Sign fixture from lattices.make_randomized_hadamard(64)[:,0].sign()
# on torch 2.11.0+cu128 CPU, default seed 20260401.
TORCH_SIGNS = "-++--+--++++++-+-+++++++-----+----++-+-+-+++-+-+-+--++++-++-+---"


def sylvester(d):
    h = np.ones((1, 1), np.int64)
    while len(h) < d:
        h = np.kron(h, [[1, 1], [1, -1]])
    return h


def roots():
    # Each integer row is a unit direction multiplied by sqrt(8).
    a = []
    for i, j in itertools.combinations(range(8), 2):
        for flag in range(4):
            v = [0]*8
            v[i], v[j] = (-2 if flag & 1 else 2), (-2 if flag & 2 else 2)
            a.append(v)
    b = [[1 - 2*((m >> k) & 1) for k in range(7)] + [(-1)**m.bit_count()]
         for m in range(128)]
    r = np.array(a + b, np.int64)
    assert len(r) == len(set(map(tuple, r))) == 240
    assert ((r*r).sum(1) == 8).all()
    np.testing.assert_allclose(r / math.sqrt(8), CODEC['E8_LUT'], atol=4e-8)
    patch = next((REPO / 'llamacpp').glob('*_v9_*.patch')).read_text()
    body = patch.split('c_phase_e8_lut[512] = uint[512](')[1].split(');')[0]
    words = np.array([int(w, 16) for w in re.findall(r'0x([\da-fA-F]+)u', body)], '<u4')
    lut = words.view('i1').reshape(256, 8)
    assert (lut[:240] == r).all() and (lut[240:] == 0).all()
    return r


def parity(r):
    h = sylvester(64)
    assert np.array_equal(h, 8 * CODEC['H64'])
    assert np.array_equal(h @ h.T, 64 * np.eye(64))
    s = np.array([1 if c == '+' else -1 for c in TORCH_SIGNS])
    assert len(s) == 64

    def odd(images):
        return int((images.reshape(-1, 8).prod(1) < 0).sum())

    def cases(t):
        # x @ D H (Python), or (H D x)^T (input signs before FWHT).
        row = t[:, None] * h
        assert np.array_equal(row, (h*t).T)
        repaired = t.reshape(8, 8).copy()
        repaired[:, 7] = repaired[:, :7].prod(1)
        broken = odd(row.T)
        assert broken == 64 * odd(t)
        result = dict(input_sign_odd=odd(row), output_sign_odd=broken,
                      repaired_output_odd=odd(h*repaired.ravel()))
        assert result['input_sign_odd'] == result['repaired_output_odd'] == 0
        return result

    # Exactly 16 / 128 Type B roots are signed H8 rows, the affine signs.
    code = np.vstack((sylvester(8), -sylvester(8)))
    code_set = set(map(tuple, code))
    assert len(code_set) == 16 and code_set <= set(map(tuple, r[112:]))
    masks = np.array(list(itertools.product((-1, 1), repeat=8)), np.int64)
    even = set(map(tuple, r[112:]))
    n_even = sum(all(tuple(x) in even for x in r[112:]*u) for u in masks)
    n_affine = sum(all(tuple(x) in code_set for x in code*u) for u in masks)
    # Check all 8! permutations on the three linear basis words of RM(1,3).
    n_perm = sum(all(tuple(code[i, list(p)]) in code_set for i in (1, 2, 4))
                 for p in itertools.permutations(range(8)))
    assert (n_even, n_affine, n_perm) == (128, 16, 1344)
    # r=2 * (unscaled lattice root). sqrt(2) H8 (r/2) = W8 r/4.
    walsh = sylvester(8)
    assert np.all((r @ walsh) % 4 == 0)
    assert set(map(tuple,(-1)**((r @ walsh // 4) % 2))) == code_set - {(-1,)*8}
    # All 256 internal sign masks between two H8 factors give automorphisms.
    # Of these exactly 16 preserve the Type B subset.
    frame_type_b = 0
    for mask in masks:
        roots8 = (r @ walsh * mask) @ walsh
        assert np.all(roots8 % 8 == 0)
        assert set(map(tuple,roots8//8)) == set(map(tuple,r))
        frame_type_b += int(np.all(np.abs(roots8[112:]) == 8))
    assert frame_type_b == 16
    two = np.ones(64, np.int64)
    two[[0, 8]] = -1
    result = dict(type_B_sign_masks=n_even, code_sign_masks=n_affine,
                  internal_lattice_masks=len(masks), internal_type_B_masks=frame_type_b,
                  code_permutations=n_perm, torch_seed_20260401=cases(s),
                  two_odd_blocks_example=cases(two), total_chunks=512)
    assert cases(s)['output_sign_odd'] == 448
    assert cases(two)['output_sign_odd'] == 128
    # A one-off reorder of H64 need only have XOR-zero source labels per block.
    # Index each output by the source label. These reorders fail closure.
    p, q = np.arange(64), np.arange(64)
    p[[1, 2]] = [2, 1]
    q[[0, 1, 4, 5, 8, 9, 12, 13]] ^= 8
    for perm in (p, q, p[q]):
        block_xor = np.bitwise_xor.reduce(perm.reshape(8, 8), axis=1)
        assert odd(h[:, perm]) == 32*np.count_nonzero(block_xor)
    assert odd(h[:, p]) == odd(h[:, q]) == 0 and odd(h[:, p[q]]) == 64
    result['reorders_p_q_p_of_q_odd'] = [odd(h[:, ix]) for ix in (p, q, p[q])]
    return result


def ls_energy(score, allow_null=False):
    """Energy saved by a common LS radius. With optional zero test all prefix lengths."""
    if not allow_null:
        return score.sum(-1)**2 / score.shape[-1]
    prefix = np.cumsum(np.sort(score, axis=-1)[..., ::-1], axis=-1)
    return (prefix**2 / np.arange(1, score.shape[-1]+1)).max(-1)


def sparse(r):
    # Rows are images of e_j, one 128-dimensional storage group at a time.
    result = {}
    for label, x in [('H64_pair', np.kron(np.eye(2), sylvester(64)/8)),
                     ('H128', sylvester(128) / math.sqrt(128))]:
        z = (x.reshape(128, 16, 8) @ (r / math.sqrt(8)).T).max(-1)
        ls = ls_energy(z)
        ls_null = ls_energy(z, allow_null=True)
        np.testing.assert_allclose(ls, .5 if label == 'H64_pair' else 1)
        np.testing.assert_allclose(ls_null, 1)
        raw = CODEC['quantize_phase_e8'](x)
        xhat = CODEC['dequantize_phase_e8'](raw).astype(float)
        # Each row has unit input norm, including for H128 up to roundoff.
        slope = (x*xhat).sum(1)
        nmse = ((x-xhat)**2).sum(1)
        assert np.ptp(nmse) < 1e-12 and np.ptp(slope) < 1e-12
        result[label] = dict(images=len(x), ls_alpha=float(ls.mean()),
                             ls_with_null_alpha=float(ls_null.mean()),
                             stored_d=float(raw[0, :2].copy().view(np.float16)[0]),
                             codec_alpha=float(slope.mean()), codec_nmse=float(nmse.mean()))
    return result


def gaussian(r, exponent=19, seed=507):
    """Per-128-vector retained fraction is independent of Gaussian total radius."""
    rng = np.random.default_rng(seed)
    n = 2**exponent
    batch = min(4096, n)
    rows = []
    for i in range(0, n, batch):
        x = rng.standard_normal((batch, 16, 8))
        a = np.abs(x)
        za = np.partition(a, -2, axis=-1)[..., -2:].sum(-1) / math.sqrt(2)
        zb = (a.sum(-1) - 2*a.min(-1)*((x < 0).sum(-1) % 2)) / math.sqrt(8)
        z = np.maximum(za, zb)
        if i == 0:
            np.testing.assert_allclose(z[:64], (x[:64] @ (r/math.sqrt(8)).T).max(-1))
        norm = np.einsum('ijk,ijk->i', x, x)
        saved = ls_energy(z)
        adaptive = ls_energy(z, allow_null=True)
        assert (adaptive >= saved - 1e-11).all()
        d = z.mean(-1)
        half = d.astype(np.float16).astype(float)
        rows.append(np.column_stack([saved/norm, adaptive/norm, saved, norm,
                                     16*d*(half-d), 16*(half-d)**2]))
    y, u, s, a, shift, loss = np.vstack(rows).T
    assert .679 < y.mean() < .683 and u.mean() > y.mean()
    return dict(seed=seed, n=n, unit_fraction_mean=float(y.mean()),
                unit_fraction_se=float(y.std(ddof=1)/math.sqrt(n)),
                unit_with_null_mean=float(u.mean()),
                unit_with_null_se=float(u.std(ddof=1)/math.sqrt(n)),
                paired_gain=float((u-y).mean()),
                paired_gain_se=float((u-y).std(ddof=1)/math.sqrt(n)),
                ratio_of_sums_alpha=float(s.sum()/a.sum()),
                half_only_slope_delta=float(shift.sum()/a.sum()),
                half_only_nmse_increase=float(loss.sum()/a.sum()))


def attention():
    # Exact quarter-turns by Gaussian integer arithmetic. q=(1,0,0) at t=4.
    # Each body's first two coordinates are e1, e2. Third is a NoPE value.
    k = np.array([1, 1j, 1, 1j])
    v = np.array([1, -1, -1, 1])
    order = np.array([2, 3, 0, 1])
    rot = np.array([1, 1j, -1, -1j])

    def evaluate(perm, fixed):
        score = (k[perm]*(rot[perm] if fixed else rot)).real
        w = np.exp(score)
        f = np.log(w.reshape(2, 2).sum(1))
        return float(w @ v[perm] / w.sum()), float(f[1]-f[0])
    ab, gab = evaluate(np.arange(4), True)
    ba, gba = evaluate(order, False)
    fixed, _ = evaluate(order, True)
    assert gab == gba == 0
    np.testing.assert_allclose([ab, ba, fixed], [math.tanh(1), -math.tanh(1), ab])
    # Same counterexample with the actual first RoPE frequency, omega = 1.
    k = np.tile(np.array([1j*np.exp(3j), -1j*np.exp(2j)])/math.sin(1), 2)
    rot = np.exp(1j * (np.arange(4)-4))
    np.testing.assert_allclose(evaluate(np.arange(4), True), (ab, 0), atol=1e-14)
    np.testing.assert_allclose(evaluate(order, False), (ba, 0), atol=1e-14)
    np.testing.assert_allclose(evaluate(order, True), (ab, 0), atol=1e-14)

    # W is the number of past tokens still visible. q ignores the value coordinate.
    # Suffix of zero values consumes budget. Equal scores make the output a mean.
    w = 1024
    a, b = np.ones(w), -np.ones(w)
    suffix = {}
    for t in (0, 1, 512, 1023, 1024):
        s = np.zeros(t)
        x, y = np.r_[a, b, s], np.r_[b, a, s]
        assert x.mean() == y.mean() == 0
        out_ab, out_ba = float(x[-w:].mean()), float(y[-w:].mean())
        assert out_ba == -out_ab == (w-t)/w
        suffix[t] = [out_ab, out_ba]
    return dict(global_quarter_turn_AB=ab, global_quarter_turn_BA=ba,
                global_fixed_offsets_BA=fixed, global_F_gap_AB=gab,
                global_F_gap_BA=gba, swa_1024_AB_BA_by_suffix=suffix)


def packed_shift():
    # Synthetic fused K=V cache. Only 128 of each 640 dims carry rotary keys.
    x = np.random.default_rng(507).standard_normal((8, 2, 640))
    pack = CODEC['quantize_phase_e8'](x)
    cells, heads, width = pack.shape
    def shift(buf, delta):
        return CODEC['shift_gemma4_keqv_rope_blocks'](
            buf, cells, CODEC['GGML_TYPE_PHASE_E8'], heads*width, delta)
    orig = pack.tobytes()
    back = np.frombuffer(shift(shift(orig, 137), -137), np.uint8).reshape(pack.shape)
    assert np.array_equal(pack[..., 18:], back[..., 18:])
    changed = np.count_nonzero(pack[..., :18] != back[..., :18])
    assert changed > 0
    a = CODEC['dequantize_phase_e8'](pack)[..., :128].astype(float)
    b = CODEC['dequantize_phase_e8'](back)[..., :128].astype(float)
    return dict(delta=137, n_heads_total=cells*heads, changed_rope_bytes=int(changed),
                total_rope_bytes=cells*heads*18, changed_nonrope_bytes=0,
                relative_l2=float(np.linalg.norm(a-b)/np.linalg.norm(a)))


if __name__ == '__main__':
    directions = roots()
    results = dict(parity=parity(directions), outliers=sparse(directions),
                   attention=attention(), e8_shift_roundtrip=packed_shift(),
                   gaussian=gaussian(directions))
    output = json.dumps(results, indent=2, allow_nan=False)
    print(output)
    (BASE / 'astra_phase.json').write_text(output + '\n')
