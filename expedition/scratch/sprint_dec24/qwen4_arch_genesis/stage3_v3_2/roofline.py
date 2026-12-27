"""Exact arithmetic for conditional sm_86 cost models. Units are bytes, FLOPs and µs.

Rates are scenarios for the RTX 3080 Laptop, never observations of a Stage-3 run.
See KERNEL_DESIGN_AND_PROOFS.md for the work ledger and all exclusions.
"""
from fractions import Fraction as F


BW = 300_000                  # SOP27 effective external memory bytes/µs
ETA = F(17, 20)               # relative bandwidth on contiguous surviving runs
DYNAMIC_US = 25               # includes selector, metadata, split/reduce and launch
ANCHOR = F(11952, 5908)       # 4K graphed ratio from rounded Stage-2 rates
# Stage-2 seed 370. Fractional final mini-batch -> normalize to 16 sequences.
OLD_US = F("139.9939963421093") * 1_000_000 * 16 / 56_102
ALG_FLOPS = 6 * 16 * 249_266_176
OLD_LEDGER_FLOPS = 6 * 16 * 265_945_088


def _require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def crossover(width, skip, eta=ETA):
    """First integer context with a strict sparse win at a fixed token skip rate."""
    if width <= 0 or not 0 < eta <= 1 or not 0 <= skip <= 1:
        raise ValueError("invalid KV model")
    saved = 4 * width * (1 - (1 - F(skip)) / F(eta))
    if saved <= 0:
        return None
    return DYNAMIC_US * BW // saved + 1


def decode_us(n, width, skip, *, params=30_000_000, common_us=25, eta=ETA):
    """Expected times for five-layer dense, one-layer dense and one-layer sparse.

    n counts clustered history. Other work (including null/tail) is in common_us.
    width is aggregate KV width, with equal K and V sizes. The two models
    stream the same parameter bytes per step. No overlap across terms assumed.
    """
    if min(n, width, params) <= 0 or common_us < 0 or not 0 < eta <= 1 or not 0 <= skip <= 1:
        raise ValueError("invalid decode model")
    shared = F(2 * params, BW) + common_us
    kv = F(4 * width * n, BW)
    return shared + 5 * kv, shared + kv, shared + DYNAMIC_US + kv * (1 - F(skip)) / F(eta)


def packed_bytes(heads, dim, clusters, splits, retained_rows, visits, live=0):
    """Logical load/store bytes in the three JIT functions at positive delta.

    retained_rows sums retained historical rows across heads. visits sums
    gather's while-loop iterations (including the base and skipped intervals).
    Count active tensor elements before caching, compiler CSE and warp replication.
    """
    h, d, c, s = heads, dim, clusters, splits
    if min(h, d, c, s) < 1 or min(retained_rows, visits, live) < 0:
        raise ValueError("invalid sparse dimensions")
    select = h * (4*d + 8*c + 5 + 8*c*d + 4*c + c + 4*(c+2))
    split = h*s * (2*d + 4 + 4*c) + 12*visits
    merge = 8*h*s*(d+2) + 2*h*d
    return 4*d*(retained_rows + h*(1+live)), select + split + merge


def hd_work(d=32):
    """Nominal GEMM FLOPs and compulsory tensor bytes for four training layers."""
    c = 32
    chunks = 4 * 16 * 4 * (256 // c)
    # (C³, C²D, CD²) products in forward, recomputation and adjoint.
    macs = sum(x*c**3 + y*c*c*d + z*c*d*d for x, y, z in
               ((8, 4, 3), (8, 4, 2), (0, 8, 6)))
    inputs = c * (3 * d * 2 + 2 * 4)  # BF16 q,k,v plus FP32 g,beta
    y = c * d * 2
    state = d * d * 4
    fwd = inputs + y + state
    bwd = 2 * inputs + y + state
    return 2 * chunks * macs, chunks * (fwd + bwd)


def train_us(old_hd_fraction, hd_tflops=2):
    """Amdahl model using an assumed effective FP32 GEMM rate and 5 µs/launch."""
    if not 0 <= old_hd_fraction <= 1 or hd_tflops <= 0:
        raise ValueError("invalid training model")
    flops, traffic = hd_work(16)  # Historical Stage-2 cost model
    hd_us = max(F(flops, 1_000_000) / F(hd_tflops), F(traffic, BW))
    return (1 - F(old_hd_fraction)) * OLD_US + hd_us + 8 * 5


def run_roofline_checks():
    """Pin both sides of the proposed targets. Round only for reporting."""
    _require(ALG_FLOPS * 56_102 == 83_905_986_035_712 * 16, "EqT algorithmic ledger")
    _require(OLD_LEDGER_FLOPS * 56_102 == 89_520_307_961_856 * 16, "EqT executed ledger")
    _require(hd_work(16) == (3_590_324_224, 28_835_840), "HD GEMM or byte count")
    _require(hd_work()[0] == 5_771_362_304, "v3.2 D32 HD ledger")
    t = train_us(F(3, 4))
    target_us = F(ALG_FLOPS, 2_000_000)
    fraction = 1 - (target_us - train_us(1)) / OLD_US
    _require(train_us(fraction) == target_us, "training crossover")
    _require(t < target_us < min(train_us(F(1, 2)), train_us(F(3, 4), 1)), "training sensitivity")
    half = F(1, 2)
    for width, threshold in ((128, 35_575), (512, 8_894), (1024, 4_447)):
        _require(crossover(width, half) == threshold, "SOP27 crossover")
        for n in (threshold - 1, threshold):
            _, dense, sparse = decode_us(n, width, half)
            _require((sparse < dense) == (n == threshold), "integer boundary")
    _require(crossover(1024, 1 - ETA) is None, "zero net savings")
    _require(crossover(1024, 0) is None, "negative net savings")
    limit = ANCHOR * ETA / (1 - half)
    _require(limit < F(7, 2), "invalid frozen 4K multiplier")
    ratios = []
    for n, target in ((16_384, F(7, 2)), (32_768, F(9, 2))):
        llama, dense, sparse = decode_us(n, 1024, half)
        _require(llama / dense * (dense / sparse) == llama / sparse > target, "scaled target")
        slow, _, slow_sparse = decode_us(n, 1024, half, common_us=800)
        _require(slow / slow_sparse < target, "shared cost sensitivity")
        ratios.append(round(float(llama / sparse), 6))
    # At most C+S visited intervals per head since splits are disjoint.
    kv, extra = packed_bytes(32, 32, 128, 32, 32*8192, 32*(128+32))
    _require(kv == 33_558_528 and extra < DYNAMIC_US * BW, "packed traffic budget")
    return {
        "packed_16k_kv_and_overhead_bytes_bound": [kv, extra],
        "hd_gemm_flops_and_bytes": list(hd_work()),
        "assumed_train_alg_TF_s": round(float(target_us * 2 / t), 6),
        "assumed_train_stage2_ledger_TF_s": round(float(OLD_LEDGER_FLOPS / t / 1_000_000), 6),
        "old_hd_share_required_for_alg_2TF_s": round(float(fraction), 6),
        "first_win_width128": crossover(128, half),
        "frozen_4k_ratio_limit": round(float(limit), 6),
        "assumed_30M_width1024_16k_32k_speedup": ratios,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_roofline_checks(), sort_keys=True))
