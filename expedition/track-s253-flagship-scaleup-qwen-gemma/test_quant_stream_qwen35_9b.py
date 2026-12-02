#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
test_quant_stream_qwen35_9b.py -- pure-CPU (stdlib-only) test suite for the
EXP-Q121 Stage A1 streaming quantizer exact core.

Runs under `python3 -I -B`, `-I -O -B`, `-I -B -W error` with 0 failures and
0 bare `assert` statements (every check raises ValueError on failure).  No
numpy/torch/scipy required: this validates the reference oracle that every
live GPU operator must match.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import quant_stream_qwen35_9b as q

CHECKS = []


def check(name, ok, detail=""):
    if not ok:
        raise ValueError("TEST FAILED: %s :: %s" % (name, detail))
    CHECKS.append(name)
    print("  [PASS] %-48s %s" % (name, detail))


def raises_valueerror(fn):
    try:
        fn()
    except ValueError:
        return True
    return False


def main():
    rng = random.Random(2026)

    def mat(n, m, s=1.0):
        return [[rng.gauss(0, s) for _ in range(m)] for _ in range(n)]

    print("[test_quant_stream_qwen35_9b] stdlib oracle suite")

    # --- Hadamard ---
    for g in (2, 4, 32, 64, 128):
        H = q.hadamard_sylvester(g)
        check("hadamard_size_%d" % g, len(H) == g and len(H[0]) == g, "%dx%d" % (g, g))
        orth = max(abs(sum(H[i][t] * H[j][t] for t in range(g))
                       - (1.0 if i == j else 0.0))
                   for i in range(g) for j in range(g))
        check("hadamard_orth_%d" % g, orth < 1e-12, "max dev=%.2e" % orth)
    check("hadamard_nonpower2_refused", raises_valueerror(lambda: q.hadamard_sylvester(48)))
    check("hadamard_zero_refused", raises_valueerror(lambda: q.hadamard_sylvester(0)))

    H64 = q.hadamard_sylvester(64)
    W = mat(12, 128)
    rt = q.bh_decode_ref(q.bh_encode_ref(W, H64, 64), H64, 64)
    rerr = max(abs(rt[i][j] - W[i][j]) for i in range(12) for j in range(128))
    check("bh_roundtrip", rerr < 1e-10, "max err=%.2e" % rerr)
    check("bh_misaligned_refused",
          raises_valueerror(lambda: q.bh_encode_ref(mat(4, 65), H64, 64)))

    # --- quantizer level sets / equivariance / full-scale ---
    for nl, bpw in ((4, 2.0), (8, 3.0), (16, 4.0)):
        codes, deltas = q.quant_codes_ref(W, nl, 64)
        flat = {c for row in codes for c in row}
        check("levels_%d" % nl, flat == set(range(nl)), "%d levels, %.1f bpw" % (len(flat), bpw))
        Wq = q.dequant_ref(codes, deltas, nl, 64)
        # sign equivariance
        nc, _ = q.quant_codes_ref([[-x for x in r] for r in W], nl, 64)
        Wn = q.dequant_ref(nc, deltas, nl, 64)
        se = max(abs(Wn[i][j] + Wq[i][j]) for i in range(12) for j in range(128))
        check("sign_equiv_%d" % nl, se < 1e-12, "max=%.2e" % se)
        # row permutation equivariance
        pm = list(range(12))
        rng.shuffle(pm)
        pc, pd = q.quant_codes_ref([W[pm[i]] for i in range(12)], nl, 64)
        Wp = q.dequant_ref(pc, pd, nl, 64)
        pe = max(abs(Wp[i][j] - Wq[pm[i]][j]) for i in range(12) for j in range(128))
        check("rowperm_equiv_%d" % nl, pe < 1e-12, "max=%.2e" % pe)
        # full-scale utilization
        fs = 0.0
        for i in range(12):
            for b in range(2):
                amax = max(abs(x) for x in W[i][b * 64:(b + 1) * 64])
                qmax = max(abs(x) for x in Wq[i][b * 64:(b + 1) * 64])
                fs = max(fs, abs(qmax - amax))
        check("fullscale_%d" % nl, fs < 1e-9, "max|qmax-amax|=%.2e" % fs)
        # zero matrix -> all codes map to smallest magnitude, finite
        zc, zd = q.quant_codes_ref([[0.0] * 64], nl, 64)
        zq = q.dequant_ref(zc, zd, nl, 64)
        check("zero_matrix_finite_%d" % nl, all(math.isfinite(x) for x in zq[0]),
              "delta floor keeps finite")
    check("levels_5_refused", raises_valueerror(lambda: q.quant_codes_ref(W, 5, 64)))
    check("quant_misaligned_refused",
          raises_valueerror(lambda: q.quant_codes_ref(mat(4, 65), 8, 64)))

    # --- Q8_0 groupwise embed/lm_head quantizer (Phase-2 upgrade) ---
    We = mat(128, 256, 0.02)                     # Gaussian mock embedding rows
    qc, qd = q.q8_codes_ref(We, 64)
    Wq8 = q.q8_dequant_ref(qc, qd, 64)
    sdb = q.sqnr_db(We, Wq8)
    check("q8_sqnr_gaussian_ge38dB", sdb >= 38.0, "SQNR=%.2f dB (>=38)" % sdb)
    flat8 = {c for row in qc for c in row}
    check("q8_code_range", min(flat8) >= -127 and max(flat8) <= 127,
          "%d distinct codes in [-127,127]" % len(flat8))
    nc8, _ = q.q8_codes_ref([[-x for x in r] for r in We], 64)
    Wn8 = q.q8_dequant_ref(nc8, qd, 64)
    se8 = max(abs(Wn8[i][j] + Wq8[i][j]) for i in range(128) for j in range(256))
    check("q8_sign_equivariance", se8 < 1e-12, "max=%.2e" % se8)
    fs8 = 0.0
    for i in range(128):
        for b in range(4):
            amax = max(abs(x) for x in We[i][b * 64:(b + 1) * 64])
            qmax = max(abs(x) for x in Wq8[i][b * 64:(b + 1) * 64])
            fs8 = max(fs8, abs(qmax - amax))
    check("q8_fullscale", fs8 < 1e-9, "max|qmax-amax|=%.2e" % fs8)
    z8c, z8d = q.q8_codes_ref([[0.0] * 64], 64)
    z8q = q.q8_dequant_ref(z8c, z8d, 64)
    check("q8_zero_matrix_finite", all(math.isfinite(x) for x in z8q[0]),
          "delta floor keeps finite")
    # row-permutation equivariance (embedding row order must not matter)
    pm8 = list(range(128))
    rng.shuffle(pm8)
    pc8, pd8 = q.q8_codes_ref([We[pm8[i]] for i in range(128)], 64)
    Wp8 = q.q8_dequant_ref(pc8, pd8, 64)
    pe8 = max(abs(Wp8[i][j] - Wq8[pm8[i]][j]) for i in range(128) for j in range(256))
    check("q8_rowperm_equivariance", pe8 < 1e-12, "max=%.2e" % pe8)
    check("q8_misaligned_refused",
          raises_valueerror(lambda: q.q8_codes_ref(mat(4, 65), 64)))
    check("q8_bytes_misaligned_refused", raises_valueerror(lambda: q.q8_bytes(65)))
    check("q8_eff_bpw", q.q8_effective_bpw() == Fraction(33, 4), "8 + 16/64 = 33/4")
    check("q8_bytes_exact", q.q8_bytes(64) == 66 and q.q8_bytes(640) == 660,
          "64 params -> 64 codes + 2 scale bytes")

    # --- bit packing ---
    for bits, nl in ((2, 4), (3, 8), (4, 16)):
        for n in (1, 7, 64, 65, 257):
            codes = [rng.randrange(nl) for _ in range(n)]
            buf = q.pack_bits(codes, bits)
            back = q.unpack_bits(buf, bits, n)
            check("pack_%dbit_n%d" % (bits, n), back == codes and len(buf) == q.packed_bytes(n, bits),
                  "%d codes -> %d B" % (n, len(buf)))
    check("pack_range_refused", raises_valueerror(lambda: q.pack_bits([16], 4)))
    check("pack_bits_refused", raises_valueerror(lambda: q.pack_bits([0], 5)))
    # known layout: 4-bit codes [1,2] -> byte 0x21 (LSB-first)
    check("pack_layout_4bit", q.pack_bits([1, 2], 4) == bytes([0x21]), "0x21 LSB-first")
    check("pack_layout_2bit", q.pack_bits([1, 2, 3, 0], 2) == bytes([0b00111001]), "0x39")

    # --- (P,S) folding invariance ---
    dm, df = 24, 64
    Wg, Wu, Wd = mat(df, dm, 0.2), mat(df, dm, 0.2), mat(dm, df, 0.2)
    x = [rng.gauss(0, 1) for _ in range(dm)]
    y = q.swiglu_ref(x, Wg, Wu, Wd)
    perm = list(range(df))
    rng.shuffle(perm)
    signs = [rng.choice((-1, 1)) for _ in range(df)]
    gf, uf, df_ = q.fold_ps_ref(Wg, Wu, Wd, perm, signs)
    yf = q.swiglu_ref(x, gf, uf, df_)
    drift = max(abs(yf[i] - y[i]) for i in range(dm))
    check("ps_invariance", drift < 1e-9, "max drift=%.2e" % drift)
    # identity perm + all-ones signs -> EXACT zero drift
    gi, ui, di = q.fold_ps_ref(Wg, Wu, Wd, list(range(df)), [1] * df)
    yi = q.swiglu_ref(x, gi, ui, di)
    check("ps_identity_exact", max(abs(yi[i] - y[i]) for i in range(dm)) == 0.0, "drift=0")
    check("fold_nonbijective_refused",
          raises_valueerror(lambda: q.fold_ps_ref(Wg, Wu, Wd, [0] * df, signs)))
    check("fold_badsigns_refused",
          raises_valueerror(lambda: q.fold_ps_ref(Wg, Wu, Wd, perm, [2] * df)))
    check("fold_dff_mismatch_refused",
          raises_valueerror(lambda: q.fold_ps_ref(Wg, Wu, mat(dm, df + 1), perm, signs)))

    # --- byte accounting ---
    check("packed_bytes_3bit", q.packed_bytes(64, 3) == 24)
    check("packed_bytes_4bit", q.packed_bytes(64, 4) == 32)
    check("packed_bytes_2bit", q.packed_bytes(64, 2) == 16)
    check("packed_bytes_ceil", q.packed_bytes(1, 3) == 1 and q.packed_bytes(3, 3) == 2)
    check("scale_bytes", q.scale_bytes(64) == 2 and q.scale_bytes(640) == 20)
    check("scale_misaligned_refused", raises_valueerror(lambda: q.scale_bytes(65)))
    check("eff_bpw_3", q.effective_bpw(3) == Fraction(13, 4))
    check("eff_bpw_4", q.effective_bpw(4) == Fraction(17, 4))
    check("eff_bpw_2", q.effective_bpw(2) == Fraction(9, 4))
    nq = q.quantizable_text_params()
    check("nquant_reasonable", 6_500_000_000 < nq < 7_500_000_000, "n_quant=%d" % nq)
    pb = q.protected_text_bytes()
    check("protected_legacy_bf16_reasonable", 3_500_000_000 < pb < 4_500_000_000,
          "legacy protected=%d B" % pb)
    # Phase-2 Q8 embed/head exact byte accounting
    eh = q.embed_head_params()
    check("embed_head_params_exact", eh == 2 * 248320 * 4096 == 2034237440,
          "embed+head params=%d" % eh)
    check("embed_head_q8_bytes_exact", q.embed_head_q8_bytes() == 2097807360,
          "Q8 embed+head=%d B (%.4f GiB)" % (q.embed_head_q8_bytes(),
                                             q.embed_head_q8_bytes() / 1024 ** 3))
    check("legacy_bf16_embed_head_exact", q.legacy_bf16_embed_head_bytes() == 4068474880,
          "BF16 embed+head=%d B" % q.legacy_bf16_embed_head_bytes())
    check("q8_reclaim_exact", q.embed_head_reclaim_bytes() == 1970667520,
          "reclaim=%d B = %.4f GiB" % (q.embed_head_reclaim_bytes(),
                                       q.embed_head_reclaim_bytes() / 1024 ** 3))
    check("protected_small_exact", q.protected_small_bytes() == 14708736,
          "small protected=%d B" % q.protected_small_bytes())
    check("protected_q8_total", q.protected_small_bytes() + q.embed_head_q8_bytes()
          == 2112516096, "new protected+Q8 scope=%d B" % (q.protected_small_bytes()
                                                          + q.embed_head_q8_bytes()))
    b3, b4 = q.arm_static_bytes(3), q.arm_static_bytes(4)
    check("static_a0_gib", 4.4 < b3 / 1024 ** 3 < 4.8,
          "A0 static=%.4f GiB (Q8 embed/head)" % (b3 / 1024 ** 3))
    check("static_a_ref4_gib", 5.2 < b4 / 1024 ** 3 < 5.6,
          "A_ref4 static=%.4f GiB (Q8 embed/head)" % (b4 / 1024 ** 3))
    check("static_ordering", b4 > b3, "A_ref4 > A0")
    check("a0_under_kg1", b3 / 1024 ** 3 <= 7.2, "A0 fits KG-1 arena")
    check("a_ref4_under_kg1", b4 / 1024 ** 3 <= 7.2,
          "A_ref4 NOW fits KG-1 (Phase-1 finding resolved)")
    check("kg1_headroom_ref4", 7.2 - b4 / 1024 ** 3 > 1.5,
          "A_ref4 headroom=%.3f GiB" % (7.2 - b4 / 1024 ** 3))
    check("kg1_headroom_a0", 7.2 - b3 / 1024 ** 3 > 2.3,
          "A0 headroom=%.3f GiB" % (7.2 - b3 / 1024 ** 3))
    check("static_exact_a0", b3 == 2592079872 + 216006656 + 14708736 + 2097807360,
          "A0 static=%d B exact sum" % b3)
    check("static_exact_ref4", b4 == 3456106496 + 216006656 + 14708736 + 2097807360,
          "A_ref4 static=%d B exact sum" % b4)

    # --- mixed-bit allocation parity + monotonicity ---
    for trial in range(5):
        nb = 32
        sens = [rng.random() for _ in range(nb)]
        nppb = [nq // nb] * nb
        nppb[-1] += nq - sum(nppb)
        bits = q.mixed_bits_allocation(sens, nppb, frac_extreme=0.2)
        tb = sum(b * n for b, n in zip(bits, nppb))
        check("alloc_parity_trial%d" % trial, abs(Fraction(tb, nq) - 3) <= Fraction(1, 100),
              "eff=%s" % Fraction(tb, nq))
        hi = [sens[i] for i in range(nb) if bits[i] == 4]
        lo = [sens[i] for i in range(nb) if bits[i] == 2]
        check("alloc_monotone_trial%d" % trial, (not hi or not lo) or min(hi) >= max(lo),
              "4bit>=2bit sensitivity")
        check("alloc_levels_valid_trial%d" % trial, all(b in (2, 3, 4) for b in bits))
    check("alloc_length_refused",
          raises_valueerror(lambda: q.mixed_bits_allocation([1, 2], [10])))

    # --- splits ---
    cal = ["a", "b", "shared", "c"]
    ev = ["shared", "d", "e"]
    c2, e2, np_ = q.purge_shared_docs(cal, ev)
    check("purge_count", np_ == 1 and "shared" not in c2 and "shared" not in e2)
    check("disjoint_pass", q.verify_disjoint(c2, e2))
    check("disjoint_overlap_refused", raises_valueerror(lambda: q.verify_disjoint(["x"], ["x"])))
    check("seq_disjoint_pass", q.verify_seq_disjoint([[1, 2]], [[3, 4]]))
    check("seq_collision_refused",
          raises_valueerror(lambda: q.verify_seq_disjoint([[1, 2]], [[1, 2]])))

    # --- bootstrap ---
    ci = q.bootstrap_ci_paired([0.02] * 80 + [-0.02] * 80, n_boot=400, seed=3)
    check("bootstrap_brackets", ci["ci_lo"] <= ci["mean"] <= ci["ci_hi"],
          "mean=%.4f [%.4f,%.4f]" % (ci["mean"], ci["ci_lo"], ci["ci_hi"]))
    cz = q.bootstrap_ci_paired([0.0] * 30, n_boot=100, seed=1)
    check("bootstrap_zero", cz["ci_lo"] == 0.0 and cz["ci_hi"] == 0.0)
    check("bootstrap_empty_refused", raises_valueerror(lambda: q.bootstrap_ci_paired([])))
    cd = q.bootstrap_ci_paired([0.05] * 50, n_boot=300, seed=2)
    check("bootstrap_positive_shift", cd["ci_lo"] > 0.0, "all-positive delta CI>0")

    # --- crest factor ---
    check("crest_spike", abs(q.crest_factor_ref([[1.0, 0, 0, 0]]) - 2.0) < 1e-9)
    check("crest_flat", abs(q.crest_factor_ref([[1.0, 1.0, 1.0, 1.0]]) - 1.0) < 1e-9)

    # --- tensor classification ---
    cases = {
        "model.language_model.layers.0.mlp.gate_proj.weight": "quant",
        "model.language_model.layers.3.self_attn.q_proj.weight": "quant",
        "model.language_model.layers.0.linear_attn.in_proj_qkv.weight": "quant",
        "model.language_model.layers.0.linear_attn.in_proj_z.weight": "quant",
        "model.language_model.layers.0.linear_attn.out_proj.weight": "quant",
        "model.language_model.layers.0.linear_attn.conv1d.weight": "protected",
        "model.language_model.layers.0.linear_attn.A_log": "protected",
        "model.language_model.layers.0.linear_attn.dt_bias": "protected",
        "model.language_model.layers.0.linear_attn.in_proj_a.weight": "protected",
        "model.language_model.layers.0.linear_attn.in_proj_b.weight": "protected",
        "model.language_model.layers.0.input_layernorm.weight": "protected",
        "model.language_model.layers.3.self_attn.q_norm.weight": "protected",
        "model.language_model.embed_tokens.weight": "embed_q8",
        "lm_head.weight": "embed_q8",
        "model.visual.blocks.0.attn.qkv.weight": "vision",
        "mtp.layers.0.mlp.gate_proj.weight": "mtp",
    }
    for name, want in cases.items():
        got, _ = q.classify_tensor(name)
        check("classify_%s" % name.split(".")[-2] + "_" + name.split(".")[-1],
              got == want, "%s -> %s" % (name[-40:], got))

    # --- NVML monitor structure (no GPU init) ---
    mon = q.NvmlMonitor(hz=100)
    check("nvml_construct", mon.hz == 100 and mon.ok_cnt == 0 and mon._thread is None)
    check("nvml_has_lock", hasattr(mon, "_lock") and hasattr(mon, "_stop"))

    # --- require fail-closed ---
    check("require_fail_closed", raises_valueerror(lambda: q.require(False, "x")))
    check("require_pass", q.require(True, "x") is None)

    # --- aggregate the module's own selftest ---
    inner = q.cpu_selftest()
    check("module_cpu_selftest", inner["n_checks"] > 30, "%d inner checks" % inner["n_checks"])

    print("\n[test_quant_stream_qwen35_9b] %d checks PASS, 0 failures, 0 bare asserts"
          % len(CHECKS))
    return len(CHECKS)


if __name__ == "__main__":
    n = main()
    print("TOTAL_CHECKS=%d" % n)
    sys.exit(0)
