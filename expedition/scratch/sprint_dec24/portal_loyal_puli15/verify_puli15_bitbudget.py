#!/usr/bin/env python3
"""verify_puli15_bitbudget.py — SOP-25/SOP-27 exact rational verifier for the
published Loyal Puli 1.5 packed format (`glimmer-ternary-v1`, stage sustain_0006).

ZERO shared code with the published codec: every quantity is recomputed from
first principles using only `int` and `fractions.Fraction`.  ZERO floats
anywhere in bit-accounting or IEEE-754 binary16 checks.  ZERO bare `assert`
statements (explicit `if ...: raise AssertionError(...)`, so every check
survives `python3 -O`).  Deterministic stdout (no paths, no timestamps, no
environment reads, no file I/O), so the 3x R4 parity runs
(`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) must produce
byte-identical stdout.

Published constants cited from the local excavation scratch (relative paths):
  depth2/config.json      architecture: 52 layers, hidden 6656, intermediate
                          19968, 32 Q heads / 2 KV heads, head_dim 128,
                          vocab 202048, untied embeddings
  depth2/codec.py         packT/unpackT (5 trits/byte), 1-byte log2 scale
                          2^((b-128)/24), 8x2-bit gain LUT per 128-block,
                          per-row reference .r, per-column diagonal .d,
                          4-bit (zero-point 7.5) / 3-bit (zero-point 3.5) paths
  depth2/packed_ops.py    Triton decode: div/mod by {1,3,9,27,81}, gain byte
                          i//64 shift (i//16%4)*2, scale i//128, ref per row
  depth2/puli_mlx.py      Metal recode() + MULTIPLY/EX kernels, mask
                          0xC000C000, LUT half literals, rot512 constant,
                          assert: no .A/.B tensors in shipped layers
  depth2/unpack.py        published assert: 627 tensors, 55709561856 bytes
                          after BF16 expansion
  depth2/pack.json        weights_bytes 6953901944, layers 52
  depth1/hf_model_card.md size table (decimal GB, 2dp) and benchmark table
"""
import hashlib
from fractions import Fraction as F

REPORT = []
NCHECKS = [0]


def emit(line=""):
    REPORT.append(line)


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)
    NCHECKS[0] += 1
    emit("PASS  " + msg)


def ceil_div(a, b):
    return -(-a // b)


def dec(fr, places=6):
    """Decimal string of a Fraction, round-half-up, integer arithmetic only."""
    neg = fr < 0
    if neg:
        fr = -fr
    num = fr.numerator * 10 ** places
    den = fr.denominator
    scaled = (2 * num + den) // (2 * den)
    s = str(scaled).rjust(places + 1, "0")
    out = s[:-places] + "." + s[-places:] if places else s
    return ("-" if neg else "") + out


def round_int(fr):
    """Round a non-negative Fraction to nearest int, half up."""
    return (2 * fr.numerator + fr.denominator) // (2 * fr.denominator)


def in_interval(x, gb2dp):
    """x bytes lies in the 2-decimal-place decimal-GB rounding interval."""
    lo = (gb2dp * 10 - 5) * 1000000
    hi = (gb2dp * 10 + 5) * 1000000
    return lo <= x < hi


# ----------------------------------------------------------------------------
# Section 1 — architecture census (from depth2/config.json), anchored to the
# published unpack.py assert (627 tensors / 55709561856 BF16 bytes).
# ----------------------------------------------------------------------------
emit("== S1 architecture census ==")
L, H, I = 52, 6656, 19968
HQ, HKV, HD, V = 32, 2, 128, 202048
Q_OUT, KV_OUT = HQ * HD, HKV * HD
check(Q_OUT == 4096 and KV_OUT == 256, "head math: 32*128=4096 Q out, 2*128=256 KV out")

# per-layer matrices: (name, M=out, K=in, kind)
TERN = [("q_proj", Q_OUT, H), ("attn_gate", Q_OUT, H), ("o_proj", H, Q_OUT),
        ("mlp_gate", I, H), ("mlp_up", I, H), ("mlp_down", H, I)]
Q4 = [("k_proj", KV_OUT, H), ("v_proj", KV_OUT, H)]
check(all(K % 128 == 0 for _, _, K in TERN), "all ternary K divisible by 128 (block size)")
check(all(K % 64 == 0 for _, _, K in TERN + Q4) and H % 64 == 0,
      "all K divisible by 64 (gain/scale group size)")
check(H % 8 == 0, "hidden 6656 divisible by 8 (3-bit pack3 row granularity)")

tern_params = L * sum(M * K for _, M, K in TERN)
kv_params = L * sum(M * K for _, M, K in Q4)
head_params = V * H
emb_params = V * H
norm_params = L * 4 * H + H          # 4 sandwich norms per layer + final norm
total_params = tern_params + kv_params + head_params + emb_params + norm_params
check(len(TERN) * L == 312, "312 ternary matrices (6 per layer x 52)")
check(tern_params == 24986517504, "ternary params = 24,986,517,504 (card: 24.99B)")
check(27845000000 <= total_params < 27855000000,
      "total params 27,854,780,928 rounds to card's 27.85B")
bf16_bytes = 2 * total_params
n_tensors = L * (len(TERN) + len(Q4) + 4) + 3   # + embed, lm_head, final norm
check(bf16_bytes == 55709561856,
      "BF16 expansion = 55,709,561,856 bytes == unpack.py published assert (EXACT)")
check(n_tensors == 627, "tensor count 627 == unpack.py published assert (EXACT)")
emit("INFO  params: tern=%d kv=%d head=%d emb=%d norms=%d total=%d"
     % (tern_params, kv_params, head_params, emb_params, norm_params, total_params))

# 16-bit column of the card size table
check(in_interval(2 * tern_params, 4997), "16-bit ternary 49,973,035,008 B in card 49.97 GB interval")
check(in_interval(2 * kv_params, 35), "16-bit K/V 354,418,688 B in card 0.35 GB interval")
check(in_interval(2 * head_params, 269), "16-bit lm_head 2,689,662,976 B in card 2.69 GB interval")
check(in_interval(2 * emb_params, 269), "16-bit embeddings 2,689,662,976 B in card 2.69 GB interval")

# ----------------------------------------------------------------------------
# Section 2 — ternary codec bit-budget (depth2/codec.py + packed_ops.py).
# ----------------------------------------------------------------------------
emit("== S2 ternary codec bit-budget ==")
# packT: trits (x+1) in {0,1,2} packed 5/byte as y0+3y1+9y2+27y3+81y4,
# tail of the FLATTENED MATRIX padded to a multiple of 5 (not per block).
check(3 ** 5 == 243 and 243 <= 256, "3^5=243 <= 256: 5 trits fit one byte")
check(2 * (1 + 3 + 9 + 27 + 81) == 242, "max packed byte value = 242 = 3^5-1")
ok = True
for byte in range(243):
    digs = [(byte // m) % 3 for m in (1, 3, 9, 27, 81)]
    if sum(d * m for d, m in zip(digs, (1, 3, 9, 27, 81))) != byte:
        ok = False
check(ok, "base-3 pack/unpack round-trips exactly over all 243 valid byte values")
alias = [(byte // m) % 3 for m in (1, 3, 9, 27, 81) for byte in (243, 255)]
check(all(0 <= d <= 2 for d in alias),
      "QUIRK: invalid bytes 243..255 still decode to digits 0..2 (silent aliasing, no per-block error detection)")

# per-matrix trit bytes = ceil(M*K/5); blocks share byte boundaries
q_bytes = {}
for name, M, K in TERN:
    q_bytes[(M, K)] = ceil_div(M * K, 5)
check(q_bytes[(4096, 6656)] == 5452596 and q_bytes[(19968, 6656)] == 26581402
      and q_bytes[(6656, 19968)] == 26581402, "per-matrix ceil(MK/5) trit bytes computed")
T_q = L * sum(q_bytes[(M, K)] for _, M, K in TERN)
T_s = tern_params // 128          # 1 scale byte per 128 weights
T_g = tern_params // 64           # 8x2-bit gains = 2 bytes per 128 weights
rows_total = L * sum(M for _, M, K in TERN)
cols_total = L * sum(K for _, M, K in TERN)
check(T_q == 4997303688, "total trit bytes = 4,997,303,688")
check(T_s == 195207168 and T_g == 390414336, "scale bytes 195,207,168 / gain bytes 390,414,336")
check(rows_total == 3194880 and cols_total == 2635776,
      "per-row .r elements 3,194,880 / per-column .d elements 2,635,776")
pad_slots = T_q * 5 - tern_params
check(pad_slots == 936, "model-wide trit padding waste = 936 slots (per-matrix tail only)")

trit_bw = F(8 * T_q, tern_params)
naive_block_bw = F(8 * ceil_div(128, 5), 128)
check(naive_block_bw == F(13, 8), "naive per-block view ceil(128/5)=26 B -> 13/8 = 1.625 b/w")
check(trit_bw < naive_block_bw and trit_bw > F(8, 5),
      "actual per-matrix packing (8/5 + waste) is BELOW the naive 13/8 per-block view")
emit("INFO  trit b/w exact = %s = %s (naive per-block 13/8 = 1.625 overcounts)"
     % (trit_bw, dec(trit_bw, 8)))

scale_bw = F(8, 128)
gain_bw = F(16, 128)
block_local_bw = F(8, 5) + scale_bw + gain_bw
check(scale_bw == F(1, 16) and gain_bw == F(1, 8), "scale = 1/16 b/w, gains = 1/8 b/w exactly")
check(block_local_bw == F(143, 80), "block-local rate = 143/80 = 1.7875 b/w exactly (ideal packing)")
actual_blocklocal = T_q + T_s + T_g
check(F(tern_params * 143, 640) != F(actual_blocklocal, 1),
      "idealized 143/80 byte total is NON-integer; actual includes padding waste")
waste_bytes = F(pad_slots * 8, 5 * 8)
check(F(actual_blocklocal, 1) - F(tern_params * 143, 640) == waste_bytes,
      "padding waste = 936 slots x 8/5 bits = 187.2 bytes exactly")
emit("INFO  block-local actual = %d B = %s GB -> card 2dp = 5.58, NOT 5.59"
     % (actual_blocklocal, dec(F(actual_blocklocal, 10 ** 9), 6)))
check(not in_interval(actual_blocklocal, 559),
      "excavation-report claim '1.7875 b/w reproduces 5.59 GB' is FALSE (lands in 5.58 interval)")

# gain indexing consistency between codec.py and packed_ops.py
ok = True
for i in range(128):
    po_byte, po_shift = i // 64, (i // 16 % 4) * 2
    codec_gain_idx = i // 16
    if (po_byte * 4 + po_shift // 2) != codec_gain_idx:
        ok = False
check(ok, "gain indexing identical in codec.py and packed_ops.py: 8 gains x 16 weights per 128-block")
check(F(16, 128) == gain_bw, "8 gains x 2 bits = 16 bits per 128 weights = 2 bytes")

# scale byte semantics: 2^((b-128)/24) x per-row reference .r
check(F(0 - 128, 24) == F(-16, 3) and F(255 - 128, 24) == F(127, 24),
      "scale exponent range = [-16/3, 127/24] octaves, step 1/24, bias 128 (exact Fractions)")

# LUT as exact rationals
LUT = [F(31, 50), F(43, 50), F(28, 25), F(37, 25)]
check(LUT == [F(62, 100), F(86, 100), F(112, 100), F(148, 100)],
      "gain LUT {0.62,0.86,1.12,1.48} = exact Fractions {31/50, 43/50, 28/25, 37/25}")
ratios = [LUT[1] / LUT[0], LUT[2] / LUT[1], LUT[3] / LUT[2]]
check(ratios == [F(43, 31), F(56, 43), F(37, 28)],
      "LUT step ratios exactly 43/31, 56/43, 37/28 (near-geometric, ~1.30-1.39)")

# ----------------------------------------------------------------------------
# Section 3 — full byte budget + auxiliary-dtype hypothesis search against the
# card's 2dp decimal-GB rounding intervals and pack.json weights_bytes.
# ----------------------------------------------------------------------------
emit("== S3 full byte budget + aux-dtype hypothesis search ==")
PUB_WEIGHTS_BYTES = 6953901944      # depth2/pack.json
CARD = {"tern": 559, "kv": 10, "head": 71, "emb": 55}   # 2dp decimal GB x100

def category_bytes(a, b, c4, c3):
    """a=bytes/.r elem, b=bytes/.d elem, c4=bytes/4-bit scale, c3=bytes/3-bit scale."""
    tern = T_q + T_s + T_g + rows_total * a + cols_total * b
    kv_q = L * sum(M * K // 2 for _, M, K in Q4)
    kv_s = L * sum(M * (K // 64) for _, M, K in Q4) * c4
    kv_d = L * sum(K for _, M, K in Q4) * b
    kv = kv_q + kv_s + kv_d
    head = head_params // 2 + (V * (H // 64)) * c4 + H * b
    emb = emb_params * 3 // 8 + (V * (H // 64)) * c3 + H * b
    norms = norm_params * 2
    return tern, kv, head, emb, norms

check(head_params % 2 == 0 and emb_params % 8 == 0,
      "4-bit nibble packing (MK/2) and 3-bit packing (3MK/8) are exact integers")

survivors = []
for a in (1, 2, 4):
    for b in (1, 2, 4):
        for c4 in (1, 2, 4):
            for c3 in (1, 2, 4):
                t, k, h, e, n = category_bytes(a, b, c4, c3)
                if (in_interval(t, CARD["tern"]) and in_interval(k, CARD["kv"])
                        and in_interval(h, CARD["head"]) and in_interval(e, CARD["emb"])):
                    tot = t + k + h + e + n
                    survivors.append((abs(tot - PUB_WEIGHTS_BYTES), a, b, c4, c3, tot, t, k, h, e))
survivors.sort()
check(len(survivors) > 0, "at least one aux-dtype hypothesis fits all four card intervals")
best = survivors[0]
check((best[1], best[2], best[3], best[4]) == (2, 2, 2, 2),
      "best-fit hypothesis: .r=2B, .d=2B, 4-bit scale=2B, 3-bit scale=2B (unique minimum residual)")
sensible = [s for s in survivors if s[1] in (2, 4) and s[2] in (2, 4)]
check(len(sensible) == 1 and (sensible[0][1], sensible[0][2]) == (2, 2),
      "among real float sizes {2,4} bytes, (r,d)=(2,2) is the UNIQUE fit to the card intervals")
emit("INFO  top hypotheses (residual vs pack.json, r,d,s4,s3 bytes, total):")
for s in survivors[:5]:
    emit("INFO    resid=%d  r=%d d=%d s4=%d s3=%d  total=%d" % (s[0], s[1], s[2], s[3], s[4], s[5]))
check(all(s[0] != 0 for s in survivors),
      "NO hypothesis reproduces pack.json weights_bytes exactly (open residual, see below)")

t, k, h, e, n = category_bytes(2, 2, 2, 2)
check(t == 5594586504, "ternary total (2B aux) = 5,594,586,504 B")
check(in_interval(t, 559), "ternary 5.594586504 GB inside card 5.59 GB interval [5.585,5.595)")
check(k == 95526912 and in_interval(k, 10), "K/V 4-bit total 95,526,912 B inside card 0.10 GB interval")
check(h == 714455040 and in_interval(h, 71), "lm_head 4-bit total 714,455,040 B inside card 0.71 GB interval")
check(e == 546351104 and in_interval(e, 55), "embeddings 3-bit total 546,351,104 B inside card 0.55 GB interval")
check(n == 2782208, "BF16 norms = 2,782,208 B (card row also includes tokenizer/loaders text)")
total_best = t + k + h + e + n
residual = PUB_WEIGHTS_BYTES - total_best
check(total_best == 6953701768, "best-fit grand total = 6,953,701,768 B")
check(residual == 200176,
      "residual vs pack.json = +200,176 B (0.0029%%) — consistent with safetensors container")
emit("INFO  residual +200,176 B over 55 .st files ~= header overhead; UNVERIFIED (binaries not downloaded)")

tern_bw_allin = F(8 * t, tern_params)
kv_bw = F(8 * k, kv_params)
head_bw = F(8 * h, head_params)
emb_bw = F(8 * e, emb_params)
check(kv_bw == F(69, 16), "K/V exact rate = 69/16 = 4.3125 b/w (4 + 1/4 scale + 1/16 diagonal)")
emit("INFO  exact b/w: ternary(all-in)=%s=%s  kv=%s  head=%s=%s  emb=%s=%s"
     % (tern_bw_allin, dec(tern_bw_allin, 6), kv_bw, head_bw, dec(head_bw, 6), emb_bw, dec(emb_bw, 6)))
check(round_int(tern_bw_allin * 100) == 179,
      "ternary all-in rate rounds to card-quoted 1.79 b/w")

# card totals include tokenizer/loaders text; check consistency intervals
w16 = bf16_bytes
text_lo_16 = 55735000000 - w16
text_hi_16 = 55745000000 - w16
text_lo_pk = 6975000000 - PUB_WEIGHTS_BYTES
text_hi_pk = 6985000000 - PUB_WEIGHTS_BYTES
check(text_lo_16 > 0 and text_lo_pk > 0, "card totals exceed weights-only bytes (text included)")
check(max(text_lo_16, text_lo_pk) < min(text_hi_16, text_hi_pk),
      "implied tokenizer+loader text size intervals overlap (16-bit and packed cards consistent)")
ratio8 = F(w16, PUB_WEIGHTS_BYTES)
check(7.95 <= ratio8 < 8.05 or F(795, 100) <= ratio8 < F(805, 100),
      "16-bit/packed ratio = %s = %s -> card's '8.0x smaller' holds" % (ratio8, dec(ratio8, 4)))

# ----------------------------------------------------------------------------
# Section 4 — benchmark arithmetic (depth1/hf_model_card.md), exact Fractions.
# ----------------------------------------------------------------------------
emit("== S4 benchmark arithmetic ==")
# (puli15, full, published kept%) — scores as exact rationals
BENCH = [
    ("Underdog Tool Bench", F(91), F(92), 99),
    ("Underdog Bench", F(175, 2), F(917, 10), 95),
    ("IFEval", F(441, 5), F(937, 10), 94),
    ("tau2-bench", F(412, 5), F(91), 91),
    ("HumanEval+", F(829, 10), F(939, 10), 88),
    ("MuSR", F(131, 2), F(397, 5), 83),
    ("tau3-bench", F(663, 10), F(409, 5), 81),
]
ratios_b = []
for name, p, f, kept in BENCH:
    r = p / f
    ratios_b.append(r)
    est = round_int(100 * r)
    if est != kept:
        emit("FLAG  %s: computable kept = %s%% (rounds to %d) vs published %d%%"
             % (name, dec(100 * r, 4), est, kept))
    else:
        check(True, "%s kept %d%% reproducible from published scores" % (name, kept))
mean_ratio = sum(ratios_b) / 7
check(round_int(100 * mean_ratio) == 90,
      "unweighted mean of 7 kept-ratios = %s%% -> card's '90%% average' holds"
      % dec(100 * mean_ratio, 4))
check(round_int(F(631, 7)) == 90, "mean of published kept column 631/7 = 90.14 -> 90 also holds")

# solve-count cross-checks
check(round_int(100 * F(229, 253)) == 91, "tau2 solve counts 229/253 = 90.51% -> 91 (consistent)")
check(round_int(100 * F(248, 306)) == 81, "tau3 solve counts 248/306 = 81.05% -> 81 (consistent)")
check(round_int(100 * F(105, 110)) == 95, "Underdog Bench 105/110 = 95.45% -> 95 (consistent)")
check(round_int(100 * F(91, 92)) == 99, "Tool Bench 91/92 = 98.91% -> 99 (consistent)")
check(round_int(100 * F(136, 154)) == 88, "HumanEval+ 136/154 = 88.31% -> 88 (consistent)")

# MuSR kept% feasibility under 1dp score rounding
mu_lo = 100 * F(6545, 7945)
mu_hi = 100 * F(6555, 7935)
mu_pt = 100 * F(655, 794)
check(mu_lo < F(825, 10) < mu_hi,
      "BORDERLINE: MuSR kept point estimate %s%% rounds to 82, but 1dp uncertainty interval"
      % dec(mu_pt, 4))
emit("INFO  MuSR kept feasible interval [%s, %s]%% straddles 82.5 -> published 83%% achievable"
     % (dec(mu_lo, 4), dec(mu_hi, 4)))
emit("INFO  only at the extreme corner of the 1dp rounding intervals (not a hard falsification)")

# ----------------------------------------------------------------------------
# Section 5 — IEEE-754 binary16 bit-slip (depth2/puli_mlx.py recode + kernels).
# Pure integer bit manipulation; values as exact Fractions.
# ----------------------------------------------------------------------------
emit("== S5 FP16 bit-slip (mask 0xC000 / 0xC000C000) ==")

def fp16_decode(h):
    """Exact decode of a 16-bit pattern. Returns (value|None, kind, neg_zero)."""
    sign = (h >> 15) & 1
    e = (h >> 10) & 0x1F
    m = h & 0x3FF
    if e == 0:
        if m == 0:
            return (F(0), "zero", sign == 1)
        v = F(m, 1024) * F(1, 2 ** 14)
        return (v * (-1 if sign else 1), "subnormal", False)
    if e == 0x1F:
        return (None, "inf" if m == 0 else "nan", False)
    v = F(1024 + m, 1024) * F(2) ** (e - 15)
    return (v * (-1 if sign else 1), "normal", False)

check(0xC000C000 == (0xC000 | (0xC000 << 16)),
      "32-bit mask 0xC000C000 = two independent halfword masks 0xC000")
check(0xC000 & 0x3FF == 0, "mask clears all mantissa bits (bits 9..0)")

# all 4 two-bit patterns placed at sign+top-exponent (bits 15,14)
pat_vals = {}
for b in range(4):
    h = b << 14
    v, kind, nz = fp16_decode(h)
    pat_vals[b] = (h, v, kind, nz)
    e = (h >> 10) & 0x1F
    check(e in (0, 16) and (h & 0x3FF) == 0,
          "pattern %02d -> halfword 0x%04X: exponent field in {0,16}, mantissa 0" % (b, h))
check(pat_vals[0][1] == 0 and not pat_vals[0][3], "pattern 00 -> 0x0000 = +0.0 (positive zero)")
check(pat_vals[1][1] == 2 and pat_vals[1][2] == "normal", "pattern 01 -> 0x4000 = +2.0 exactly")
check(pat_vals[2][1] == 0 and pat_vals[2][3], "pattern 10 -> 0x8000 = -0.0 (NEGATIVE zero quirk)")
check(pat_vals[3][1] == -2 and pat_vals[3][2] == "normal", "pattern 11 -> 0xC000 = -2.0 exactly")
check(all(pat_vals[b][2] in ("zero", "normal") for b in range(4)),
      "NO NaN/Inf reachable: mask confines values to {+0.0, -0.0, +2.0, -2.0}")

# recode map from puli_mlx.py: code c (base-3 digit = trit+1) -> 2-bit pattern
def recode_bits(c):
    if c == 0:
        return 3
    if c == 2:
        return 1
    return 0

emit("INFO  recode table over ALL 4 input codes (code = base-3 digit, trit = code-1):")
for c in range(4):
    b = recode_bits(c)
    h, v, kind, nz = pat_vals[b]
    half = v * F(1, 2)
    emit("INFO    code %d%d -> pattern %d%d -> 0x%04X -> %s %s -> x1/2 = %s"
         % ((c >> 1) & 1, c & 1, (b >> 1) & 1, b & 1, h,
            dec(v, 1) if v is not None else "NaN/Inf",
            ("(-0.0)" if nz else kind), dec(half, 1)))
check(recode_bits(0) == 3 and pat_vals[3][1] * F(1, 2) == -1, "code 00 (trit -1) -> -2.0 -> x1/2 = -1 exactly")
check(recode_bits(1) == 0 and pat_vals[0][1] * F(1, 2) == 0, "code 01 (trit 0) -> +0.0 -> x1/2 = 0 exactly")
check(recode_bits(2) == 1 and pat_vals[1][1] * F(1, 2) == 1, "code 10 (trit +1) -> +2.0 -> x1/2 = +1 exactly")
check(recode_bits(3) == 0 and pat_vals[0][1] == 0,
      "QUIRK: invalid code 11 aliases to pattern 00 = +0.0 (silent zero, same as trit 0)")
check(pat_vals[3][1] == -2 and pat_vals[1][1] == 2,
      "QUIRK: raw masked magnitude is 2.0 not 1.0 — the kernel's x0.5 factor is load-bearing")

# full kernel routing simulation: Tern.__init__ word build + recode + MULTIPLY extracts
codes = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0]   # code per weight j=0..15
word_in = sum(c << (2 * j) for j, c in enumerate(codes))   # digit j at bits [2j,2j+1]


def recode_word(w):
    out = 0
    for j in range(16):
        c = (w >> (2 * j)) & 3
        bits = 3 if c == 0 else (1 if c == 2 else 0)
        k = j % 8
        out |= bits << ((30 if j >= 8 else 14) - 2 * k)
    return out


w = recode_word(word_in)
ok = True
for k in range(8):
    lo = (w << (2 * k)) & 0xC000
    hi = ((w << (2 * k)) >> 16) & 0xC000
    v_lo, _, _ = fp16_decode(lo)
    v_hi, _, _ = fp16_decode(hi)
    if v_lo != F(2 * (codes[k] - 1)) or v_hi != F(2 * (codes[k + 8] - 1)):
        ok = False
check(ok, "kernel routing exact: after shift 2k, low halfword = weight k, high halfword = weight k+8")

# half4 slot interleaving of the four uint2 pairs in MULTIPLY
ok = True
for (s1, s2), expect in [((0, 2), [0, 8, 1, 9]), ((4, 6), [2, 10, 3, 11]),
                         ((8, 10), [4, 12, 5, 13]), ((12, 14), [6, 14, 7, 15])]:
    slots = [(w << s1) & 0xC000, ((w << s1) >> 16) & 0xC000,
             (w << s2) & 0xC000, ((w << s2) >> 16) & 0xC000]
    for slot, wj in zip(slots, expect):
        v, _, _ = fp16_decode(slot)
        if v != F(2 * (codes[wj] - 1)):
            ok = False
check(ok, "half4 interleaving exact: uint2 pairs yield slots [k, k+8, k+1, k+9] etc. (activation reorder must match)")
check(F(32, 16) == 2, "runtime recode word = 32 bits per 16 weights = exactly 2 b/w ('2 bits in memory')")

# ----------------------------------------------------------------------------
# Section 6 — exact fp16/fp32 round-to-nearest of the LUT constants.
# ----------------------------------------------------------------------------
emit("== S6 LUT constant rounding (exact rational, ties-to-even) ==")


def round_half_even(fr):
    n, d = fr.numerator, fr.denominator
    q, r = divmod(n, d)
    if 2 * r > d or (2 * r == d and q % 2 == 1):
        q += 1
    return q


def fp_round(x, mbits, emax, emin, sub_shift):
    """Round positive Fraction x to binary with mbits mantissa bits.
    Returns (kind, e, m); value = (2^mbits+m)/2^mbits * 2^(e-bias) etc."""
    bias = emax
    e = 0
    while F(2) ** (e + 1) <= x:
        e += 1
    while F(2) ** e > x:
        e -= 1
    if e > emax:
        return ("inf", None, None)
    if e >= emin:
        m = round_half_even((x / F(2) ** e - 1) * (2 ** mbits))
        if m == 2 ** mbits:
            e += 1
            m = 0
            if e > emax:
                return ("inf", None, None)
        return ("normal", e, m)
    m = round_half_even(x * (2 ** sub_shift))
    if m == 0:
        return ("zero", 0, 0)
    if m >= 2 ** mbits:
        return ("normal", emin, 0)
    return ("subnormal", emin, m)


def fp_value(kind_e_m, mbits, bias):
    kind, e, m = kind_e_m
    if kind == "normal":
        return F(2 ** mbits + m, 2 ** mbits) * F(2) ** e
    if kind == "subnormal":
        return F(m, 2 ** (bias - 1 + mbits))
    return F(0)


FP16 = (10, 15, -14, 24)   # mbits, emax(bias), emin, subnormal shift (2^-24)
FP32 = (23, 127, -126, 149)
emit("INFO  LUT constant -> fp16 nearest (Metal half literals) vs fp32 nearest (Triton):")
lut_fp16, lut_fp32 = [], []
for c in LUT:
    k16 = fp_round(c, *FP16)
    k32 = fp_round(c, *FP32)
    v16 = fp_value(k16, 10, 15)
    v32 = fp_value(k32, 23, 127)
    lut_fp16.append(v16)
    lut_fp32.append(v32)
    emit("INFO    %s -> fp16 %s (%s) | fp32 %s" % (c, v16, dec(v16, 10), dec(v32, 10)))
check(lut_fp16 == [F(635, 1024), F(1761, 2048), F(1147, 1024), F(379, 256)],
      "fp16 LUT = {635/1024, 1761/2048, 1147/1024, 379/256} exactly")
check(all(a != b for a, b in zip(lut_fp16, LUT)),
      "QUIRK: Metal fp16 LUT != nominal decimals (nonzero rounding on all 4 constants)")
check(all(a != b for a, b in zip(lut_fp32, LUT)),
      "QUIRK: Triton fp32 LUT != nominal decimals either")
check(all(a != b for a, b in zip(lut_fp16, lut_fp32)),
      "QUIRK: Metal fp16 LUT != Triton fp32 LUT -> packed paths are NOT bit-identical")
rel = [(v - c) / c for v, c in zip(lut_fp16, LUT)]
emit("INFO  fp16 relative errors: %s" % ", ".join(dec(r, 8) for r in rel))

# ----------------------------------------------------------------------------
# Section 7 — entropy bound (integer bigint inequalities only; log2(3) is
# irrational, so it is bounded by exact rationals).
# ----------------------------------------------------------------------------
emit("== S7 entropy bound ==")
best_lo, best_k = F(0), 0
for k in range(1, 257):
    t3 = 3 ** k
    m = (k * 1585) // 1000          # integer starting estimate of floor(k*log2(3))
    while 2 ** (m + 1) <= t3:
        m += 1
    while 2 ** m > t3:
        m -= 1
    lo = F(m * 5, k * 8)            # efficiency = log2(3)/(8/5) > (m/k)*(5/8)
    if lo > best_lo:
        best_lo, best_k = lo, k
check(best_lo > F(99, 100),
      "packing efficiency log2(3)/(8/5) > %s = %s (k=%d) -> published '95%% of bound' is"
      % (best_lo, dec(best_lo, 6), best_k))
emit("INFO  arithmetically WRONG: true efficiency in (%s, 1), i.e. > 99%% (waste < 1%%)"
     % dec(best_lo, 6))
check(F(8, 5) > F(3, 2), "trit cost 8/5 = 1.6 b/w exceeds log2(3) ~ 1.585 (bound respected)")

# ----------------------------------------------------------------------------
# Section 8 — runtime memory consistency (Metal path casts .r/.d to fp32,
# block scales to fp16, gains stay packed).
# ----------------------------------------------------------------------------
emit("== S8 runtime memory consistency ==")
rt_bits = tern_params * 2 + tern_params // 16 * 2 + tern_params // 128 * 16
check(F(rt_bits, tern_params) == F(9, 4),
      "runtime ternary residency = 2 (recode) + 1/8 (gains) + 1/8 (fp16 scales) = 9/4 b/w exactly")
rt_bytes = rt_bits // 8 + rows_total * 4 + cols_total * 4
emit("INFO  runtime ternary bytes = %d (%.4f GB) + KV/activations -> 9.6 GB peak claim plausible"
     % (rt_bytes, 0) if False else
     "INFO  runtime ternary bytes = %d = %s GB (+KV/activations) -> 9.6 GB peak claim plausible"
     % (rt_bytes, dec(F(rt_bytes, 10 ** 9), 4)))

# ----------------------------------------------------------------------------
emit("")
emit("CHECKS_PASSED %d" % NCHECKS[0])
emit("VERDICT bit-budget internally consistent under (r,d,s4,s3)=(2,2,2,2) bytes;")
emit("VERDICT pack.json residual +200176 B open (container headers suspected, unverified);")
emit("VERDICT fp16 bit-slip exact over all 4 codes; quirks: code-3 alias, -0.0, x2 magnitude,")
emit("VERDICT fp16-vs-fp32 LUT divergence; no NaN/Inf reachable.")
body = "\n".join(REPORT) + "\n"
emit("STDOUT_BODY_SHA256 " + hashlib.sha256(body.encode("utf-8")).hexdigest())
print("\n".join(REPORT))
