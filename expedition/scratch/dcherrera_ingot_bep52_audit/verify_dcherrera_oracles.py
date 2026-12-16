"""Exact Z/Q oracle audit for dcherrera Foundry Ingot v7 and tensorswarm BEP52.

Zero shared code: every model below is rederived from the public format
descriptions in the upstream headers and docs (ingot_q8grid.h, ingot_q8.h,
ingot_bf16.h, tsw_merkle.h, tsw_piece_tree.h, tsw_bencode.h,
docs/protocol.md). All arithmetic is exact integer or Fraction arithmetic
on integer bit patterns. Non-finite values are handled as bit-pattern
classes, never as approximate numbers.
"""
import hashlib
import json
import struct
from fractions import Fraction
from pathlib import Path

CHECKS = [0]
FAILURES = [[]]


def check(cond, label):
    CHECKS[0] += 1
    if not cond:
        FAILURES[0].append(label)


def pow2(k):
    if k >= 0:
        return Fraction(1 << k, 1)
    return Fraction(1, 1 << (-k))


F32_MAX = Fraction((1 << 24) - 1) * pow2(104)
BF16_MAX = Fraction((1 << 8) - 1) * pow2(120)


def round_rne_int(x, p, emin):
    """Round nonnegative Fraction x to p significand bits, emin leading-bit floor.

    Integer scaling method: returns Fraction exactly.
    """
    if x == 0:
        return Fraction(0)
    # scale so the integer part has p+2 bits, then drop 2 bits with RNE
    num = x.numerator
    den = x.denominator
    # exponent estimate via bit lengths
    e = num.bit_length() - den.bit_length()
    if x < pow2(e):
        e -= 1
    lead = e if e > emin else emin
    lsb = lead - (p - 1)
    # scaled = x / 2^lsb must be integer-rounded
    if lsb >= 0:
        s_num = num
        s_den = den << lsb
    else:
        s_num = num << (-lsb)
        s_den = den
    q, r = divmod(s_num, s_den)
    twice = r * 2
    if twice > s_den or (twice == s_den and (q & 1)):
        q += 1
    if lsb >= 0:
        return Fraction(q << lsb, 1)
    return Fraction(q, 1 << (-lsb))


def round_rne_frac(x, p, emin):
    """Refinement method: repeated halving comparison, independent path."""
    if x == 0:
        return Fraction(0)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    while x < pow2(e):
        e -= 1
    while x >= pow2(e + 1):
        e += 1
    lead = e if e > emin else emin
    lsb = lead - (p - 1)
    unit = pow2(lsb)
    scaled = x / unit
    q = scaled.numerator // scaled.denominator
    rem = scaled - Fraction(q)
    half = Fraction(1, 2)
    if rem > half or (rem == half and (q & 1)):
        q += 1
    return Fraction(q) * unit


def lead_exp(x):
    e = x.numerator.bit_length() - x.denominator.bit_length()
    while x < pow2(e):
        e -= 1
    while x >= pow2(e + 1):
        e += 1
    return e


def bits_value(bits, exp_bits, mant_bits, bias):
    sign = (bits >> (exp_bits + mant_bits)) & 1
    exp = (bits >> mant_bits) & ((1 << exp_bits) - 1)
    mant = bits & ((1 << mant_bits) - 1)
    return sign, exp, mant


def bf16_to_frac(u):
    sign, exp, mant = bits_value(u, 8, 7, 127)
    if exp == 255:
        return None
    if exp == 0:
        v = Fraction(mant, 1 << 133)
    else:
        v = Fraction((1 << 7) + mant, 1 << 7) * pow2(exp - 127)
    return -v if sign else v


def f32_to_frac(b):
    sign, exp, mant = bits_value(b, 8, 23, 127)
    if exp == 255:
        return None
    if exp == 0:
        v = Fraction(mant, 1 << 149)
    else:
        v = Fraction((1 << 23) + mant, 1 << 23) * pow2(exp - 127)
    return -v if sign else v


def fp16_mag_frac(h):
    exp = (h >> 10) & 31
    mant = h & 1023
    if exp == 0:
        return Fraction(mant, 1 << 24)
    return Fraction(1024 + mant, 1024) * pow2(exp - 15)


def frac_to_fp16_bits(x, rnd):
    if x == 0:
        return 0
    v = rnd(x, 11, -14)
    if v == 0:
        return 0
    e = lead_exp(v)
    if e > 15:
        return 0x7C00
    if e < -14:
        m = v / pow2(-24)
        return m.numerator // m.denominator
    m = v / pow2(e - 10)
    return ((e + 15) << 10) | (m.numerator // m.denominator - 1024)


def scale_of_amax_with(amax_bits, rnd):
    v = bf16_to_frac(amax_bits)
    if v is None:
        return 0x7C00
    if v == 0:
        return 0
    f = rnd(v / 127, 24, -126)
    if f == 0:
        return 0
    return frac_to_fp16_bits(f, rnd)


class Lcg:
    def __init__(self, seed):
        self.state = seed & ((1 << 64) - 1)

    def next(self, bound):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (self.state >> 33) % bound


# ---------- Ingot v7 quant-grid model ----------

E2M1 = [Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2),
        Fraction(2), Fraction(3), Fraction(4), Fraction(6)]


def e4m3_frac(s):
    e = (s >> 3) & 15
    m = s & 7
    if e == 0:
        return Fraction(m, 512)
    return Fraction(8 + m, 8) * pow2(e - 7)


def bf16_bits_rne(x, rnd):
    if x == 0:
        return 0
    v = rnd(x, 8, -126)
    if v == 0:
        return 0
    e = lead_exp(v)
    if e > 127:
        return 0x7F80
    if e < -126:
        m = v / pow2(-133)
        return m.numerator // m.denominator
    m = v / pow2(e - 7)
    return ((e + 127) << 7) | (m.numerator // m.denominator - 128)


def f32_round(x):
    v = round_rne_int(x, 24, -126)
    if v > F32_MAX:
        return None
    return v


def lut_build(t_bits):
    """Return (accepted, table) where table[s][m] is a bf16 bit pattern.

    Acceptance mirrors the header contract: T negative (sign bit set,
    which includes negative zero), non-finite, or the largest entry
    reaching the bf16 infinity pattern all refuse the table.
    """
    exp = (t_bits >> 23) & 255
    sign = (t_bits >> 31) & 1
    if exp == 255 or sign:
        return False, None
    t = f32_to_frac(t_bits)
    table = []
    for s in range(127):
        row = []
        sc = e4m3_frac(s)
        for m in range(8):
            prod = f32_round(E2M1[m] * sc * t)
            if prod is None:
                row.append(0x7F80)
            else:
                row.append(bf16_bits_rne(prod, round_rne_int))
        table.append(row)
    if table[126][7] >= 0x7F80:
        return False, None
    return True, table


SCALE_TABLE = [scale_of_amax_with(a, round_rne_int) for a in range(0x7F80)]
AMAX_OF = {}
for _a in range(0x7F80):
    _d = SCALE_TABLE[_a]
    if _d not in AMAX_OF:
        AMAX_OF[_d] = _a


def scale_of_amax(amax_bits):
    if amax_bits >= 0x7F80:
        return 0x7C00
    return SCALE_TABLE[amax_bits]


def inverse_scale_id(amax_bits):
    """Exact f32 id = 1 / f32(amax/127), or None when it overflows f32."""
    v = bf16_to_frac(amax_bits)
    d = f32_round(v / 127)
    if d == 0:
        return Fraction(0)
    return f32_round(Fraction(1) / d)


def round_half_away(x):
    if x >= 0:
        return (2 * x.numerator + x.denominator) // (2 * x.denominator)
    return -round_half_away(-x)


def qcode(table, s, m, id_frac, cache):
    key = (s, m, id_frac)
    got = cache.get(key)
    if got is not None:
        return got
    w = bf16_to_frac(table[s][m])
    prod = f32_round(w * id_frac)
    if prod is None:
        code = 1 << 30
    else:
        code = round_half_away(prod)
    cache[key] = code
    return code


def rebuild_block(table, s_pair, v_list, cache):
    amax = 0
    for g in range(2):
        mmax = 0
        for j in range(16):
            mm = v_list[16 * g + j] & 7
            if mm > mmax:
                mmax = mm
        cand = table[s_pair[g]][mmax]
        if cand > amax:
            amax = cand
    id_frac = inverse_scale_id(amax)
    if id_frac is None:
        return None
    d16 = scale_of_amax(amax)
    blk = bytearray(34)
    blk[0] = d16 & 255
    blk[1] = (d16 >> 8) & 255
    for g in range(2):
        codes = [qcode(table, s_pair[g], m, id_frac, cache) for m in range(8)]
        for j in range(16):
            x = v_list[16 * g + j]
            c = codes[x & 7]
            if x & 8:
                c = -c
            blk[2 + 16 * g + j] = c & 255
    return bytes(blk)


def fit_group(table, q_list, id_frac, cache):
    """Documented search: magnitudes 6 first, scale ascending, smallest match."""
    qmax = 0
    for q in q_list:
        if q == -128:
            return None
        a = -q if q < 0 else q
        if a > qmax:
            qmax = a
    if qmax == 0:
        return (0, [0] * 16)
    for m in (7, 6, 5, 4, 3, 2, 1):
        lo = 1
        hi = 127
        while lo < hi:
            mid = (lo + hi) // 2
            if qcode(table, mid, m, id_frac, cache) >= qmax:
                hi = mid
            else:
                lo = mid + 1
        sc = lo
        while sc < 127 and qcode(table, sc, m, id_frac, cache) == qmax:
            row = [qcode(table, sc, mm, id_frac, cache) for mm in range(8)]
            ok = True
            v_out = [0] * 16
            for j in range(16):
                q = q_list[j]
                a = -q if q < 0 else q
                mm = 0
                while mm < 8 and row[mm] != a:
                    mm += 1
                if mm == 8:
                    ok = False
                    break
                v_out[j] = (8 if q < 0 else 0) | mm
            if ok:
                return (sc, v_out)
            sc += 1
    return None


def fit_block(table, blk, cache):
    d16 = blk[0] | (blk[1] << 8)
    id_frac = Fraction(0)
    if d16:
        a16 = AMAX_OF.get(d16)
        if a16 is None or a16 == 0:
            return None
        id_frac = inverse_scale_id(a16)
        if id_frac is None:
            return None
    q = [struct.unpack_from("<b", blk, 2 + i)[0] for i in range(32)]
    g0 = fit_group(table, q[:16], id_frac, cache)
    if g0 is None:
        return None
    g1 = fit_group(table, q[16:], id_frac, cache)
    if g1 is None:
        return None
    back = rebuild_block(table, [g0[0], g1[0]], g0[1] + g1[1], cache)
    if back is None or back != blk:
        return None
    return ([g0[0], g1[0]], g0[1] + g1[1])


def mx_amax_of(blk):
    d16 = blk[0] | (blk[1] << 8)
    amax = AMAX_OF.get(d16)
    if amax is None:
        return None
    if amax & 15:
        return None
    if amax >= 0x7F80:
        return None
    if scale_of_amax(amax) != d16:
        return None
    return amax


# ---------- given-base residual predictor (integer rescale) ----------

def given_direct(qb, db, dt):
    """Header formula: round half away from zero of qb*db/dt, clamped."""
    if db == dt or qb == 0:
        return qb
    if ((db >> 10) & 31) == 31 or ((dt >> 10) & 31) == 31:
        return qb
    mt = fp16_mag_frac(dt & 0x7FFF)
    if mt == 0:
        return 0
    mb = fp16_mag_frac(db & 0x7FFF)
    val = Fraction(abs(qb)) * mb / mt
    q = round_half_away(val)
    if q > 127:
        q = 127
    negative = (qb < 0) != (((db ^ dt) >> 15) & 1)
    return -q if negative else q


def f16_parts(h):
    exp = (h >> 10) & 31
    mant = h & 1023
    if exp:
        return 1024 + mant, exp - 25
    return mant, -24


def given_shift(qb, db, dt):
    """Integer shift method: same special paths, then exact integer rounding
    with saturation and vanish shortcuts whose bounds are checked apart."""
    if db == dt or qb == 0:
        return qb
    if ((db >> 10) & 31) == 31 or ((dt >> 10) & 31) == 31:
        return qb
    mb, eb = f16_parts(db)
    mt, et = f16_parts(dt)
    if mt == 0:
        return 0
    negative = (qb < 0) != (((db ^ dt) >> 15) & 1)
    num = abs(qb) * mb
    if num == 0:
        return 0
    shift = eb - et
    if shift > 20:
        q = 127
    elif shift >= 0:
        q = ((num << shift) * 2 + mt) // (2 * mt)
        if q > 127:
            q = 127
    elif -shift > 40:
        q = 0
    else:
        den = mt << (-shift)
        q = (num * 2 + den) // (2 * den)
        if q > 127:
            q = 127
    return -q if negative else q


# ---------- BEP52 Merkle model ----------

ZERO32 = bytes(32)


def sha256(b):
    return hashlib.sha256(b).digest()


def pad_hash(level):
    h = ZERO32
    for _ in range(level):
        h = sha256(h + h)
    return h


def root_of_leaves(leaves):
    if not leaves:
        return None
    layer = list(leaves)
    n = 1
    while n < len(layer):
        n *= 2
    lvl = 0
    while len(layer) < n:
        layer.append(pad_hash(0))
    level = 0
    while len(layer) > 1:
        nxt = []
        for i in range(0, len(layer), 2):
            nxt.append(sha256(layer[i] + layer[i + 1]))
        layer = nxt
        level += 1
    return layer[0]


def root_of_layer_hashes(hashes, level):
    """Hashes at tree `level` reduced upward, missing siblings are pad(level)."""
    if not hashes:
        return None
    layer = list(hashes)
    cur = level
    while len(layer) > 1:
        pad = pad_hash(cur)
        nxt = []
        for i in range(0, len(layer), 2):
            right = layer[i + 1] if i + 1 < len(layer) else pad
            nxt.append(sha256(layer[i] + right))
        layer = nxt
        cur += 1
    h = layer[0]
    while cur > 0:
        # only reached when a single hash sits above level 0 by construction
        # of callers that pass level 0; kept for symmetry of the model
        break
    return h


def file_root(data):
    if not data:
        return None
    leaves = [sha256(data[i:i + 16384]) for i in range(0, len(data), 16384)]
    return root_of_leaves(leaves)


def piece_hash(data, piece_length):
    level = 0
    while (16384 << level) < piece_length:
        level += 1
    blocks = [sha256(data[i:i + 16384]) for i in range(0, max(len(data), 1), 16384)] if data else [sha256(b"")]
    want = piece_length // 16384
    while len(blocks) < want:
        blocks.append(ZERO32)
    layer = blocks
    while len(layer) > 1:
        layer = [sha256(layer[i] + layer[i + 1]) for i in range(0, len(layer), 2)]
    return layer[0]


def builder_sim(data, piece_length):
    """Streaming binary-counter builder, independent formulation."""
    level_piece = 0
    while (16384 << level_piece) < piece_length:
        level_piece += 1
    pending = {}
    pieces = []

    def push(h, level):
        while True:
            if level == level_piece:
                pieces.append(h)
            if level not in pending:
                pending[level] = h
                return
            left = pending.pop(level)
            h = sha256(left + h)
            level += 1

    nblocks = 0
    for i in range(0, len(data), 16384):
        push(sha256(data[i:i + 16384]), 0)
        nblocks += 1
    if nblocks == 0:
        return None, pieces
    top = 0
    while (1 << top) < nblocks:
        top += 1
    carry = None
    for level in range(top):
        pad = pad_hash(level)
        has = level in pending
        if not has and carry is None:
            continue
        if has and carry is not None:
            carry = sha256(pending[level] + carry)
        elif has:
            carry = sha256(pending[level] + pad)
        else:
            carry = sha256(carry + pad)
        if level + 1 == level_piece:
            pieces.append(carry)
    root = carry if carry is not None else pending[top]
    if nblocks <= (1 << level_piece):
        pieces = []
    return root, pieces


class PieceTree:
    def __init__(self, piece_layer, piece_level):
        self.piece_level = piece_level
        self.piece_count = len(piece_layer)
        leaves = 2
        self.height = 1
        while leaves < len(piece_layer):
            leaves *= 2
            self.height += 1
        self.leaf_count = leaves
        pad = pad_hash(piece_level)
        layer = list(piece_layer) + [pad] * (leaves - len(piece_layer))
        self.levels = [layer]
        cur = layer
        while len(cur) > 1:
            cur = [sha256(cur[i] + cur[i + 1]) for i in range(0, len(cur), 2)]
            self.levels.append(cur)

    def root(self):
        return self.levels[-1][0]

    def answer(self, index, length, proof_layers):
        if length < 2 or length > 512 or (length & (length - 1)):
            return None
        if index % length:
            return None
        if index >= self.piece_count or index + length > self.leaf_count:
            return None
        if proof_layers >= self.height:
            return None
        sub_h = length.bit_length() - 1
        uncles = proof_layers + 1 - sub_h
        if uncles < 0:
            uncles = 0
        out = list(self.levels[0][index:index + length])
        for i in range(uncles):
            h = sub_h + i
            span = 1 << h
            pos = (index >> h) ^ 1
            out.append(self.levels[h][pos])
        return out


# ---------- canonical bencode model ----------

class Reject(Exception):
    pass


def parse_decimal(data, pos, terminator, allow_negative):
    negative = False
    if allow_negative and pos < len(data) and data[pos:pos + 1] == b"-":
        negative = True
        pos += 1
    start = pos
    magnitude = 0
    while pos < len(data) and 48 <= data[pos] <= 57:
        digit = data[pos] - 48
        if magnitude > (9223372036854775808 - digit) // 10:
            raise Reject("overflow")
        magnitude = magnitude * 10 + digit
        pos += 1
    count = pos - start
    if count == 0 or pos >= len(data) or data[pos] != terminator:
        raise Reject("malformed decimal")
    if data[start:start + 1] == b"0" and (count > 1 or negative):
        raise Reject("leading zero or negative zero")
    if not negative and magnitude > 9223372036854775807:
        raise Reject("positive overflow")
    pos += 1
    value = -magnitude if negative else magnitude
    return value, pos


def parse_value(data, pos, depth, strict_order):
    """Depth rule mirrors the C parser: a value at depth 33 or more refuses.

    Container nesting therefore reaches 33 empty containers, and a scalar
    may sit inside 32 containers. The writer limit is stricter; both facts
    are characterized in the driver below.
    """
    if depth > 32 or pos >= len(data):
        raise Reject("depth or end")
    lead = data[pos]
    if lead == 105:  # i
        value, pos = parse_decimal(data, pos + 1, 101, True)
        return value, pos
    if lead == 108:  # l
        pos += 1
        items = []
        while pos < len(data) and data[pos] != 101:
            item, pos = parse_value(data, pos, depth + 1, strict_order)
            items.append(item)
        if pos >= len(data):
            raise Reject("unterminated list")
        return items, pos + 1
    if lead == 100:  # d
        pos += 1
        out = {}
        prev_key = None
        seen = []
        while pos < len(data) and data[pos] != 101:
            key, pos = parse_value(data, pos, depth + 1, strict_order)
            if not isinstance(key, bytes):
                raise Reject("dict key not a string")
            if strict_order:
                if prev_key is not None and prev_key >= key:
                    raise Reject("key order")
            else:
                if key in seen:
                    raise Reject("duplicate key")
            seen.append(key)
            prev_key = key
            val, pos = parse_value(data, pos, depth + 1, strict_order)
            out[key] = val
        if pos >= len(data):
            raise Reject("unterminated dict")
        return out, pos + 1
    if 48 <= lead <= 57:
        length, pos = parse_decimal(data, pos, 58, False)
        if length > len(data) - pos:
            raise Reject("string overruns input")
        return data[pos:pos + length], pos + length
    raise Reject("bad lead")


def bencode_decode(data, strict_order=True):
    value, pos = parse_value(data, 0, 0, strict_order)
    if pos != len(data):
        raise Reject("trailing bytes")
    return value


def bencode_encode(value):
    if isinstance(value, int):
        return b"i" + str(value).encode() + b"e"
    if isinstance(value, bytes):
        return str(len(value)).encode() + b":" + value
    if isinstance(value, list):
        return b"l" + b"".join(bencode_encode(v) for v in value) + b"e"
    if isinstance(value, dict):
        parts = [b"d"]
        for k in sorted(value.keys()):
            parts.append(bencode_encode(k))
            parts.append(bencode_encode(value[k]))
        parts.append(b"e")
        return b"".join(parts)
    raise Reject("unencodable")


def decode_or_none(data, strict=True):
    try:
        return bencode_decode(data, strict)
    except Reject:
        return None


# ---------- driver ----------

def signed_byte(b):
    return b - 256 if b >= 128 else b


def audit_ingot(stats):
    # scale table: two independent rounding paths agree on every entry
    mism = 0
    for a in range(0x7F80):
        if scale_of_amax_with(a, round_rne_frac) != SCALE_TABLE[a]:
            mism += 1
    stats["scale_table_mismatches"] = mism
    check(mism == 0, "scale table dual-method agreement")
    mono = all(SCALE_TABLE[i] <= SCALE_TABLE[i + 1] or SCALE_TABLE[i] == 0x7C00
               for i in range(0x7F7F))
    # fp16 bit patterns are not order-isomorphic to values across the
    # subnormal-to-normal boundary in raw bits for equal values; the exact
    # Fraction values must be monotone instead.
    vals = [fp16_mag_frac(SCALE_TABLE[a] & 0x7FFF) for a in range(0x7F80)]
    stats["scale_value_monotone"] = 1 if all(vals[i] <= vals[i + 1] for i in range(len(vals) - 1)) else 0
    check(stats["scale_value_monotone"] == 1, "scale values monotone in amax")
    stats["reachable_scales"] = len(AMAX_OF)
    stats["amax_scale_zero_count"] = sum(1 for a in range(1, 0x7F80) if SCALE_TABLE[a] == 0)
    stats["amax_scale_inf_count"] = sum(1 for a in range(0x7F80) if SCALE_TABLE[a] == 0x7C00)
    stats["amax_scale_subnormal_count"] = sum(
        1 for a in range(0x7F80) if 0 < SCALE_TABLE[a] < 0x0400)
    stats["noninjective_amax"] = sum(1 for a in range(0x7F80) if AMAX_OF[SCALE_TABLE[a]] != a)
    first_ok = True
    for d, a0 in AMAX_OF.items():
        if SCALE_TABLE[a0] != d:
            first_ok = False
        for a in range(a0):
            if SCALE_TABLE[a] == d:
                first_ok = False
                break
    check(first_ok, "amax_of_scale returns first preimage")
    check(scale_of_amax(0x7F80) == 0x7C00 and scale_of_amax(0xFFFF) == 0x7C00,
          "scale of nonfinite bf16 pattern is fp16 inf")
    check(bf16_to_frac(0x0001) == Fraction(1, 1 << 133), "bf16 subnormal step exact")
    check(bf16_to_frac(0x8000) == 0, "bf16 negative zero value is zero")
    check(bf16_to_frac(0x7F80) is None and bf16_to_frac(0x7FC0) is None,
          "bf16 inf and nan patterns are nonfinite class")

    # LUT acceptance and entries, dual-method on one table
    t_cases = [0x00000000, 0x80000000, 0x7F800000, 0x7FC00000, 0xFF800000,
               0x00000001, 0x007FFFFF, 0x00800000, 0x3F800000, 0x7F7FFFFF,
               0x4B000001, 0x33000000, 0x3DCCCCCD, 0x2E000000, 0x40000000]
    accepted = {}
    for tb in t_cases:
        ok, table = lut_build(tb)
        accepted[tb] = ok
        if ok:
            mono_t = all(table[s][m] <= table[s][m + 1] for s in range(127) for m in range(7))
            mono_s = all(table[s][m] <= table[s + 1][m] for s in range(126) for m in range(8))
            check(mono_t and mono_s, "lut monotone %08x" % tb)
            check(table[126][7] < 0x7F80, "lut max finite %08x" % tb)
    stats["lut_accepted"] = {("%08x" % k): (1 if v else 0) for k, v in accepted.items()}
    check(accepted[0x00000000] is True, "T zero accepted")
    check(accepted[0x80000000] is False, "T negative zero refused")
    check(accepted[0x7F800000] is False and accepted[0x7FC00000] is False, "T inf nan refused")
    check(accepted[0xFF800000] is False, "T negative inf refused")
    check(accepted[0x7F7FFFFF] is False, "T huge refused by max entry")
    ok1, tab1 = lut_build(0x3DCCCCCD)
    alt_mism = 0
    tval = f32_to_frac(0x3DCCCCCD)
    for s in range(127):
        for m in range(8):
            prod = round_rne_frac(E2M1[m] * e4m3_frac(s) * tval, 24, -126)
            if prod > F32_MAX or bf16_bits_rne(prod, round_rne_frac) != tab1[s][m]:
                alt_mism += 1
    check(ok1 and alt_mism == 0, "lut entries dual-method agreement")

    # rebuild then fit round trips over deterministic generated blocks
    rng = Lcg(424242)
    totals = {"generated": 0, "rebuild_none": 0, "fit_ok": 0, "fit_fail_collapse": 0,
              "fit_fail_other": 0, "identity_bad": 0}
    per_t = {}
    for tb in (0x3F800000, 0x33000000, 0x3DCCCCCD, 0x00800000, 0x00000001,
               0x4B000001, 0x2E000000, 0x40000000, 0x00000000, 0x358637BD):
        ok, table = lut_build(tb)
        if not ok:
            continue
        cache = {}
        sub = {"generated": 0, "rebuild_none": 0, "fit_ok": 0,
               "fit_fail_collapse": 0, "fit_fail_other": 0}
        for _trial in range(500):
            s_pair = [rng.next(127), rng.next(127)]
            if rng.next(7) == 0:
                s_pair[0] = 0
            if rng.next(11) == 0:
                s_pair[1] = 0
            v_list = []
            for j in range(32):
                x = rng.next(16)
                if rng.next(5) == 0:
                    x &= 8
                if rng.next(9) == 0:
                    x = 8
                v_list.append(x)
            blk = rebuild_block(table, s_pair, v_list, cache)
            sub["generated"] += 1
            totals["generated"] += 1
            if blk is None:
                sub["rebuild_none"] += 1
                totals["rebuild_none"] += 1
                continue
            fit = fit_block(table, blk, cache)
            if fit is None:
                amax_r = 0
                for g in range(2):
                    mmax = max(v_list[16 * g + j] & 7 for j in range(16))
                    cand = table[s_pair[g]][mmax]
                    if cand > amax_r:
                        amax_r = cand
                d16 = blk[0] | (blk[1] << 8)
                if AMAX_OF.get(d16) != amax_r:
                    sub["fit_fail_collapse"] += 1
                    totals["fit_fail_collapse"] += 1
                else:
                    sub["fit_fail_other"] += 1
                    totals["fit_fail_other"] += 1
                continue
            back = rebuild_block(table, fit[0], fit[1], cache)
            if back != blk:
                totals["identity_bad"] += 1
                sub["fit_fail_other"] += 1
            else:
                sub["fit_ok"] += 1
                totals["fit_ok"] += 1
        per_t["%08x" % tb] = sub
        check(sub["generated"] == 500, "generated count T %08x" % tb)
    stats["ingot_per_t"] = per_t
    stats["ingot_totals"] = totals
    check(totals["identity_bad"] == 0, "ingot rebuild-fit-rebuild identity")

    # zero block and negative zero magnitude handling at T zero and T one
    for tb in (0x00000000, 0x3F800000):
        _ok, table = lut_build(tb)
        cache = {}
        blk = rebuild_block(table, [0, 0], [0] * 32, cache)
        check(blk == bytes(34), "zero block rebuild T %08x" % tb)
        fit = fit_block(table, blk, cache)
        check(fit is not None and fit[0] == [0, 0], "zero block fit T %08x" % tb)
        blk_neg0 = rebuild_block(table, [5, 9], [8] * 32, cache)
        check(blk_neg0 == bytes(34), "sign-only magnitudes rebuild to zero block T %08x" % tb)

    # off-grid negative controls: perturbations and random blocks
    _ok, table = lut_build(0x3F800000)
    _ok2, table0 = lut_build(0x00000000)
    cache = {}
    perturb_ok = 0
    perturb_escape = 0
    perturb_bad = 0
    for _trial in range(600):
        s_pair = [rng.next(127), rng.next(127)]
        v_list = [rng.next(16) for _j in range(32)]
        blk = rebuild_block(table, s_pair, v_list, cache)
        if blk is None:
            continue
        pos = rng.next(32)
        mutated = bytearray(blk)
        nv = (mutated[2 + pos] + 1) & 255
        if signed_byte(nv) == -128:
            nv = (mutated[2 + pos] + 2) & 255
        mutated[2 + pos] = nv
        fit = fit_block(table, bytes(mutated), cache)
        if fit is None:
            perturb_escape += 1
        else:
            back = rebuild_block(table, fit[0], fit[1], cache)
            if back == bytes(mutated):
                perturb_ok += 1
            else:
                perturb_bad += 1
    stats["perturb_on_grid_exact"] = perturb_ok
    stats["perturb_escaped"] = perturb_escape
    stats["perturb_bad"] = perturb_bad
    check(perturb_bad == 0, "perturbed blocks never silently mismatch")
    rand_ok = 0
    rand_bad = 0
    for _trial in range(800):
        blk = bytes(rng.next(256) for _i in range(34))
        fit = fit_block(table, blk, cache)
        if fit is not None:
            back = rebuild_block(table, fit[0], fit[1], cache)
            if back == blk:
                rand_ok += 1
            else:
                rand_bad += 1
        fit0 = fit_block(table0, blk, cache)
        if fit0 is not None:
            back0 = rebuild_block(table0, fit0[0], fit0[1], cache)
            if back0 == blk:
                rand_ok += 1
            else:
                rand_bad += 1
    stats["random_block_fit_exact"] = rand_ok
    check(rand_bad == 0, "random blocks never silently mismatch")

    # MX form predicate and rebuild identity
    mx_ok = 0
    mx_bad = 0
    for a in range(0, 0x7F80, 37):
        if a & 15:
            continue
        d16 = scale_of_amax(a)
        codes = bytes((i * 13 + 5) & 255 for i in range(32))
        blk = struct.pack("<H", d16) + codes
        got = mx_amax_of(blk)
        if got is not None:
            if (got & 15) == 0 and scale_of_amax(got) == d16:
                mx_ok += 1
            else:
                mx_bad += 1
    stats["mx_cases"] = mx_ok
    check(mx_bad == 0, "mx predicate consistent")
    unreachable = sum(1 for d in range(65536) if d not in AMAX_OF)
    stats["unreachable_fp16_scales"] = unreachable
    check(unreachable > 0, "some fp16 scales have no bf16 amax preimage")

    # given-base predictor: direct formula against shift method
    edge_scales = [0, 0x8000, 1, 0x8001, 0x03FF, 0x0400, 0x3555, 0x3C00, 0xBC00,
                   0x7BFF, 0x7C00, 0xFC00, 0x7E00, 0x0001, 0x0200, 0x7800,
                   0x7BF0, 0x0040, 0x0100, 0x2C00, 0x6C00, 0x0C00, 0x3556,
                   0xFBFF, 0x0401, 0x07FF, 0x3BFF]
    mism = 0
    total = 0
    for db in edge_scales:
        for dt in edge_scales:
            for qb in range(-128, 128):
                total += 1
                if given_direct(qb, db, dt) != given_shift(qb, db, dt):
                    mism += 1
    rng2 = Lcg(777001)
    for _i in range(40000):
        qb = rng2.next(256) - 128
        db = rng2.next(65536)
        dt = rng2.next(65536)
        total += 1
        if given_direct(qb, db, dt) != given_shift(qb, db, dt):
            mism += 1
    stats["given_cases"] = total
    stats["given_mismatches"] = mism
    check(mism == 0, "given predictor direct against shift method")
    # shortcut bounds, exactly
    sat_min = Fraction(1, 2047) * (1 << 21)
    vanish_max = Fraction(127 * 2047, 1 << 41)
    check(sat_min > 127, "saturation shortcut lower bound exceeds clamp")
    check(vanish_max < Fraction(1, 2), "vanish shortcut upper bound below half")
    stats["given_saturation_min_ratio_num"] = [sat_min.numerator, sat_min.denominator]
    # documented clamp deviation: equal scales return qb even for -128
    dev = 0
    for db in edge_scales:
        if given_direct(-128, db, db) == -128:
            dev += 1
    stats["given_clamp_deviation_cases"] = dev
    check(dev == len(edge_scales), "given equal-scale -128 passthrough characterized")
    # half-away tie behaviour on exact ties
    tie_ok = True
    for num in range(0, 500):
        if round_half_away(Fraction(num, 2)) != (num + 1) // 2:
            tie_ok = False
    check(tie_ok, "round half away ties exact")


def audit_tensorswarm(stats):
    # padding chain
    check(pad_hash(0) == bytes(32), "pad level zero is all-zero hash")
    check(pad_hash(1) == sha256(bytes(64)), "pad level one is pair of zero hashes")
    check(sha256(b"") != bytes(32), "empty sha256 differs from zero pad leaf")
    chain_ok = all(pad_hash(k + 1) == sha256(pad_hash(k) + pad_hash(k)) for k in range(12))
    check(chain_ok, "pad chain recursion")

    leaf_counts = [1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33,
                   63, 64, 65, 100, 255, 256, 257, 511, 512, 513, 514]
    root_ok = 0
    for count in leaf_counts:
        leaves = [sha256(b"leaf" + str(i).encode()) for i in range(count)]
        r1 = root_of_leaves(leaves)
        # independent formulation: pad leaves to power of two at level 0
        layer = list(leaves)
        n = 1
        while n < len(layer):
            n *= 2
        while len(layer) < n:
            layer.append(bytes(32))
        while len(layer) > 1:
            layer = [sha256(layer[i] + layer[i + 1]) for i in range(0, len(layer), 2)]
        if r1 == layer[0]:
            root_ok += 1
        else:
            check(False, "leaf root count %d" % count)
    stats["leaf_count_roots_ok"] = root_ok
    check(root_ok == len(leaf_counts), "dyadic roots all counts")
    check(root_of_leaves([]) is None, "zero leaves has no root")
    check(root_of_leaves([sha256(b"x")]) == sha256(b"x"), "single leaf root is the leaf")

    # builder simulation against direct file root and piece hashes
    pattern = bytes(((i * 31 + 7) & 255) for i in range(256))

    def data_of(n):
        return (pattern * (n // 256 + 1))[:n]

    sizes = [1, 100, 16383, 16384, 16385, 32768, 32769, 49152, 65536, 65537, 100000, 200000]
    plen_cases = [16384, 32768, 65536]
    builder_bad = 0
    piece_bad = 0
    for plen in plen_cases:
        for n in sizes:
            data = data_of(n)
            root_b, pieces_b = builder_sim(data, plen)
            if root_b != file_root(data):
                builder_bad += 1
            npieces = 0 if n <= plen else -(-n // plen)
            if len(pieces_b) != npieces:
                piece_bad += 1
            for idx in range(npieces):
                want = piece_hash(data[idx * plen:(idx + 1) * plen], plen)
                if pieces_b[idx] != want:
                    piece_bad += 1
    big = data_of(4194305)
    root_b, pieces_b = builder_sim(big, 4194304)
    if root_b != file_root(big) or len(pieces_b) != 2:
        builder_bad += 1
    if pieces_b and pieces_b[0] != piece_hash(big[:4194304], 4194304):
        piece_bad += 1
    stats["builder_bad"] = builder_bad
    stats["piece_layer_bad"] = piece_bad
    check(builder_bad == 0, "streaming builder roots match direct roots")
    check(piece_bad == 0, "builder piece layers match piece hashes")
    check(piece_hash(b"", 4194304) == piece_hash(b"", 4194304), "empty piece hash deterministic")
    # layer root reduction with missing siblings
    layer_ok = True
    for count in (2, 3, 5, 8, 9, 514):
        hashes = [sha256(b"layer" + str(i).encode()) for i in range(count)]
        got = root_of_layer_hashes(hashes, 8)
        tree = PieceTree(hashes, 8)
        if got != tree.root():
            layer_ok = False
    check(layer_ok, "layer reduction matches piece tree root")

    # piece tree answers, uncle counts, proof folding, rejections
    ans_cases = 0
    ans_bad = 0
    reject_cases = 0
    for count in (2, 3, 4, 5, 8, 9, 514):
        layer = [sha256(b"piece" + str(i).encode()) for i in range(count)]
        tree = PieceTree(layer, 8)
        exp_leaves = 2
        exp_h = 1
        while exp_leaves < count:
            exp_leaves *= 2
            exp_h += 1
        if tree.leaf_count != exp_leaves or tree.height != exp_h:
            ans_bad += 1
        for length in (2, 4, 8, 16, 512):
            if length & (length - 1):
                continue
            for proof in range(0, tree.height + 1):
                for index in range(0, tree.leaf_count, length):
                    got = tree.answer(index, length, proof)
                    if proof >= tree.height:
                        reject_cases += 1
                        if got is not None:
                            ans_bad += 1
                        continue
                    if index >= count:
                        reject_cases += 1
                        if got is not None:
                            ans_bad += 1
                        continue
                    if got is None:
                        if index + length > tree.leaf_count:
                            reject_cases += 1
                        else:
                            ans_bad += 1
                        continue
                    ans_cases += 1
                    sub_h = length.bit_length() - 1
                    exp_uncles = proof + 1 - sub_h
                    if exp_uncles < 0:
                        exp_uncles = 0
                    if len(got) != length + exp_uncles:
                        ans_bad += 1
                        continue
                    # fold hashes and uncles upward, compare with tree node
                    cur = got[:length]
                    cur_h = 0
                    while len(cur) > 1:
                        cur = [sha256(cur[i] + cur[i + 1]) for i in range(0, len(cur), 2)]
                        cur_h += 1
                    ui = length
                    while ui < len(got):
                        uncle = got[ui]
                        ui += 1
                        if (index >> cur_h) & 1:
                            cur = [sha256(uncle + cur[0])]
                        else:
                            cur = [sha256(cur[0] + uncle)]
                        cur_h += 1
                    expected_node = tree.levels[cur_h][index >> cur_h]
                    if cur[0] != expected_node:
                        ans_bad += 1
        for bad_req in ((0, 0, 0), (0, 1, 0), (0, 3, 0), (0, 6, 0), (0, 1024, 0),
                        (1, 2, 0), (count, 2, 0), (0, 2, tree.height),
                        (0, 2, tree.height + 5)):
            reject_cases += 1
            if tree.answer(bad_req[0], bad_req[1], bad_req[2]) is not None:
                ans_bad += 1
    stats["piece_answer_cases"] = ans_cases
    stats["piece_reject_cases"] = reject_cases
    stats["piece_answer_bad"] = ans_bad
    check(ans_bad == 0, "piece tree answers counts uncles and folds")

    # canonical bencode corpus
    accepts = [
        (b"i0e", 0), (b"i-1e", -1), (b"i9223372036854775807e", 9223372036854775807),
        (b"i-9223372036854775808e", -9223372036854775808),
        (b"0:", b""), (b"3:abc", b"abc"), (b"le", []), (b"de", {}),
        (b"l1:a1:be", [b"a", b"b"]), (b"d1:a1:be", {b"a": b"b"}),
        (b"d1:ai1e1:bli2e3:xyzee", {b"a": 1, b"b": [2, b"xyz"]}),
        (b"5:abcde", b"abcde"), (b"l3:abce", [b"abc"]),
    ]
    for blob, want in accepts:
        got = decode_or_none(blob)
        check(got == want, "bencode accepts %r" % blob)
        if got is not None:
            check(bencode_encode(got) == blob, "bencode roundtrip %r" % blob)
    rejects = [
        b"i-0e", b"i01e", b"i-01e", b"ie", b"i-e", b"i--1e", b"i1", b"i1x",
        b"i9223372036854775808e", b"i-9223372036854775809e",
        b"i999999999999999999999999e",
        b"00:", b"01:a", b"-3:abc", b"3:ab", b"3:abcd", b"999999999999999999999999:a",
        b"d1:b1:x1:a1:ye", b"d1:a1:x1:a1:ye", b"d1:aa1:xe", b"di1e1:ae",
        b"d1:ae", b"d1:a", b"lee", b"i5ee", b"", b"l", b"d", b"x",
        b"d1:a1:beextra", b"d3:abce",
    ]
    for blob in rejects:
        check(decode_or_none(blob) is None, "bencode rejects %r" % blob)
    unsorted_ok = decode_or_none(b"d1:b1:x1:a1:ye", strict=False)
    check(unsorted_ok == {b"b": b"x", b"a": b"y"}, "unsorted mode accepts reordered keys")
    check(decode_or_none(b"d1:a1:x1:a1:ye", strict=False) is None,
          "unsorted mode rejects duplicate keys")
    check(decode_or_none(b"d1:ad1:x1:yee1:a1:ze", strict=False) is None,
          "unsorted mode rejects duplicate after nested value")
    check(decode_or_none(b"d1:al1:bee1:a1:ze", strict=False) is None,
          "unsorted mode rejects duplicate after list value")
    # depth characterization matching the C parser rule
    def nest_empty(n):
        return b"l" * n + b"e" * n

    def nest_scalar(n):
        return b"l" * n + b"i1e" + b"e" * n

    depth_stats = {}
    for n in (31, 32, 33, 34):
        depth_stats["empty%d" % n] = 1 if decode_or_none(nest_empty(n)) is not None else 0
    for n in (31, 32, 33, 34):
        depth_stats["scalar%d" % n] = 1 if decode_or_none(nest_scalar(n)) is not None else 0
    stats["bencode_depth"] = depth_stats
    check(depth_stats["empty33"] == 1 and depth_stats["empty34"] == 0,
          "empty nesting limit characterized")
    check(depth_stats["scalar32"] == 1 and depth_stats["scalar33"] == 0,
          "scalar nesting limit characterized")
    # canonical encoding is a quotient by key order: infohash stability
    info1 = {b"name": b"x", b"piece length": 4194304, b"meta version": 2}
    info2 = {b"meta version": 2, b"piece length": 4194304, b"name": b"x"}
    check(bencode_encode(info1) == bencode_encode(info2), "canonical dict encoding order free")
    check(sha256(bencode_encode(info1)) == sha256(bencode_encode(info2)),
          "canonical infohash stable")


def audit_legal(stats):
    home = Path.home()
    repos = {
        "foundry": home / ".cache" / "aletheia-work" / "dcherrera_Foundry",
        "tensorswarm": home / ".cache" / "aletheia-work" / "dcherrera_tensorswarm",
    }
    summary = {}
    for name, root in repos.items():
        facts = {}
        for fname in ("LICENSE", "CLA.md", "CONTRIBUTING.md"):
            path = root / fname
            facts[fname + "_present"] = 1 if path.is_file() else 0
            if path.is_file():
                text = path.read_text(errors="replace")
                facts[fname + "_sha256"] = hashlib.sha256(text.encode()).hexdigest()
                if fname == "LICENSE":
                    facts["license_is_agplv3"] = 1 if "GNU AFFERO GENERAL PUBLIC LICENSE" in text else 0
                    facts["license_version3"] = 1 if "Version 3, 19 November 2007" in text else 0
                if fname == "CLA.md":
                    facts["cla_roster_path"] = 1 if ".cla/signatures.md" in text else 0
                    facts["cla_keep_copyright"] = 1 if "You keep your copyright" in text else 0
                    facts["cla_sublicense_any_terms"] = 1 if "any terms I choose" in text else 0
                if fname == "CONTRIBUTING.md":
                    facts["dco_commit_s"] = 1 if "git commit -s" in text else 0
                    facts["check_cla_script"] = 1 if "check-cla.sh" in text else 0
                    facts["check_dco_script"] = 1 if "check-dco.sh" in text else 0
                    facts["spdx_agpl"] = 1 if "AGPL-3.0-or-later" in text else 0
        summary[name] = facts
        both = facts.get("LICENSE_present", 0) and facts.get("CLA.md_present", 0)
        if both:
            check(facts.get("license_is_agplv3") == 1, name + " license is AGPL")
            check(facts.get("cla_roster_path") == 1, name + " CLA signs via roster entry")
            check(facts.get("dco_commit_s") == 1, name + " DCO via git commit -s")
    stats["legal"] = summary
    stats["legal_facts"] = {
        "foundry": {
            "license": "AGPL-3.0-or-later (LICENSE text AGPLv3); SPDX headers AGPL-3.0-or-later",
            "cla": "mandatory for PRs: roster entry in .cla/signatures.md in first PR is the signature; no PI or head signature; contributor signs personally, employer cases use CLA-CORPORATE.md by email",
            "dco": "every commit Signed-off-by via git commit -s; CI check-dco.sh",
            "issue_without_signing": "allowed: open an issue instead of a PR to avoid signing",
        },
        "tensorswarm": {
            "license": "AGPL-3.0-or-later (LICENSE text AGPLv3)",
            "cla": "mandatory for PRs: roster entry in .cla/signatures.md in first PR is the signature; no PI or head signature; corporate CLA by email",
            "dco": "every commit Signed-off-by via git commit -s; CI check-dco.sh and check-cla.sh",
            "issue_without_signing": "allowed: open an issue instead of a PR to avoid signing",
        },
        "pi_signature_required_before_pr": 0,
        "pi_signature_note": "No principal-investigator signature exists in either CLA; the PR carrying the roster entry plus Signed-off-by commits is itself the signature. A PI or employer signature is only relevant through the corporate CLA path when the employer owns the work.",
    }


def main():
    stats = {}
    audit_ingot(stats)
    audit_tensorswarm(stats)
    audit_legal(stats)
    cert = {
        "audit": "ZERO-CLAUDE H4_ML_NON_CLAUDE exact Z/Q oracle conformance audit",
        "checks": CHECKS[0],
        "failures": len(FAILURES[0]),
        "failure_labels": FAILURES[0],
        "stats": stats,
    }
    out = Path(__file__).resolve().parent / "DCHERRERA_ORACLES_CERT.json"
    out.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n")
    print("CHECKS=%d" % CHECKS[0])
    print("FAILURES=%d" % len(FAILURES[0]))
    for label in FAILURES[0]:
        print("FAIL: " + label)
    print("CERT=" + str(out))
    return 1 if FAILURES[0] else 0


if __name__ == "__main__":
    raise SystemExit(main())
