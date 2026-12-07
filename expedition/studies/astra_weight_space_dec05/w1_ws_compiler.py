"""W1: a weight compiler, not a trained checkpoint. Standard library only.

ABI: SLQW v5 (256-byte header, family 10, mask 0x25). Signed scalar lanes
are a W1 logical view of ordinary INT64_RAW storage, NOT E8/D4 codewords.
Router blocks use FP32_RAW. The W1 interpreter implements hard attention and
affine/ReLU experts; the container reader alone is not a W1 inference engine.
The latent has two content coordinates and two reserved, zero rotary slots.
"""

import argparse
import hashlib
import json
import math
import random
import struct
import sys
import zlib
from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache
from operator import mul
from pathlib import Path


class Rejected(ValueError):
    """The first violated contract, not the name of the injected fault."""


def need(condition, code):
    if not condition:
        raise Rejected(code)


def canonical(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("ascii")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def power(e):
    return 1 << e if e >= 0 else Fraction(1, 1 << -e)


def compact(v):
    return int(v) if isinstance(v, Fraction) and v.denominator == 1 else v


def mv(a, x):
    return tuple(sum(a_ij * x_j for a_ij, x_j in zip(row, x, strict=True)) for row in a)


def transpose(a):
    return tuple(zip(*a, strict=True))


def mm(a, b):
    return transpose(tuple(mv(a, col) for col in transpose(b)))


@dataclass(frozen=True)
class Spec:
    cap: int = 4
    delta: tuple = (-1, 0, 1)
    toggle: tuple = (0, 1, 1)

    def __post_init__(self):
        need(type(self.cap) is int and 1 <= self.cap <= 6, "SPEC_DEPTH")
        for values, domain in ((self.delta, (-1, 0, 1)), (self.toggle, (0, 1))):
            need(type(values) is tuple and len(values) == 3 and
                 all(type(v) is int and v in domain for v in values), "SPEC_CLASS")


@dataclass(frozen=True)
class Block:
    bits: int
    exponents: tuple
    rows: tuple

    def matrix(self):
        return tuple(tuple(compact(v * power(e)) for v in row)
                     for e, row in zip(self.exponents, self.rows, strict=True))


def block(bits, rows, exp=0):
    rows = tuple(map(tuple, rows))
    return Block(bits, (exp,) * len(rows), rows)


def wide(*values):
    return values + (0,) * (8 - len(values))


def compile_weights(spec):
    """Entry i specializes the transition for symbol i-1; no calibration."""
    w = {
        "router": block(32, (wide(-1), wide(0, -2, 1), wide(1))),
        "down": block(2, (wide(1), wide(0, 0, 1))),
        "lift": block(2, (wide(1), wide(0, 1), wide(0, 0, 1), wide(0, 0, 0, 1))),
        "read": block(4, (wide(1, 1, -2, 1, -1, -1),)),
        "out": block(2, ((1, -1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 1, 0, 1, 1))),
    }
    for h, (qsign, up) in enumerate(((1, ((1, 1), (1, -1))), (-1, ((1, -1), (1, 1))))):
        # Half-scale Q rows, stored as even nibbles, carry nontrivial dyadic metadata.
        q = block(4, (wide(2), wide(0, 0, 2 * qsign)), -1)
        w[f"q{h}"], w[f"up{h}"] = q, block(2, up)
        w[f"a{h}"] = block(2, mm(transpose(up), q.matrix()))
    for i, (a, flip) in enumerate(zip(spec.delta, spec.toggle, strict=True)):
        # Hidden channels: positive depth, excess, parity, deficit, prior fault.
        w[f"expert{i}"] = block(4, ((1, 0, 0, a), (1, 0, 0, a - spec.cap),
                                   (0, 1 - 2 * flip, 0, flip), (-1, 0, 0, -a), (0, 0, 1, 0)))
    return w


def pack_block(b):
    need(b.bits in (2, 4, 32) and len(b.rows) == len(b.exponents) > 0, "W1_LAYOUT")
    lanes = []
    for row, e in zip(b.rows, b.exponents, strict=True):
        need(len(row) == len(b.rows[0]) > 0 and type(e) is int and -24 <= e <= 24, "W1_LAYOUT")
        need(all(type(v) is int for v in row), "W1_LANE")
        if b.bits == 32:
            need(e == 0 and all(abs(v) < 2 ** 24 for v in row), "W1_ROUTER")
        else:
            need(all(abs(v) < 1 << (b.bits - 1) for v in row), "W1_LANE")
        lanes.extend(row)
    if b.bits == 32:
        return struct.pack(f"<{len(lanes)}f", *lanes)
    raw = bytearray(8 * ((len(lanes) * b.bits + 63) // 64))
    for i, v in enumerate(lanes):
        bit = i * b.bits
        raw[bit // 8] |= (v & ((1 << b.bits) - 1)) << (bit % 8)
    return bytes(raw)


def unpack_block(bits, shape, exponents, raw):
    n, k = shape
    count = n * k
    if bits == 32:
        need(len(raw) == count * 4, "W1_LAYOUT")
        fs = struct.unpack(f"<{count}f", raw)
        need(all(v.is_integer() and abs(v) < 2 ** 24 for v in fs), "W1_ROUTER")
        vals = tuple(map(int, fs))
    else:
        need(bits in (2, 4) and len(raw) == 8 * ((count * bits + 63) // 64), "W1_LAYOUT")
        mask, sign = (1 << bits) - 1, 1 << (bits - 1)
        lanes = ((raw[i * bits // 8] >> (i * bits % 8)) & mask for i in range(count))
        vals = tuple((v ^ sign) - sign for v in lanes)
        need(all(v != -sign for v in vals), "W1_LANE")
    b = Block(bits, tuple(exponents), tuple(vals[i:i+k] for i in range(0, count, k)))
    need(pack_block(b) == raw, "W1_PADDING")
    return b


HDR = struct.Struct("<21I4Q4I32s8I60s")
ARCH = dict(zip(("num_layers", "hidden_size", "vocab_size", "num_experts", "top_k",
                 "moe_intermediate_size", "hc_count", "hc_lowrank", "ple_layer_idx",
                 "ple_num_heads", "ple_head_dim", "bos_token_id", "eos_token_id"),
                (1, 8, 3, 3, 1, 5, 1, 0, 0, 0, 0, 0, 2), strict=True))
EXT = dict(zip(("family_id", "attn_mask", "ssm_kind", "ffn_act", "n_global_attn_layers",
                "n_ssm_layers", "swa_window", "global_head_dim"), (10, 37, 0, 4, 1, 0, 0, 4), strict=True))


def fmix(x):
    x = ((x ^ (x >> 16)) * 0x85EBCA6B) & 0xffffffff
    x = ((x ^ (x >> 13)) * 0xC2B2AE35) & 0xffffffff
    return x ^ (x >> 16)


def seal(manifest, payload):
    m = canonical(manifest)
    mc, pc = zlib.crc32(m), zlib.crc32(payload)
    pad = -len(m) % 64
    iris = fmix(mc ^ pc)
    return HDR.pack(0x534C5157, 5, 256, 2, 0, *ARCH.values(), 0, 3, len(manifest["tensors"]),
                    256, len(m), 256+len(m)+pad, len(payload), pc, iris, fmix(iris ^ len(payload)),
                    mc, hashlib.sha256(payload).digest(), *EXT.values(), bytes(60)) + m + bytes(pad) + payload


def archive(w):
    table, payload = [], bytearray()
    for name, b in sorted(w.items()):
        raw = pack_block(b)
        codec, cid = ("FP32_RAW", 5) if b.bits == 32 else ("INT64_RAW", 6)
        payload.extend(bytes(-len(payload) % 64))
        dims = [len(b.rows), len(b.rows[0])]
        table.append(dict(name=name, role="router_weight" if name == "router" else "w1_weight",
                          codec=codec, codec_id=cid, placement="CPU",
                          shape=dims if cid == 5 else [len(raw)//8], offset=len(payload), nbytes=len(raw),
                          w1_shape=dims, bits=b.bits, row_scale_exp=list(b.exponents)))
        payload.extend(raw)
    return seal(dict(schema="sili_vertical_universal.v5", family_id=10, architecture=ARCH, v5_ext=EXT,
                     mla_ext=dict(kv_lora_rank=2, qk_rope_head_dim=2, global_kv_heads=1,
                                  global_head_dim=4, compressed_kv_elems_per_tok_per_layer=4,
                                  global_k_eq_v=True, rotary_interleaved=False, layer_indices=[0]),
                     latent_moe_ext=dict(n_routed_experts=3, num_experts_per_tok=1, moe_latent_size=4,
                                         layer_indices=[0]), w1_profile="hard-top1.relu.v1",
                     codec_histogram=dict(Counter(t["codec"] for t in table)), tensors=table), bytes(payload))


def envelope(raw):
    need(256 <= len(raw) <= 2 ** 20, "W1_PACKET_LENGTH")
    h = HDR.unpack_from(raw)
    _, ml, po, pl = h[21:25]
    need(h[21] == 256 and 0 < ml <= len(raw)-256 and po == 256 + ml + (-ml % 64)
         and po + pl == len(raw), "W1_PACKET_LENGTH")
    m = raw[256:256+ml]
    payload = raw[po:]
    need(zlib.crc32(m) == h[28] and hashlib.sha256(payload).digest() == h[29], "W1_CHECKSUM")
    manifest = json.loads(m)
    # Regenerate the entire framing (CRC, IRIS, zero padding, flags and reserved bytes).
    need(seal(manifest, payload) == raw, "W1_PACKET")
    return manifest, payload


def decode(raw, layout):
    """Layout is the trusted compiler ABI, never allocation advice from the packet."""
    manifest, payload = envelope(raw)
    result = {}
    table = manifest["tensors"]
    need([t["name"] for t in table] == sorted(layout), "W1_LAYOUT")
    for t in table:
        name = t["name"]
        b = layout[name]
        dims = [len(b.rows), len(b.rows[0])]
        need(t["w1_shape"] == dims and t["bits"] == b.bits, "W1_LAYOUT")
        need(t["row_scale_exp"] == list(b.exponents), "W1_SCALE")
        i, size = t["offset"], t["nbytes"]
        need(type(i) is int and type(size) is int and i >= 0 and i % 64 == 0 and
             0 < size <= len(payload) - i, "W1_LAYOUT")
        result[name] = unpack_block(b.bits, dims, t["row_scale_exp"], payload[i:i+size])
    need(archive(result) == raw, "W1_LAYOUT")
    return result


DIRECT = ("q0", "q1", "a0", "a1", "down", "lift", "read", "router")


def verified(raw, spec):
    expected = compile_weights(spec)
    blocks = decode(raw, expected)
    m = {k: b.matrix() for k, b in blocks.items()}
    # Omega = diag(1,1,1,1,1,1,0,0). All other reads compose these maps.
    need(all(row[-2:] == (0, 0) for k in DIRECT for row in m[k]), "W1_READ_NULL")
    for h in range(2):
        need(m[f"a{h}"] == mm(transpose(m[f"up{h}"]), m[f"q{h}"]), "W1_ABSORPTION")
    need(blocks == expected, "W1_WEIGHT")
    return Machine(m)


@dataclass(frozen=True)
class CSR:
    """Binary entity x rule table. An absent entry is zero; snapshots never alias mutable data."""
    ptr: tuple
    col: tuple
    data: tuple

    @classmethod
    def from_rules(cls, rules):
        ptr, col = [0], []
        for r in rules:
            need(r in (0, 1), "W1_RULE")
            if r:
                col.append(0)
            ptr.append(len(col))
        return cls(tuple(ptr), tuple(col), (1,) * len(col))

    def lookup(self, j):
        need(type(j) is int and 0 <= j < len(self.ptr)-1, "W1_ENTITY")
        return sum(self.data[k] for k in range(self.ptr[j], self.ptr[j+1]) if self.col[k] == 0)

    def update(self, j, v):
        old = self.lookup(j)
        need(v in (0, 1), "W1_RULE")
        a, b = self.ptr[j:j+2]
        return CSR(self.ptr[:j+1] + tuple(p+v-old for p in self.ptr[j+1:]),
                   self.col[:a] + (0,)*v + self.col[b:], self.data[:a] + (1,)*v + self.data[b:])


def audit_edit(before, after, j, v):
    need(len(before.ptr) == len(after.ptr) and after.lookup(j) == v and
         all(after.lookup(i) == before.lookup(i) for i in range(len(before.ptr)-1) if i != j),
         "W1_CSR_COLLATERAL")


def exact_reference_oracle(spec, tokens, entity, rules):
    """Independent scalar semantics. No compiler, CSR, matrix, pack or execution helpers."""
    depth = parity = fault = left = right = 0
    for t in tokens:
        i = t + 1
        proposed = depth + spec.delta[i]
        if proposed < 0 or proposed > spec.cap:
            fault = 1
        depth = min(spec.cap, max(0, proposed))
        if spec.toggle[i]:
            parity ^= 1
    if tokens:
        # Sort keys of the two linear score functions; ties select the oldest.
        left = tokens[0] if tokens[-1] == -1 else max(tokens)
        right = tokens[0] if tokens[-1] == 1 else min(tokens)
    label = int(depth + parity + left > 2*fault + right + 1) ^ rules[entity]
    return depth, parity, fault, left, right, label


class Machine:
    def __init__(self, matrices):
        self.m = matrices
        # Fuse adjacent linear maps only; the routed ReLU is not crossed.
        self.hidden = tuple(mm(matrices[f"expert{i}"], matrices["lift"]) for i in range(3))
        self.project = lru_cache(maxsize=512)(self._project)
        self.step = lru_cache(maxsize=1024)(self._step)

    def _project(self, t, u, v):
        x = (t, abs(t), 1, 0, 0, 0, u, v)
        logits = mv(self.m["router"], x)
        route = max(range(3), key=logits.__getitem__)
        c = mv(self.m["down"], x) + (0, 0)
        aq = tuple(mv(self.m[f"a{h}"], x) for h in range(2))
        return route, c, aq

    def _step(self, i, d, p, b, u, v):
        z = mv(self.hidden[i], (d, p, b, 1, 0, 0, u, v))
        d, p, b = mv(self.m["out"], tuple(max(0, j) for j in z))
        return d, p, int(b > 0)

    def run(self, tokens, entity, bus, noise=None, audit=None):
        """Only c_t is cached. Hard attention is evaluated at the terminal read.

        The optional audit separately expands every head of every causal prefix
        against full keys. Grouping identical projected keys is exact, including
        their multiplicities, and is never used to choose the oldest tie.
        """
        need(len(tokens) <= 64 and all(type(t) is int and -1 <= t <= 1 for t in tokens), "W1_TOKENS")
        need(noise is None or len(noise) == len(tokens)+1, "W1_NOISE")
        d = p = b = 0
        cache, groups = [], Counter()
        for pos, t in enumerate(tokens):
            u, v = (0, 0) if noise is None else noise[pos]
            i, c, aq = self.project(t, u, v)
            cache.append(c)
            d, p, b = self.step(i, d, p, b, u, v)
            if audit is not None:
                x = (t, abs(t), 1, 0, 0, 0, u, v)
                fq, fk = full_projections(self, x)
                groups[c, fk] += 1
                audit["route_errors"] += int(i != t + 1)
                audit["routed_tokens"] += 1
                for (latent, keys), count in groups.items():
                    for h in (0, 1):
                        f = fq[h][0]*keys[h][0] + fq[h][1]*keys[h][1]
                        a = aq[h][0]*latent[0] + aq[h][1]*latent[1]
                        audit["mla_max_error"] = max(audit["mla_max_error"], abs(f-a))
                    audit["mla_entries"] += 2*count
        contexts = [0, 0]
        if cache:
            for h, (a, bq) in enumerate(aq):
                contexts[h] = max(cache, key=lambda c: a*c[0]+bq*c[1])[0]
        u, v = (0, 0) if noise is None else noise[-1]
        score, = mv(self.m["read"], (d, p, b, *contexts, 1, u, v))
        return d, p, b, *contexts, int(score > 0) ^ bus.lookup(entity)


@lru_cache(maxsize=512)
def full_projections(model, x):
    # Full-space key maps U_h D (not the runtime's latent/scores).
    m = model.m
    return (tuple(mv(m[f"q{h}"], x) for h in range(2)),
            tuple(mv(mm(m[f"up{h}"], m["down"]), x) for h in range(2)))


def random_null(weights, seed):
    rng = random.Random(seed)
    result = {}
    for name, b in sorted(weights.items()):
        # Router's FP32 container holds small signed integers on both arms.
        limit = 2 if b.bits == 32 else (1 << (b.bits-1))-1
        result[name] = replace(b, rows=tuple(tuple(rng.randint(-limit, limit) for _ in row)
                                             for row in b.rows))
    return Machine({k: b.matrix() for k, b in decode(archive(result), weights).items()})


def naive_ptq(bits, matrix):
    """Float max-abs calibration per row, nearest covering dyadic scale, ties to even."""
    rows, exps = [], []
    limit = (1 << (bits-1))-1
    for row in matrix:
        peak = max(abs(float(x)) for x in row)
        e = math.ceil(math.log2(peak / limit)) if peak else 0
        exps.append(e)
        rows.append(tuple(max(-limit, min(limit, round(math.ldexp(float(x), -e)))) for x in row))
    return Block(bits, tuple(exps), tuple(rows))


def rotated_ptq(weights):
    """Gauge change between two linear layers, never across a nonlinearity.

    R has two 3-4-5 rotation blocks. Before PTQ, (E R^T)(R L)=E L
    over the rationals for *every* input, not merely this sample. All other
    tensors were already exactly representable and need no requantization.
    """
    r = tuple(tuple(Fraction(k, 5) for k in row) for row in
              ((3, -4, 0, 0), (4, 3, 0, 0), (0, 0, 3, -4), (0, 0, 4, 3)))
    lift = weights["lift"].matrix()
    left = mm(r, lift)
    output = dict(weights, lift=naive_ptq(2, left))
    err = Fraction(0)
    for i in range(3):
        key = f"expert{i}"
        expert = weights[key].matrix()
        right, original = mm(expert, transpose(r)), mm(expert, lift)
        need(mm(right, left) == original, "W1_ROTATION")
        output[key] = naive_ptq(4, right)
        after = mm(output[key].matrix(), output["lift"].matrix())
        err = max(err, max(abs(a-b) for xx, yy in zip(original, after, strict=True)
                           for a, b in zip(xx, yy, strict=True)))
    need(err > 0, "W1_PTQ_WITNESS")
    return Machine({k: b.matrix() for k, b in decode(archive(output), output).items()}), str(err)


def noisy(case, length):
    # Two independent signed directions, with exact endpoints in each axis.
    grid = (-10000, -9101, -1, 0, 1, 7919, 10000)
    return tuple((grid[(case+3*j) % 7], grid[(case//7+5*j) % 7]) for j in range(length+1))


SPECS = (Spec(), Spec(1, (-1, 0, 1), (1, 1, 0)), Spec(6, (1, -1, 0), (1, 0, 1)),
         Spec(3, (0, 1, -1), (0, 1, 0)))
DATA_SEED = 0x57310001
NULL_SEEDS = (0xBEAD0021, 0xBEAD003B, 0xBEAD0057)
RULES = tuple(int(i % 3 == 1) for i in range(64))


def held_out():
    """No fit set: these seeds are used only after weights have been specified."""
    rng, seen = random.Random(DATA_SEED), set()
    for length in range(65):
        for j in range(1 if length == 0 else 20):
            s = (length + j) % len(SPECS)
            if j < 3:
                seq = (j-1,) * length
            elif j == 3:
                seq = tuple(1 if k % 2 == 0 else -1 for k in range(length))
            elif j == 4:
                seq = tuple(1 if k < SPECS[s].cap else -1 for k in range(length))
            else:
                seq = tuple(rng.randrange(-1, 2) for _ in range(length))
            e = rng.randrange(len(RULES))
            while (s, seq, e) in seen:
                e = (e+1) % len(RULES)
            seen.add((s, seq, e))
            yield s, seq, e


def patched_packet(raw, name, *, xor=0, scale=False):
    """A re-sealed semantic mutation: transport integrity alone cannot reject it."""
    manifest, payload = envelope(raw)
    t = next(t for t in manifest["tensors"] if t["name"] == name)
    payload = bytearray(payload)
    if scale:
        t["row_scale_exp"][0] += 1
    else:
        payload[t["offset"]] ^= xor
    return seal(manifest, bytes(payload))


def check_controls(spec, raw, bus):
    codes = {}

    def catch(label, expected, fn):
        try:
            fn()
        except Rejected as exc:
            need(exc.args == (expected,), "R5_WRONG_DIAGNOSIS")
            codes[label] = expected
        else:
            raise Rejected("R5_FALSE_ACCEPT:" + label)

    def byte_fault(name, xor):
        return lambda: verified(patched_packet(raw, name, xor=xor), spec)

    catch("one_bit_int4", "W1_WEIGHT", byte_fault("expert2", 1))
    catch("scale_exponent", "W1_SCALE", lambda: verified(patched_packet(raw, "q1", scale=True), spec))
    catch("absorption_factor", "W1_ABSORPTION", byte_fault("a0", 1))
    bad = compile_weights(spec)
    b = bad["read"]
    bad["read"] = replace(b, rows=(b.rows[0][:-1] + (1,),))
    catch("null_column", "W1_READ_NULL", lambda: verified(archive(bad), spec))
    edited = bus.update(0, 1)
    catch("unedited_csr_slot", "W1_CSR_COLLATERAL", lambda: audit_edit(bus, edited.update(1, 0), 0, 1))
    catch("truncated_packet", "W1_PACKET_LENGTH", lambda: verified(raw[:-1], spec))
    catch("reserved_int2_code", "W1_LANE", byte_fault("lift", 3))
    catch("payload_checksum", "W1_CHECKSUM", lambda: verified(raw[:-1] + bytes((raw[-1] ^ 1,)), spec))
    need(len(set(codes.values())) == len(codes) >= 6, "KG-W1-3")
    return codes


def edit_experiment(model, bus):
    """Minimum-norm one-example least-squares edit, not a hand-coded flip mask.

    Keys k_j=(2,e_j); scores start at their actual binary rule. The rank-1
    update is (desired-old) k_t^T / ||k_t||^2. Threshold both arms at 1/2
    and pass both resulting buses through the same verifier on every entity.
    """
    target, seq = 0, (-1, 1, 0, -1)
    edited = bus.update(target, 1)
    audit_edit(bus, edited, target, 1)
    keys = [(2,) + tuple(int(i == j) for i in range(len(RULES))) for j in range(len(RULES))]
    kt = keys[target]
    denom = sum(v*v for v in kt)
    delta = tuple(Fraction((1-bus.lookup(target))*v, denom) for v in kt)
    dense = CSR.from_rules(tuple(int(bus.lookup(i) + sum(map(mul, delta, k)) >= Fraction(1, 2))
                                 for i, k in enumerate(keys)))
    flips = []
    for alternative in (edited, dense):
        changed = [i for i in range(len(keys))
                   if model.run(seq, i, alternative)[-1] != model.run(seq, i, bus)[-1]]
        need(target in changed, "W1_EDIT_MISSED")
        flips.append(len(changed)-1)
    need(flips[0] == 0 and flips[1] > 0, "W1_EDIT_SEPARATION")
    return dict(target=target, target_changed_on_both=True, unedited=len(keys)-1,
                csr_collateral=flips[0], dense_collateral=flips[1])


def evaluate():
    bus = CSR.from_rules(RULES)
    models, randoms, ptqs, drifts, packets = [], [], [], [], []
    for spec in SPECS:
        w = compile_weights(spec)
        raw = archive(w)
        models.append(verified(raw, spec))
        ptq, err = rotated_ptq(w)
        ptqs.append(ptq)
        drifts.append(err)
        randoms.append([random_null(w, seed) for seed in NULL_SEEDS])
        packets.append(raw)
    r5 = check_controls(SPECS[0], packets[0], bus)
    edits = edit_experiment(models[0], bus)
    audit = Counter()
    total = mismatches = noise_errors = max_noise_error = ptq_hits = ptq_labels = positives = 0
    rand_hits, rand_labels = [0]*len(NULL_SEEDS), [0]*len(NULL_SEEDS)
    lengths, sequences = Counter(), set()
    corpus = hashlib.sha256()
    for s, tokens, e in held_out():
        oracle = exact_reference_oracle(SPECS[s], tokens, e, RULES)
        clean = models[s].run(tokens, e, bus)
        dirty = models[s].run(tokens, e, bus, noisy(total, len(tokens)), audit)
        mismatches += int(clean != oracle or dirty != oracle)
        noise_errors += int(clean != dirty)
        max_noise_error = max(max_noise_error, *(abs(x-y) for x, y in zip(clean, dirty, strict=True)))
        positives += oracle[-1]
        result = ptqs[s].run(tokens, e, bus)
        ptq_hits += int(result == oracle)
        ptq_labels += int(result[-1] == oracle[-1])
        for j, null in enumerate(randoms[s]):
            result = null.run(tokens, e, bus)
            rand_hits[j] += int(result == oracle)
            rand_labels[j] += int(result[-1] == oracle[-1])
        corpus.update(canonical([s, tokens, e, oracle]))
        sequences.add(tokens)
        lengths[len(tokens)] += 1
        total += 1
    need(total >= 1200 and set(lengths) == set(range(65)) and len(sequences) >= 1200 and
         mismatches == noise_errors == audit["route_errors"] == audit["mla_max_error"] == 0 and
         audit["mla_entries"] == sum(n*(n+1)*v for n, v in lengths.items()) and
         audit["routed_tokens"] == sum(n*v for n, v in lengths.items()), "KG-W1-1")
    # Separation on the whole discrete answer, not a float tolerance.
    need(4 * max(*rand_hits, ptq_hits) < total and 0 < positives < total, "KG-W1-2")
    return dict(profile="W1 signed scalar lanes in SLQW v5 INT64_RAW; FP32_RAW router",
                arithmetic="integer/dyadic, oldest-tie hard attention, one routed ReLU expert",
                kg_w1_1=dict(status="PASS", cases=total, correct=total-mismatches, mismatches=mismatches,
                             exact_match_percent=100, noisy_differences=noise_errors, max_noise_error=max_noise_error,
                             nuisance_amplitude=10000, oracle_positive_labels=positives,
                             lengths=dict(sorted(lengths.items())), distinct_token_sequences=len(sequences),
                             eval_seed=DATA_SEED, corpus_and_answers_sha256=corpus.hexdigest(), **audit),
                kg_w1_2=dict(status="PASS", metric="whole final state, two retrieved values, entity-conditioned bit",
                             clean_inputs_for_all_nulls=True, random=[dict(seed=seed, joint_correct=h, label_correct=l)
                             for seed, h, l in zip(NULL_SEEDS, rand_hits, rand_labels, strict=True)],
                             rotated_ptq=dict(joint_correct=ptq_hits, label_correct=ptq_labels,
                                              pre_ptq_operator_max_error=0, post_ptq_operator_linf=drifts),
                             edit=edits), kg_w1_3=dict(status="PASS", rejections=r5),
                kg_w1_4=dict(module="WSCompilerCert", audit="VerifyAxioms", toolchain="leanprover/lean4:v4.36.0",
                             verification="external kernel check; not inferred by Python"),
                packets=[dict(spec=dict(cap=s.cap, delta=s.delta, toggle=s.toggle), bytes=len(p), sha256=digest(p))
                         for s, p in zip(SPECS, packets, strict=True)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    g = parser.add_mutually_exclusive_group(required=True)
    g.add_argument("--check", action="store_true")
    g.add_argument("--write-json", type=Path)
    args = parser.parse_args()
    result = canonical(evaluate())
    receipt = Path(__file__).resolve().with_name("w1_results.json")
    if args.write_json is not None:
        need(args.write_json.resolve() == receipt and not receipt.is_symlink(), "W1_OUTPUT")
        receipt.write_bytes(result)
    else:
        need(receipt.read_bytes() == result, "W1_STALE_RECEIPT")
    sys.stdout.buffer.write(result)


if __name__ == "__main__":
    main()
