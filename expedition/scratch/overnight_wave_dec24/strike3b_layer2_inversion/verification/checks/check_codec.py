"""Independent exact codec certificate. Pure Python integer codec arithmetic;
numpy appears only to regenerate the grammar RNG streams (integer draws).

Re-implements the Layer-1 and Layer-2 codecs from the recorded dictionaries,
checks structural invariants, an exhaustive synthetic round-trip/idempotence/
online-boundary certificate, and the real corpus byte round-trips.
"""
import hashlib
import json
from pathlib import Path

import numpy as np

root = Path(__file__).resolve().parents[2]
doc = json.loads((root/'STAGE1_VERDICT_3B.json').read_text())['KG-ML-3B']


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


def grammar_bytes(n, seed):
    rng = np.random.default_rng(seed)
    inc = np.array([0, 0, 0, 0, 1, 1, 2, 3])[rng.integers(8, size=n+1)]
    x = (rng.integers(16)+inc.cumsum()) % 16
    y = 16+(5*x[:-1]+7) % 16
    z = 32+rng.integers(16, size=n)
    a = np.stack([y, z, x[1:]], 1).reshape(-1)
    return np.stack([a, 64+a], 1).astype(np.uint8).tobytes()


def l1_tables(dictionary):
    pairs = {bytes.fromhex(h): 128+i for i, h in enumerate(dictionary)}
    decode = {i: bytes([i]) for i in range(128)}
    decode.update({v: k for k, v in pairs.items()})
    return pairs, decode


def l1_encode(raw, pairs):
    out = bytearray()
    i = 0
    while i < len(raw):
        c = pairs.get(raw[i:i+2])
        if c is None:
            out.append(raw[i])
            i += 1
        else:
            out.append(c)
            i += 2
    return bytes(out)


def l2_encode(ids, codes, pt, decode):
    out, segs = [], []
    i, n = 0, len(ids)
    while i < n:
        t = ids[i]
        c = codes.get((t, ids[i+1], ids[i+2])) if i+2 < n else None
        if c is not None:
            out.append(c)
            segs.append((i, i+3, (c,)))
            i += 3
            continue
        c = codes.get((t, ids[i+1])) if i+1 < n else None
        if c is not None:
            out.append(c)
            segs.append((i, i+2, (c,)))
            i += 2
            continue
        if t < 128:
            out.append(t)
            segs.append((i, i+1, (t,)))
        elif t in pt:
            out.append(pt[t])
            segs.append((i, i+1, (pt[t],)))
        else:
            piece = tuple(decode[t])
            out.extend(piece)
            segs.append((i, i+1, piece))
        i += 1
    return out, segs


def l2_decode(z, codes, pt, decode):
    invc = {c: p for p, c in codes.items()}
    invp = {v: t for t, v in pt.items()}
    buf = bytearray()
    for v in z:
        if v < 128:
            buf.append(v)
        elif v in invp:
            buf.extend(decode[invp[v]])
        else:
            for t in invc[v]:
                buf.extend(decode[t])
    return bytes(buf)


def tables(meta):
    codes = {tuple(e[:-1]): e[-1] for e in meta['codes']}
    pt = {t: v for t, v in meta['passthrough']}
    return codes, pt


def structure(name, cmeta):
    for tag in ('aligned', 'null'):
        m = cmeta['level2_'+tag]
        codes, pt = tables(m)
        require(len(codes) == 31, 'code count')
        require(sorted(codes.values()) == list(range(224, 255)), 'code ids')
        require(all(len(p) in (2, 3) and all(0 <= t < 255 for t in p) for p in codes), 'patterns')
        require(sorted(pt.values()) == list(range(128, 128+len(pt))), 'passthrough ids')
        require(all(t >= 128 for t in pt) and len(set(pt)) == len(pt), 'passthrough tokens')
        require(len(pt) == (48 if name == 'grammar' else 96), 'passthrough size')
        require(m['train_compression'] == m['train_z_tokens']/cmeta['train_tokens'], 'train ratio')
        require(m['test_compression'] == m['test_z_tokens']/cmeta['test_tokens'], 'test ratio')
        require(m['train_bytes_per_z'] == cmeta['train_bytes']/m['train_z_tokens'], 'train bpz')
        require(m['test_bytes_per_z'] == cmeta['test_bytes']/m['test_z_tokens'], 'test bpz')
        au = m['audit']
        require(all(au[k] is True for k in ('roundtrip_train', 'roundtrip_test',
                'idempotent_train', 'idempotent_test', 'online_ok')), 'audit flags')
        require(au['online_cuts'] == 103, 'cut count')
    ca, _ = tables(cmeta['level2_aligned'])
    cn, _ = tables(cmeta['level2_null'])
    require(len(set(ca) & set(cn)) == cmeta['level2_dictionary_overlap'], 'overlap')


# Exhaustive synthetic certificate over a 5-symbol alphabet, lengths 0..4.
syn_decode = {i: bytes([i]) for i in range(128)}
syn_decode.update({200: b'ab', 201: b'cd', 202: b'ef', 203: b'gh'})
syn_pairs = {b'ab': 200, b'cd': 201, b'ef': 202, b'gh': 203}
syn_codes = {(200, 201, 202): 224, (200, 201): 225, (201, 202): 226}
syn_pt = {200: 128, 201: 129}
alpha = (65, 200, 201, 202, 203)
streams = [()]
for _ in range(4):
    streams = [s+(t,) for s in streams for t in alpha]
count = 0
for s in streams:
    raw = b''.join(syn_decode[t] for t in s)
    z, segs = l2_encode(s, syn_codes, syn_pt, syn_decode)
    require(l2_decode(z, syn_codes, syn_pt, syn_decode) == raw, 'synthetic roundtrip')
    ids2 = list(l1_encode(raw, syn_pairs))
    require(ids2 == list(s), 'synthetic L1 canonical')
    z2, _ = l2_encode(ids2, syn_codes, syn_pt, syn_decode)
    require(z2 == z, 'synthetic idempotence')
    fmap = {a: (b, c) for a, b, c in segs}
    for k in range(1, len(s)+1):
        _, psegs = l2_encode(s[:k], syn_codes, syn_pt, syn_decode)
        require(sum(b-a for a, b, _ in psegs) == k, 'synthetic tiling')
        for a, b, c in psegs:
            if a+2 < k:
                require(fmap.get(a) == (b, c), 'synthetic online boundary')
    count += 1
require(count == 781, 'stream count')
print('Codec: exhaustive 781 synthetic streams, roundtrip + idempotence + online boundaries at every cut')

for name in ('grammar', 'cpython'):
    cmeta = doc['corpora'][name]
    structure(name, cmeta)
    pairs, decode = l1_tables(cmeta['dictionary'])
    if name == 'grammar':
        require(cmeta['dictionary'] == [bytes([i, i+64]).hex() for i in range(48)], 'digraphs')
        raws = {'train': grammar_bytes(480000, 2026), 'test': grammar_bytes(32768, 2027)}
    else:
        folder = Path('/usr/lib/python3.14')
        raws = {}
        for split in ('train', 'test'):
            content = b'\n'.join((folder/f).read_bytes() for f in cmeta[split+'_files'])
            raws[split] = bytes(min(b, 127) for b in content)
    for split in ('train', 'test'):
        raw = raws[split]
        require(hashlib.sha256(raw).hexdigest() == cmeta[split+'_sha256'], 'corpus drift')
        require(len(raw) == cmeta[split+'_bytes'], 'byte count')
        packed = l1_encode(raw, pairs)
        require(len(packed) == cmeta[split+'_tokens'], 'L1 token count')
        require(b''.join(decode[v] for v in packed) == raw, 'L1 roundtrip')
        if split == 'test':
            ids = list(packed)
            for tag in ('aligned', 'null'):
                codes, pt = tables(cmeta['level2_'+tag])
                z, _ = l2_encode(ids, codes, pt, decode)
                require(len(z) == cmeta['level2_'+tag]['test_z_tokens'], 'Z count')
                require(l2_decode(z, codes, pt, decode) == raw, 'L2 roundtrip')
                z2, _ = l2_encode(list(l1_encode(l2_decode(z, codes, pt, decode), pairs)),
                                  codes, pt, decode)
                require(z2 == z, 'L2 idempotence')
    print('Codec: %s dictionaries structural, train/test sha and L1 roundtrip, test L2 roundtrip both arms' % name)
print('Codec certificate complete')
