"""Read-only S7 audit. Run with HexODE/weights as the only argument."""
import hashlib
import math
from pathlib import Path
import struct
import sys


def check(ok, label):
    if not ok:
        raise ValueError(label)


def inspect(path):
    data = path.read_bytes()
    pos = 0

    def take(fmt):
        nonlocal pos
        row = struct.unpack_from('<'+fmt, data, pos)
        pos += struct.calcsize('<'+fmt)
        return row

    check(take('8sII') == (b'PDEC1\0\0\0', 4, 55), 'S7 format')
    cfg, fc = take('55i'), take('8f')
    check(cfg[37] == 144 and cfg[46] == 26 and cfg[50:] == (2, 4, 4, 1, 1), 'S7 flags')
    check(cfg[13:15] == (2, 4) and cfg[48] == 32, 'heads/group')
    weights = {}
    params = 0
    for i in range(cfg[37]):
        kind, rows, cols = take('3I')
        n = rows*cols
        params += n
        if kind == 1:
            scales = take(f'{rows}e')
            weights[i] = [scales[j//cols]*v for j, v in enumerate(take(f'{n}b'))]
        elif kind == 2:
            weights[i] = take(f'{n}e')
        elif kind == 3:
            pos += 2*((n+31)//32)+(n+1)//2  # skip NF4, no fake dequantization
        else:
            raise ValueError((kind, i))
    check(pos == len(data) == 129386 and params == 175841, 'EOF/parameter count')
    print(path.name, 'params', params, 'payload', pos-268-144*12, 'config', fmt(fc[:5]))
    print('signed omega/damping', fmt([w/(math.log1p(math.exp(g))+.0001)
                                       for w, g in zip(weights[22], weights[23])]))
    for i in (12, 13):
        check(len(weights[i]) == 144 and sum(x*x for x in weights[i]) > 0, 'DM')
    for offset in (37, 86):
        eta = [.2+.65/(1+math.exp(-x)) for x in weights[offset]]
        xi = [.25+math.log1p(math.exp(x)) for x in weights[offset+24]]
        print('stage', offset, 'eta', fmt([min(eta), max(eta)]),
              'b', fmt(weights[offset+23]), 'xi', fmt(xi))
        q, k = weights[offset+18], weights[offset+19]
        check(len(q) == len(k) == 8*80, 'QK shape')
        # First head, first two input coordinates, before attention scaling
        print('QTK', [sum(q[r*80+i]*k[r*80+j] for r in range(4))
                      for i in range(2) for j in range(2)])


def fmt(x):
    return ' '.join(f'{a:.6g}' for a in x)


if __name__ == '__main__':
    root = Path(sys.argv[1])
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        digest, name = line.split()
        path = root/name
        check(hashlib.sha256(path.read_bytes()).hexdigest() == digest, 'bundle hash')
        if 's8' not in name:
            inspect(path)
