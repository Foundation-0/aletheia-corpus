"""Corpus provenance and realised grammar oracle. NumPy for RNG and counts only."""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

root = Path(__file__).resolve().parents[2]
doc = json.loads((root/'STAGE1_VERDICT_3B.json').read_text())['KG-ML-3B']
corpora = doc['corpora']


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


def grammar(n, seed):
    rng = np.random.default_rng(seed)
    draws = rng.integers(8, size=n+1)
    inc = np.array([0, 0, 0, 0, 1, 1, 2, 3])[draws]
    x = (rng.integers(16)+inc.cumsum()) % 16
    y = 16+(5*x[:-1]+7) % 16
    z = 32+rng.integers(16, size=n)
    a = np.stack([y, z, x[1:]], 1).reshape(-1)
    return np.stack([a, 64+a], 1).astype(np.uint8).tobytes(), inc


for split, n, seed in (('train', 480000, 2026), ('test', 32768, 2027)):
    raw, inc = grammar(n, seed)
    require(hashlib.sha256(raw).hexdigest() == corpora['grammar'][split+'_sha256'], 'grammar drift')
    if split == 'test':
        for m in (16, 32):
            bits = 4*(n+n//m) + int(np.array([1, 2, 3, 3])[inc[1:]].sum())
            print('Grammar oracle', m, 'triples:', bits, 'bits,', Q(bits, 6*n), 'BPB on realised sample')

info = corpora['cpython']
folder = Path('/usr/lib/python3.14')
data = []
for split in ('train', 'test'):
    files = info[split+'_files']
    content = b'\n'.join((folder/f).read_bytes() for f in files)
    raw = bytes(min(b, 127) for b in content)
    require(hashlib.sha256(raw).hexdigest() == info[split+'_sha256'], 'cpython drift')
    require(sum(b >= 128 for b in content) == info['ascii_replacements'][split == 'test'], 'replacements')
    data.append(raw)
train, test = data
require(set(info['train_files']).isdisjoint(info['test_files']), 'file leakage')
for size in (96, 192):
    blocks = len(test)//size
    seen = sum(test[i*size:(i+1)*size] in train for i in range(blocks))
    print('CPython full', size, 'byte test blocks also present in train:', seen, '/', blocks)
print('Corpus provenance complete: grammar seeds 2026/2027, CPython disjoint files, ASCII projection')
