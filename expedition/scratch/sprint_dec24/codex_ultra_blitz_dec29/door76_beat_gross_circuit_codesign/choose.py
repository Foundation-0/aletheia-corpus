"""Reconstruct selected schedules with the pinned SAT implementation.

Use --write to update the selected files. Default mode compares bytes.
"""
import json
from pathlib import Path
import sys

from gross_orders import expand
from relax import variations
from schedule import search


def emit(folder, name, payload):
    target = Path('results', folder, name + '.json')
    if sys.argv[1:] == ['--write']:
        target.write_bytes(payload)
    elif target.read_bytes() != payload:
        raise ValueError('Reconstruction differs at ' + str(target))


def put(name, order):
    emit('schedules', name, (json.dumps(order, separators=(',', ':')) + '\n').encode())


def prepare():
    name = '144-12-12'
    for folder in ('codes', 'planar'):
        root = Path('results', folder)
        emit(folder, name + '-r', (root / (name + '.json')).read_bytes())
    put(name + '-r', dict(ticks=expand([2, 3, 4, 6, 5, 0], [4, 3, 2, 0, 1, 5]), lift=72))
    for s, tag in [('144-18-10', (0, 21, 2)), ('150-30-11', (0, 10, 2)), ('160-32-10', (0, 17, 2))]:
        put(s, next(order for k, order in variations(s) if k == tag))
    for s, seed in [('132-2-14', 105), ('140-20-9', 71)]:
        put(s, next(search(s, 1, 1, seed=seed)))
    for code in sorted(Path('results/sweep').glob('*.code.json')):
        s = code.name.split('.')[0]
        for folder, suffix in [('codes', 'code'), ('schedules', 'schedule'), ('planar', 'planar')]:
            emit(folder, s, (code.parent / (s + '.' + suffix + '.json')).read_bytes())
    print('Selected schedules and sweep exports match')


if __name__ == '__main__':
    prepare()
