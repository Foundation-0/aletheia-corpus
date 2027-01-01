"""Extract the two byte fields in the official archive without executing pickle."""
def records(root, part, labeled=True):
    n = 50000 if part == 'train' else 10000
    with open(root + '/' + part, 'rb') as f:
        raw = f.read()
    size = 3072 * n
    start = raw.index(b'T' + size.to_bytes(4, 'little')) + 5
    x = memoryview(raw)[start:start+size]
    if len(x) != size:
        raise ValueError('image data length')
    if not labeled:
        return x

    p = raw.index(b'U\x0bfine_labels')
    p = raw.index(b'(K', p, p+64)
    y = bytearray()
    for _ in range(n//1000):
        block = raw[p:p+2002]
        if block[0] != 40 or block[1:-1:2] != b'K'*1000 or block[-1] != 101:
            raise ValueError('fine label format')
        y.extend(block[2:-1:2])
        p += 2002
    if any(y.count(c) != n//100 for c in range(100)):
        raise ValueError('class counts')
    return x, y


def holdout(y):
    left = [50]*100
    ids = set()
    for i in reversed(range(len(y))):
        if left[y[i]]:
            ids.add(i)
            left[y[i]] -= 1
    return ids


action, path = input(), input()
if action == 'score':
    root = open('.dataset').read().rstrip('\n')
    with open(path, 'rb') as f:
        pred = f.read()
    if open('.split').read().strip() == 'val':
        _, y = records(root, 'train')
        ids = holdout(y)
        y = bytes(v for i, v in enumerate(y) if i in ids)
    else:
        _, y = records(root, 'test')
    if max(pred, default=0) >= 100:
        raise ValueError('predictions must be fine class IDs, one byte per image')
    correct = sum(a == b for a, b in zip(pred, y, strict=True))
    print(f'{correct:,} / {len(y):,} = {correct/len(y):.2%}')
elif action in ('test', 'val'):
    x, y = records(path, 'train')
    ids = holdout(y) if action == 'val' else set()
    query = None if ids else records(path, 'test', labeled=False)
    with open('train.x', 'xb') as train, open('query.x', 'xb') as test:
        for i in range(len(y)):
            (test if i in ids else train).write(x[3072*i:3072*(i+1)])
        if query is not None:
            test.write(query)
    with open('train.y', 'xb') as f:
        f.write(bytes(v for i, v in enumerate(y) if i not in ids))
    with open('.dataset', 'x') as f:
        print(path, file=f)
    with open('.split', 'x') as f:
        print(action, file=f)
else:
    raise SystemExit('expected test, val or score')
