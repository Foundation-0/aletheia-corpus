"""Pinned local WikiText-2 and independent, query-only recall trials."""
import hashlib
import io
import itertools
from pathlib import Path
import re
import torch

ROOT = Path('[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/'
            'snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1')
HASHES = {
    'train': 'e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7',
    'validation': '204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c',
    'test': '5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91',
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def articles(rows):
    docs = []
    for i, text in enumerate(rows):
        if (0 < i < len(rows)-1 and not rows[i-1] and not rows[i+1]
                and re.fullmatch(r'= [^=].*? =', text.strip())):
            docs.append([text.strip().casefold(), []])
        elif text:
            require(bool(docs), 'unassigned article content')
            docs[-1][1].append(text)
    return [(title, ''.join(body).encode('utf-8')) for title, body in docs]


def tensorize(rows):
    return torch.frombuffer(bytearray(b''.join(rows)), dtype=torch.uint8).view(len(rows), -1)


def corpus():
    import pyarrow.parquet as pq
    docs, proof, titles, bodies = {}, {}, {}, {}
    for split, expected in HASHES.items():
        path = ROOT / f'{split}-00000-of-00001.parquet'
        raw = path.read_bytes()
        require(digest(raw) == expected, f'bad corpus hash {split}')
        rows = pq.read_table(io.BytesIO(raw), columns=['text'], use_threads=False)['text'].to_pylist()
        items = articles(rows)
        docs[split] = [body for _, body in items]
        titles[split] = {title for title, _ in items}
        ids = [digest(b' '.join(body.lower().split())) for _, body in items]
        bodies[split] = set(ids)
        require(len(items) == len(titles[split]) == len(bodies[split]) ==
                (600 if split == 'train' else 60), f'bad article split {split}')
        proof[split] = dict(path=str(path), sha256=expected, rows=len(rows),
                            documents=len(items), body_bytes=sum(map(len, docs[split])),
                            ordered_body_ids_sha256=digest('\n'.join(ids).encode()))
    pairs = {}
    for a, b in itertools.combinations(HASHES, 2):
        counts = dict(titles=len(titles[a] & titles[b]), bodies=len(bodies[a] & bodies[b]))
        require(not any(counts.values()), 'overlapping articles')
        pairs[a+'_'+b] = counts
    # A 128-byte match contains a complete aligned 64-byte half of a training target.
    # Include the preceding context byte by also indexing offset zero.
    train = [b[i:i+129] for b in docs['train'] for i in range(0, len(b)-128, 128)]
    anchors = {b[i:i+64] for b in train for i in (0, 1, 64, 65)}
    held = {b[i:i+64] for split in ('validation', 'test') for b in docs[split]
            for i in range(len(b)-63) if b[i:i+64] in anchors}
    clean = [b for b in train if not any(b[i:i+64] in held for i in (0, 1, 64, 65))]
    val = [b[(len(b)-2049)//2: (len(b)-2049)//2+2049] for b in docs['validation']]
    require(all(len(b) == 2049 for b in val) and len(clean) > 60000, 'insufficient data')
    proof.update(overlap=pairs, excluded=len(train)-len(clean), train_windows=len(clean),
                 train_windows_sha256=digest(b''.join(clean)), validation_windows=len(val),
                 validation_windows_sha256=digest(b''.join(val)))
    return tensorize(clean), tensorize(val), proof


def generator(seed):
    return torch.Generator(device='cpu').manual_seed(seed)


def lm_stream(train, seed, steps, batch):
    """Same random row IDs for each policy. Extend in fixed chunks for timed growth."""
    ids = torch.randint(len(train), (steps, batch), generator=generator(seed))
    return train[ids].long()


# Q8 element 4*sign + axis, axes 0,1,2,3 = 1,i,j,k.
def multiply(a, b):
    i, j = a % 4, b % 4
    sign = (a // 4) ^ (b // 4) ^ int(bool(i and j) and (j-i) % 3 != 1)
    return 4 * sign + (i ^ j)


FACTORS = torch.tensor([[next(b for b in range(8) if multiply(a,b) == c)
                         for a in range(8)] for c in range(8)])


def recall(seed, rows, length, stress):
    """Four bindings in the first 16 slots, four independent lookups at the far end."""
    require(length >= 32, 'recall length')
    g = generator(seed)

    def draw(k, n=4):
        return torch.randint(k, (rows, n), generator=g)

    def perm(k):
        return torch.rand(rows, k, generator=g).argsort(1)[:, :4]

    data = draw(16, length) + 96
    values = draw(16)
    order = perm(4)
    # Two different, noncommuting factorizations of the same product in Q8.
    if stress:
        keys = torch.tensor([1, 2, 3, 5, 6, 7])[perm(6)]
        axes = keys % 4
        a = (axes + draw(2)) % 3 + 1 + 4 * draw(2)
        b = FACTORS[keys, a]
        qa = (axes + ((a % 4 - axes) % 3 == 1).long()) % 3 + 1 + 4 * draw(2)
        qb = FACTORS[keys, qa]
        first, second = a + 40, b + 40
        q1, q2 = qa + 40, qb + 40
    else:
        keys = perm(32)
        first, second = keys, torch.full_like(keys, 32)
        q1, q2 = first, second
    mem = data[:, :16].view(rows, 4, 4)
    mem[:] = torch.stack((torch.full_like(keys, 50 + int(stress)), first, second, 64 + values), -1)
    probes = data[:, -16:].view(rows, 4, 4)
    probes[:, :, 0] = 52 + int(stress)
    probes[:, :, 1] = q1.gather(1, order)
    probes[:, :, 2] = q2.gather(1, order)
    probes[:, :, 3] = 54
    targets = values.gather(1, order)
    scrambled = data.clone()
    scrambled[:, 3:16:4] = 64 + values.gather(1, perm(4))
    return data, targets, scrambled, draw(16)


def table_ids(rows):
    """Identify a table independently of row order, query order, Q8 factors and filler."""
    for row in rows[:, :16].tolist():
        stress = row[0] == 51
        pairs = []
        for j in range(0,16,4):
            a,b,v = row[j+1:j+4]
            key = multiply(a-40,b-40) + 32 if stress else a
            pairs.append((key,v))
        yield bytes(item for pair in sorted(pairs) for item in pair)


def recall_holdout(train_ids, seed, lengths, size):
    seen = set(table_ids(train_ids.flatten(0,1)))
    result = {}
    for stress in (False,True):
        for n in lengths:
            pool = recall(seed+40000+n+stress*10000, 2*size, n, stress)
            take, tables = [], []
            for i, key in enumerate(table_ids(pool[0])):
                if key in seen:
                    continue
                seen.add(key)
                tables.append(key)
                take.append(i)
                if len(take) == size:
                    break
            require(len(take) == size, 'insufficient unseen tables')
            proof = dict(table_sha256=digest(b''.join(tables)), excluded=take[-1]+1-size)
            result[stress,n] = (tuple(x[take] for x in pool),proof)
    return result
