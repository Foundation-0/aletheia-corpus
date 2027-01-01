"""Recompute every published row. Write checksums for the external verifier."""
root = input()
sealed = {line.split()[0] for line in open('cohort')}
def table(path):
    with open(root + "/" + path) as f:
        next(f)
        yield from (line.split() for line in f)

sizes = {}
seen = set()
for split, model, file, length, digest in table('payloads.tsv'):
    if (split, model, file) in seen:
        raise ValueError('duplicate payload')
    if model != 'wasm42' and digest not in sealed:
        raise ValueError('payload missing from pre-scoring manifest')
    seen.add((split, model, file))
    sizes[split, model] = sizes.get((split, model), 0) + int(length)

with open("votes.csv") as stream:
    _, _, _, *models = next(stream).strip().split(',')
    hits = {(s, m): 0 for s in ('test', 'val') for m in models}
    columns = {key:bytearray() for key in hits}
    rows = {s: [] for s in ('test', 'val')}
    for line in stream:
        split, row, label, *answers = line.strip().split(',')
        rows[split].append(int(row))
        for model, answer in zip(models, answers, strict=True):
            if not 0 <= int(answer) < 100:
                raise ValueError('class ID')
            columns[split, model].append(int(answer))
            hits[split, model] += (answer == label)

assert rows['test'] == list(range(10000))
assert len(rows['val']) == 5000 and rows['val'] == sorted(set(rows['val']))
checks = ['a60b3e0c484fbc3da1ea211af0cb0477cdee426b9dac7eb97bcce4df6fc88c2d  cohort']
for s, m, size, k, total, display, digest in table('scores.tsv'):
    n, correct, length = len(rows[s]), hits.pop((s,m)), sizes.pop((s,m))
    assert (int(total), int(k), int(size), display) == (n, correct, length, f'{correct/n:.2%}'), (s,m)
    assert digest in sealed, (s,m)
    file = f'pred-{len(checks)}'
    with open(file,'wb') as f:f.write(columns[s,m])
    checks.append(f'{digest}  {file}')
    print(f'{s:4} {m:12} {length:11,} B  {correct:5}/{n:<5}  {display}')
assert not hits and not sizes
with open('checks','w') as f: f.write('\n'.join(checks) + '\n')
