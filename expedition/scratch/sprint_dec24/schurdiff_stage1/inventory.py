"""Offline, deterministic inventory. Only prefixes are passed to generation."""
import hashlib
import json
from pathlib import Path

BASE = Path.home() / 'hf-releases/diffusion/open-dcoder-0.5b-exp'
MODEL = BASE / 'model'
ROOT = Path.home() / '.local/share/uv/python/cpython-3.12.16-linux-x86_64-gnu/lib/python3.12'
REV = 'd0d86d5b99960c05258bb1f8265dd91564dbac67'
WEIGHTS = '59c1a005f4b672bdd3bbdab6258b283dff3b87bab5cc4bbc0d479e8388f77b6e'
TOKENIZER = '4f3ead5ffbb2abfb9e51757b104af5174f59c994ff3b2ca715d344dc66ee1f4e'


def check(ok, label):
    if not ok:
        raise ValueError(label)


def digest(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def save(path, data):
    Path(path).write_text(json.dumps(data, sort_keys=True, allow_nan=False, separators=(',', ':'))+'\n')


def inventory():
    from tokenizers import Tokenizer
    check(json.loads((BASE/'upstream.json').read_text())['sha'] == REV, 'revision')
    check(digest(MODEL/'tokenizer.json') == TOKENIZER, 'tokenizer')
    tok = Tokenizer.from_file(str(MODEL/'tokenizer.json'))
    paths = [p.relative_to(ROOT) for p in ROOT.rglob('*.py')
             if not set(p.relative_to(ROOT).parts) & {'site-packages','test','tests','idle_test'}]
    rows, seen, eligible = [], set(), 0
    for path in sorted(paths, key=lambda p: hashlib.sha256(str(p).encode()).digest()):
        raw = (ROOT/path).read_bytes()
        try:
            code = raw.decode('utf-8')
        except UnicodeDecodeError:
            continue
        ids = tok.encode(code, add_special_tokens=False).ids
        if len(ids) < 256:
            continue
        eligible += 1
        mid = len(ids)//2
        target = tuple(ids[mid:mid+65])
        if target in seen:
            continue
        seen.add(target)
        rows.append(dict(path=str(path), sha256=hashlib.sha256(raw).hexdigest(), n=len(ids),
                         prefix=ids[mid-128:mid], target=target))
    print('eligible, unique targets', eligible, len(rows), flush=True)
    check((eligible, len(rows)) == (592,585), 'inventory drift')
    check(len(set(tuple(r['prefix']) for r in rows[:256]) &
              set(tuple(r['prefix']) for r in rows[320:576])) == 0, 'fit/test prefix overlap')
    save('inventory.json',rows)


if __name__ == '__main__':
    inventory()
