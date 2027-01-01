"""Read, create and verify sha256sum manifests of ordinary private files."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path


def digest(file):
    p=Path(file)
    assert p.is_file() and not p.is_symlink(),p
    with p.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def read_manifest(path):
    out={}
    for line in Path(path).read_text().splitlines():
        value,name=line.split('  ',1)
        assert len(value)==64 and name not in out and not Path(name).is_absolute() and '..' not in Path(name).parts
        out[name]=value
    return out


def compute(names):
    ordered=sorted(set(str(n) for n in names))
    with ThreadPoolExecutor(6) as pool:
        values=list(pool.map(digest,ordered))
    return dict(zip(ordered,values))


def verify(path,allow_missing_caches=False):
    expected=read_manifest(path)
    present=[]
    for name in expected:
        if allow_missing_caches and not Path(name).exists() and Path(name).parts[0] in ['cache','fusion_cache','spatial_cache']:
            continue
        present.append(name)
    found=compute(present)
    for name,value in found.items():
        assert value==expected[name],name
    return set(expected)-set(found)


def write(path,files):
    values=compute(files)
    Path(path).write_text(''.join(f'{value}  {name}\n' for name,value in values.items()))
    return values
