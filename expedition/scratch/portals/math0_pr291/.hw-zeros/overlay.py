import os
from pathlib import Path
warm = Path(os.environ["K"])
overlay = Path(os.environ["Z"])/"lib"
stage = Path(os.environ["P"])/".hw-parity"
modules = (stage/"modules").read_text().splitlines()
assert len(modules)==len(set(modules))==1405
for mod in modules:
    assert (stage/mod).read_bytes()==(warm/mod).read_bytes(), mod
n = 0
for f in (stage/"lib/OAI").rglob("*"):
    if not f.is_file() or f.name.endswith('.hash'): continue
    rel = f.relative_to(stage/"lib")
    cached = warm/".lake/build/lib/lean"/rel
    if cached.exists():
        assert f.read_bytes()==cached.read_bytes(), rel
        f=cached
        n+=int(f.suffix=='.olean')
    out = overlay/rel
    out.parent.mkdir(exist_ok=True,parents=True)
    if out.is_symlink(): assert out.readlink()==f
    else: out.symlink_to(f)
print(f"{n} OAI oleans directly from the pinned warm cache, {len(modules)-n} from its verified parity overlay")
