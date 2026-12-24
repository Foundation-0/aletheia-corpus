"""Build a minimal follow-up port from immutable primary code."""
from pathlib import Path
old = Path('../gpu.py').read_text()
a = old.index('def collect(')
b = old.index('def event(')
c = old.index('@torch.no_grad()\ndef diagnostics(')
old = old[:a]+old[b:c]
needle = 'put(qkv,changed,F.linear(norm(rows(x,changed),ln),w,b))'
if old.count(needle) != 1:
    raise ValueError('L0 patch')
old = old.replace(needle, 'put(qkv,changed,self.lookup[ids.gather(1,changed)])')
Path('port.py').write_text(old)
