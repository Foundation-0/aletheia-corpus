"""Exercise HEAD's NumPy routines without loading the MLX or torch backends."""
import ast, math, random
from pathlib import Path
import numpy as np

def load(file, name):
    src = Path("audit/HKV/src", file).read_text()
    tree = ast.parse(src)
    tree.body = [s for s in tree.body if
        isinstance(s, ast.FunctionDef) and s.name in ("_fp16_scale_ceil", name)
        or isinstance(s, ast.Assign) and getattr(s.targets[0], "id", "").startswith("_FP16_MIN_POS")]
    ns = dict(np=np)
    exec(compile(tree, file, "exec"), ns)
    return ns

rng = random.Random(20261226)
am = np.array([math.exp(rng.uniform(math.log(1e-3), math.log(10))) for _ in range(2000)], np.float32)
l4 = load("palimpsest/mlx_x0/l4_archive.py", "_compute_sound_box_bounds")
mla = load("horizonkv/torch_mla.py", "_compute_box_bounds")
old = (am / 127).astype(np.float16)
new = l4["_fp16_scale_ceil"](am)
bad = [int(np.sum(127 * v.astype(np.float32) < am)) for v in (old,new)]
example = l4["_fp16_scale_ceil"](np.array([0.126], np.float32)).view(np.uint16).item()
print("L4 scale underestimates per 2000 (audit formula, HEAD)",bad,hex(example))
if bad != [999,0] or example != 0x1411: raise ValueError(bad)
s = np.repeat(np.arange(0x2000,0x4800,13,dtype=np.uint16).view(np.float16),4)
k = np.tile([17,53,97,113],len(s)//4).astype(np.float32)
amax = 126*s.astype(np.float32)
bs = (amax/126.5).astype(np.float16)
bs = np.where(bs.astype(np.float32)*126.5 < amax,np.nextafter(bs,np.float16(np.inf)),bs).astype(np.float32)
x = np.nextafter(k*bs,np.float32(np.inf))
lost = np.ceil(x*(1/bs))*bs < x
i = np.flatnonzero(lost)[0]
print('MLA audit formula',lost.sum(),len(x),hex(bs[i].astype(np.float16).view(np.uint16).item()),hex(x[i].view(np.uint32).item()))
if (lost.sum(),len(x)) != (261,3152): raise ValueError()
# The audit extremes need not be int8 * fp16. Feed them directly at the min/max stage.
lines = Path("audit/HKV/src/horizonkv/torch_mla.py").read_text().splitlines()
ns = dict(mla,xmin=-np.column_stack((x,amax)).astype(np.float64))
ns['xmax'] = -ns['xmin']
exec("def replay(xmin,xmax):\n"+"\n".join(lines[424:465]),ns)
lo,hi,scale = ns['replay'](ns['xmin'],ns['xmax'])
if np.any(hi*scale.astype(np.float32)[:,None]<ns['xmax']) or np.any(lo*scale.astype(np.float32)[:,None]>ns['xmin']): raise ValueError()
print('MLA HEAD at extrema: 0/3152 missed')
# Also call both full functions on representable keys.
a = np.stack([k, k*0+126],1).astype(np.int8)
q = np.stack([a,-a],1)
sc = np.stack([s,bs.astype(np.float16)],1)
keys = q*sc.astype(np.float32)[:,:,None]
for fn in (mla['_compute_box_bounds'],l4['_compute_sound_box_bounds']):
    lo,hi,scale = fn(q,sc)
    if np.any(hi*scale.astype(np.float32)[:,None]<keys.max(1)) or np.any(lo*scale.astype(np.float32)[:,None]>keys.min(1)): raise ValueError()
    print(fn.__name__,'0/3152 missed on packed inputs')
