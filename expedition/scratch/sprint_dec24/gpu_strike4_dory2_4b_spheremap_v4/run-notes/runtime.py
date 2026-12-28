from pathlib import Path
import os
v=Path(os.environ['PREVIOUS'])
p=Path('src/dory_lut4_v4.py')
t=(v/'dory_lut4.py').read_text()
t=t[:t.index('GAUSSIAN =')]+'''
import ctypes as ct
from functools import lru_cache
import subprocess
import tempfile

@lru_cache(None)
def library():
    # Compile from the adjacent source. Never load a shared object from the release.
    with tempfile.TemporaryDirectory() as td:
        dest=Path(td)/"project.so"
        subprocess.run(["nvcc","-std=c++17","-arch=sm_86","-O3","--shared",
                        "-Xcompiler=-fPIC,-Wall,-Wextra,-Werror","-Werror","all-warnings",
                        str(Path(__file__).with_name("project.cu")),"-o",str(dest)],check=True)
        lib=ct.CDLL(str(dest))
        lib.launch.argtypes=[ct.c_void_p]*6+[ct.c_size_t,ct.c_size_t,ct.c_int,ct.c_void_p]
        lib.launch.restype=ct.c_int
        return lib

def fused(x,layer,raw=False):
    x=x.contiguous()
    n,k=layer.out_features,layer.in_features
    if x.numel()!=k or x.dtype!=torch.bfloat16 or not x.is_cuda:
        raise ValueError("Expected one BF16 device vector")
    mode=2 if layer.signs is None else int(raw)
    y=x.new_empty((*x.shape[:-1],n),dtype=torch.float32 if raw and mode==1 else x.dtype)
    args=(x,layer.signs,layer.data,layer.scales,layer.levels,y)
    with torch.cuda.device(x.device):
        rc=library().launch(*(a.data_ptr() if a is not None else None for a in args),
                            n,k,mode,torch.cuda.current_stream(x.device).cuda_stream)
    if rc:
        raise RuntimeError(f"Device launch error {rc}")
    return y

'''+t[t.index('try:\n    import triton'):]
t=t[:t.index('    # Adapted')]+t[t.index('    @triton.jit\n    def _expand'):]
t=t.replace('Gaussian','adaptive')
t=t[:t.index('        self.fused =')]+'''        self.fused = (accelerated and data.is_cuda and dtype==torch.bfloat16
                      and torch.cuda.get_device_capability(data.device)==(8,6))
'''+t[t.index('\n    def rows'):]
t=t[:t.index('            y = x.new_empty')]+'''            y = fused(x,self)
'''+t[t.index('        else:\n            tile'):]
t=t[:t.index('    pins = set')]+'''    pins = set(recipe["w8"])
    books = recipe["books"]
'''+t[t.index('    seeds = recipe'):]
t=t.replace('if seeds != expected','if not pins <= set(projections) or set(books)!=set(expected) or seeds != expected')
t=t[:t.index("        levels = fetch")]+'''        key = fetch('lut4.digest',(32,),torch.uint8)
        msg=json.dumps(books,sort_keys=True,separators=(',',':')).encode()
        if bytes(key.tolist())!=hashlib.sha256(msg).digest():
            raise ValueError("Centroid digest mismatch")
'''+t[t.index('        for name, p in list'):]

t=t.replace('            if pinned:\n','''            levels=torch.tensor([0.] if pinned else books[path],dtype=torch.float16)
            if not pinned and (levels.shape!=(16,) or not levels.isfinite().all()
                               or not (levels[1:]>levels[:-1]).all()):
                raise ValueError("Invalid centroids")
            levels=levels.to(device)
            if pinned:
''')
p.write_text(t)
