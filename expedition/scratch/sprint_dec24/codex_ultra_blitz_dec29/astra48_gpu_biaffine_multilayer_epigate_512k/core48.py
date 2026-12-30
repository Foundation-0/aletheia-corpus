"""Packed CUDA ledger ABI and bounded batches."""
import ctypes as C
from engine48 import *
lib=C.CDLL(str(Path('build/ledger48.so').resolve()))
lib.apply_events.argtypes=[C.c_void_p]*3+[C.c_int]*3+[C.c_void_p]
lib.apply_events.restype=None
def ptrs(*tensors):
    check(all(x.is_contiguous() and x.is_cuda for x in tensors),'device layout')
    return [x.data_ptr() for x in tensors]
def scan(state,events,mode=2):
    b,n,width=events.shape
    check(width==5 and state.shape==(b,640) and state.dtype==torch.uint8 and events.dtype==torch.int64 and mode in range(3),'ledger')
    out=torch.empty(b,n,2,device='cuda',dtype=torch.int64)
    lib.apply_events(*ptrs(state,events,out),b,n,mode,torch.cuda.current_stream().cuda_stream)
    return out
def empty(b):return torch.zeros(b,640,device='cuda',dtype=torch.uint8)
def infer(enc,params,ss,fixed=False,save=False):
    inputs=prep(ss,enc.encode(ss),96 if fixed else None,40 if fixed else None)
    return classify(enc,params,tuple(cuda(a) for a in inputs),save=save)
