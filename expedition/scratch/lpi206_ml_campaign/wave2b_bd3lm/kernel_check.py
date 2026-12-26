import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from runtime import *
def main():
    lib=ctypes.CDLL(str(D/sys.argv[1]))
    lib.packed.argtypes=[ctypes.c_void_p]*4+[ctypes.c_int]*4
    lib.packed.restype=None
    count=0
    max_error=0.
    for bits in (4,8):
        for k,n in ((128,16),(1024,32),(2048,48),(3072,64)):
            g=32 if bits==4 else 128
            c=torch.randint(0,256,(n,k*bits//8),dtype=torch.uint8)
            if bits==8:
                c=c.view(torch.int8)
            s=torch.rand(n,k//g).half()*.01
            lin=Linear(c,s,lib)
            w=unpack(c,s)
            for m in (1,2,3,6,7,8,9,15,16,17,31,32,64):
                x=torch.randn(m,k)
                y=lin(x)
                expected=x@w.T
                torch.testing.assert_close(y,expected,rtol=5e-4,atol=5e-4)
                max_error=max(max_error,float((y-expected).abs().max()))
                count+=1
    x=torch.randn(19,1024)
    restored=hadamard(hadamard(x))
    torch.testing.assert_close(restored,x,rtol=1e-5,atol=1e-5)
    print(json.dumps(dict(cases=count,max_error=max_error,hadamard_roundtrip=float((x-restored).abs().max()))))
if __name__=='__main__':
    with torch.inference_mode():
        main()
