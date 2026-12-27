"""Scalar CPU replay of source expressions, including hypothetical signed wrap."""
import ast, ctypes, math, struct
from pathlib import Path
from types import SimpleNamespace as S
src = Path('audit/KataGo_Transformer/src/train/mxfp8_kernels.py').read_text()
fn = next(f for f in ast.parse(src).body if getattr(f,'name',None)=='_amax_to_e8m0_and_inv')
_,v,cast,e,inv,ret = fn.body
if 'tl.int32' not in ast.unparse(cast) or 'w * inv_r' not in src.splitlines()[77]: raise ValueError()
tl = S(minimum=min,maximum=max)
def expr(node):
    return compile(ast.Expression(node),'<helper>','eval')
scale,recip = expr(e.value),expr(inv.value.func.value)
def replay(bits):
    e8 = eval(scale,dict(bits=bits,tl=tl))
    return e8,eval(recip,dict(e8=e8))
class Signed(int):
    def __add__(self,x):
        return ctypes.c_int32(int(self)+x).value
def f32(x):
    return struct.unpack('f',struct.pack('f',x))[0]
def bits(x):
    return struct.unpack('I',struct.pack('f',x))[0]
def asfloat(b):
    return struct.unpack('f',struct.pack('I',b))[0]
vexp = expr(v.value)
def scaled(x):
    return bits(f32(eval(vexp,dict(tl=tl,amax=x))))
inf = replay(Signed(scaled(math.inf)))
nan = replay(Signed(0x7fc00000))
print('infinity',inf,'finite product',asfloat(inf[1])*2**126,'infinite product',asfloat(inf[1])*math.inf)
print('conditional raw NaN with signed wrap',nan,'finite product',asfloat(nan[1])*1)
if inf!=(254,0) or nan!=(1,0x7e800000): raise ValueError()
lo,hi = [scaled(x) for x in (0,asfloat(0x7f7fffff))]
print('finite endpoints',replay(lo),replay(hi))
if replay(hi)[0] >=253 or hi+0x7fffff>=2**31: raise ValueError()
# Every exponent transition in the interval.
for i in range(79,248):
    for d in (-1,0,1):
        b=(i<<23)+d
        if lo<=b<=hi and replay(Signed(b))!=replay(b): raise ValueError()
