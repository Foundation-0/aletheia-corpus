"""Independent replay from the mathematical recipe, Kang's data and the certificate."""
import ctypes as ct
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return sha256(raw).hexdigest()

def square(h):
    # Each coefficient is at most S^2. One base-2^256 digit per coefficient.
    n = len(h)
    require(min(h) >= 0 and 0 < sum(h)**2 < 1 << 256, 'packing')
    lib = ct.CDLL('libgmp.so.10')
    require(sys.byteorder == 'little' and ct.c_int.in_dll(lib,'__gmp_bits_per_limb').value == 64, 'limbs')
    sqr = lib.__gmpn_sqr
    ptr = ct.POINTER(ct.c_uint64)
    sqr.argtypes = (ptr, ptr, ct.c_long)
    sqr.restype = None
    packed = (ct.c_uint64 * (4*n)).from_buffer_copy(b''.join(x.to_bytes(32,'little') for x in h))
    out = (ct.c_uint64 * (8*n))()
    used = 4*n
    while packed[used-1] == 0:
        used -= 1
    sqr(out, packed, used)
    raw = memoryview(out).cast('B')
    require(not any(raw[-32:]), 'overflow')
    return [int.from_bytes(raw[j:j+32],'little') for j in range(0,len(raw)-32,32)]

def score(h, peak, index, mass):
    n = len(h)
    require(all(type(x) is int and x >= 0 for x in h) and sum(h)==mass, 'weights')
    require(F(2*n,mass)*sum(h)*F(1,2*n)==1, 'integral')
    c = square(h)
    require(len(c)==2*n-1 and sum(c)==mass**2, 'total')
    m = max(c)
    require(m==peak and c.count(m)==1 and c.index(m)==index, 'peak')
    direct = sum(h[i]*h[index-i] for i in range(max(0,index-n+1),min(n,index+1)))
    require(direct==m, 'direct')
    print('N S min count M k',n,mass,min(h),len(c),m,index)
    return F(2*n*m,mass**2)

def decimal(x):
    v = x.numerator*10**36//x.denominator
    return f'{v//10**36}.{v%10**36:036d}'

require(square([2,0,5,0])==[4,0,20,0,25,0,0], 'control')
w = Path(sys.argv[1]).read_bytes().replace(b'\r\n',b'\n')
require(digest(w)=='1a95b6b204ae61634c749944ced10ccb40c1238b0737e5a3df26c1811727b815','seed')
blob = Path(sys.argv[2]).read_bytes()
require(digest(blob)=='501e3163689582f7b949842fbae83fce402efc9b753408fb53efdcb749112293','certificate')
p = json.loads(blob)['peak']
a = list(map(int,w.splitlines()[1:]))
require(len(a)==524288,'length')
kang = score(a,12075591165117175014653223584509726,402606,91795866939857498164)
require(kang==F(791385942597119181760313660834429403136,526655074202501425277981056443328960681),'Kang')
require(len(p['patch'])==len(dict(p['patch']))==63,'edits')
for j,change in p['patch']:
    require(0<=j<len(a),'index')
    a[j]+=change
require(min(a)>=0 and p['tilt']==1138384 and p['split']==124428063,'parameters')
b=[]
for i,x in enumerate(a):
    q,r=divmod(x*(10**23+i*p['tilt']),10**23)
    b.append(q+int(2*r>=10**23))
score(b,p['parent_peak'],517230,p['parent_mass'])
D=10**14
h=[x*(D+sign*p['split']) for x in b for sign in (1,-1)]
require(sum(h)==2*D*sum(b),'split mass')
v=score(h,p['maximum'],p['index'],p['mass'])
require(str(v)==p['ratio'],'fraction')
wright=F(2*33554432*49570835509987423779223685817910293774,47051344014854066605752**2)
require(wright==F(17326262805240190958907751860067034734788608,11530359237521581226838243521375608032288987),'Wright')
require(v<F('1.502664611731')<kang<F('1.502664611739461674')<wright<F('1.502664613332934035'),'ordering')
for key,x in [('ratio',v),('Kang gap',kang-v),('Wright gap',wright-v)]:
    print(key,x,decimal(x))
print('SHA256',digest(str(v).encode('ascii')))
