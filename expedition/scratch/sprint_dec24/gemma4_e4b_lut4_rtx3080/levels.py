import math,struct
def normal_levels():
    x=[(i-7.5)/3 for i in range(16)]
    def pdf(v): return math.exp(-v*v/2)/math.sqrt(2*math.pi)
    def cdf(v): return math.erfc(-v/math.sqrt(2))/2
    for _ in range(5000):
        bounds=[-math.inf]+[(a+b)/2 for a,b in zip(x,x[1:])]+[math.inf]
        new=[(pdf(a)-pdf(b))/(cdf(b)-cdf(a)) for a,b in zip(bounds,bounds[1:])]
        if max(abs(a-b) for a,b in zip(x,new))<1e-13: break
        x=new
    else: raise RuntimeError('centroid convergence')
    return struct.unpack('<16e',struct.pack('<16e',*new))
if __name__=='__main__':
    print(normal_levels())
    b=struct.pack('<8e',*normal_levels()[8:])
    print([hex(t) for t in struct.unpack('<4I',b[::2]+b[1::2])])
