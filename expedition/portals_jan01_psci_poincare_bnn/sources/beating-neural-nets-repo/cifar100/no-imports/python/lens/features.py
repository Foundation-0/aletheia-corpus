def repeated(n):
    return ((1<<(64*n))-1)//((1<<64)-1)


def packed8(raw):
    slots = bytearray(len(raw)*8)
    slots[::8] = raw
    return int.from_bytes(slots,'little')


def packed16(raw):
    slots = bytearray(len(raw)*4)
    slots[::8],slots[1::8] = raw[::2],raw[1::2]
    return int.from_bytes(slots,'little')


def saturate(size,shift,bits=64):
    b,m = bits-1,bits//8
    low = ((1<<(bits*size))-1)//((1<<bits)-1)
    top = low<<b
    hi = 255<<shift
    limit = hi*low
    bias = low*((128<<shift)+(1<<shift)//2)+top
    word = (1<<b)-1
    def clip(a):
        raw = a+bias
        keep = (raw&top)>>b
        saturate = ((raw-limit)&top)>>b
        v = (raw & ((keep-saturate)*word)) | (saturate*hi)
        return (v>>shift).to_bytes(size*m,'little')[::m]
    return clip


# The raw integer is a linear combination of the lane powers, so all
# operations before clipping are exact even if a temporary lane overflows.
def matrix(rows, lane, pack, zero):
    wide = [pack(row)-zero*lane for row in rows]
    adjust = zero*sum(wide)
    return wide,adjust


def product(rows, wide, adjust):
    return [sum(map(int.__mul__,r,wide))-adjust for r in rows]


sqlo = bytes((i*i)%256 for i in range(-128,128))
sqhi = bytes((i*i)//256 for i in range(-128,128))
def energy(v):
    return sum(v.translate(sqlo))+256*sum(v.translate(sqhi))


def uchar(p):
    return min(255,max(0,p+128))


def ratio(a,n):
    return (2*a+n)//(2*n)


remaps = {}
def denoise(v):
    norm = int((energy(v)*256)**.5+.5) or 1
    if norm not in remaps:
        remaps[norm] = bytes(uchar(ratio(127*i*16,norm)) for i in range(-128,128))
    return v.translate(remaps[norm])


def read_short(f,n):
    return [int.from_bytes(f.read(2),'little',signed=True) for _ in range(n)]


def write_short(x):
    return b''.join(v.to_bytes(2,'little',signed=True) for v in x)
# Resize in two passes. Integer weights make both answers reproducible.
def rounded(a,d):
    return (2*a+d)//(2*d)


def tap(i,s):
    j,v = divmod(32*(2*i+1)-s,2*s)
    h,den = [],2*s
    for k in (-1,0,1,2):
        u = abs(v-k*den)
        top = 5*u**3-9*u*u*den+4*den**3 if u<=den else -3*u**3+15*u*u*den-24*u*den*den+12*den**3
        h.append(rounded(64*top,den**3))
    h[1+(v>s)] += 256-sum(h)
    return [(min(31,max(0,j+k)),a)for k,a in zip((-1,0,1,2),h)]


def widen(image):
    b = bytearray(4*len(image))
    b[::4] = image
    return int.from_bytes(b,'little')


renderers = {}
def renderer(s):
    if s==32:return lambda b:b
    if s in renderers:return renderers[s]
    table = [tap(i,s) for i in range(s)]
    col,row = saturate(96,8,32),saturate(s,8,32)
    u = ((1<<(32*96))-1)//4294967295
    v = ((1<<(32*s))-1)//4294967295
    def enlarge(raw):
        columns = [widen(raw[i::32])for i in range(32)]
        p = bytearray(s*96)
        for i,taps in enumerate(table):
            p[i::s] = col(sum(a*columns[j]for j,a in taps)-32768*u)
        groups = []
        for c in range(3):
            rows = [widen(p[y*s:(y+1)*s])for y in range(c*32,c*32+32)]
            groups.extend(row(sum(a*rows[j] for j,a in taps)-32768*v) for taps in table)
        return b''.join(groups)
    renderers[s] = enlarge
    return enlarge


# The layout of every packed image is little-endian row-major.
def image_math(size):
    low = ((1<<(16*size*size))-1)//65535
    limit = 65535*low
    pivot = low<<15
    mid = low<<14
    def slide(x,d):
        return ((x<<(16*d))&limit)if d>0 else x>>(-16*d)
    def greater(x,y):
        return ((pivot+x-y)&pivot)>>15
    def maximum(x,y):
        return y^((x^y)&(65535*greater(x,y)))
    def gap(x,y):
        a=mid+x-y
        m=((a&mid)>>14)*65535
        return ((a&m)|((pivot-a)&(limit^m)))-mid
    def blur(x,d):
        return 2*x+slide(x,d)+slide(x,-d)
    def scaled(p,q):
        return ((p&limit)>>q).to_bytes(2*size*size,'little')[::2]
    def plane(p):
        b=bytearray(2*len(p));b[::2]=p
        return int.from_bytes(b,'little')
    return low,slide,maximum,gap,blur,scaled,plane


DIRECTIONS = ((1,0),(2,1),(1,1),(1,2),(0,1),(-1,2),(-1,1),(-2,1),
              (2,0),(2,2),(0,2),(-2,2))
processors = {}
def processor(side):
    if side in processors:return processors[side]
    low,slide,upper,gap,blur,scaled,plane = image_math(side)
    area = side*side
    def bands(image):
        rgb = [plane(image[i:i+area])for i in range(0,3*area,area)]
        out = []
        for dx,dy in DIRECTIONS:
            step,across = dy*side+dx,dx*side-dy
            strongest = 0
            for p in rgb:
                middle = blur(p,across)
                u,v = slide(middle,step),slide(middle,-step)
                edge,line = gap(u,v),gap(u+v,2*middle)
                strongest = upper(strongest,edge+line+upper(edge,line))
            value = (strongest>>3)&(1023*low)
            out.append(scaled(blur(blur(value,1),side),6))
        return out+[scaled(blur(c,1)+blur(c,side),3)for c in rgb]
    processors[side] = bands
    return bands


def points(s,n,w):
    reach = s-9-(w-1)*4
    starts = [4+rounded(i*reach,n-1) for i in range(n)]
    base = [y*s+x for y in starts for x in starts]
    return [[p+4*(s*y+x)for p in base]for y in range(w)for x in range(w)]


def regions(views,indices):
    return zip(*(bytes(map(col.__getitem__,ix)) for ix in indices for col in views))
# Instruction names also appear in the disassembly written after training.
low,slide,greater,gap,blur,scaled,plane = image_math(32)
rim = plane(bytes(255 if i<32 or i>=992 or i%32 in (0,31)else 0 for i in range(1024)))


def connected(p):
    """Greyscale flood from all four edges, capped at 48 steps."""
    reached = p&rim
    for i in range(48):
        x = greater(reached,greater(slide(reached,1),slide(reached,-1)))
        y = greater(x,greater(slide(x,32),slide(x,-32)))
        y = p+y-greater(p,y)
        if y==reached:break
        reached = y
    return reached


def planes(x):
    return [plane(x[i:i+1024])for i in (0,1024,2048)]


def lit(a,b):
    return bytes((x+y+z)//3 for x,y,z in zip(a,a[1024:],a[2048:]))*3


def smooth(a,b):
    return b''.join(scaled(blur(blur(c,1),32),4)for c in planes(a))


lift_table = bytes(rounded(320*i,i+65)for i in range(256))
def lift(a,b):
    return a.translate(lift_table)


def connected_high(a,b):
    return b''.join(scaled(connected(c),0)for c in planes(a))


def connected_low(a,b):
    return b''.join(scaled(255*low-connected(255*low-c),0)for c in planes(a))


def pairs(fun):
    lut = bytes(min(255,max(0,fun(i,j)))for j in range(256)for i in range(256))
    def apply(a,b):
        w=bytearray(6144);w[::2],w[1::2]=a,b
        return bytes(map(lut.__getitem__,memoryview(w).cast('H')))
    return apply


difference = pairs(lambda a,b:128+2*(a-b))
relative = pairs(lambda a,b:rounded(144*a,b+16))
mean = pairs(lambda a,b:(a+b+1)//2)
boost = pairs(lambda a,b:3*a-2*b)
operators = [lit,smooth,lift,connected_high,connected_low,difference,relative,mean,boost]


def revise(image,program):
    pages = [image]
    for op,x,y in program:
        pages.append(operators[op](pages[x],pages[y]))
    return pages
STRENGTH = (32,28,24,21,18,16,14,12,11,9,8)
Q = 16384


def root(n):
    s = int(n**.5)
    if s*s>n:s-=1
    return max(1,s+(n-s*s>s))


def norm(rows,size,lane):
    offset = 64*(size-1)
    half,base = 1<<(offset-1),lane<<63
    total = 0
    for row in rows:
        a = memoryview((row+base).to_bytes(size*8,'little')).cast('Q')
        mirror = int.from_bytes(a[::-1].tobytes(),'little')-base
        total += ((row*mirror+half)>>offset)&((1<<64)-1)
    return root(total)


def shrink(v,n):
    src=v.to_bytes(n*8,'little')
    buf=bytearray(n*4)
    for j in range(4):buf[j::4]=src[j::8]
    return int.from_bytes(buf,'little')


def widen32(v,n):
    src=v.to_bytes(n*4,'little')
    buf=bytearray(n*8)
    for j in range(4):buf[j::8]=src[j::4]
    return int.from_bytes(buf,'little')


def moment(rows,steps,shift,stride):
    n=len(rows[0])
    lane=repeated(n)
    gram=product(zip(*rows),*matrix(rows,lane,packed8,128))
    gain=(1<<60)//norm(gram,n,lane)
    low=((1<<(32*n))-1)//4294967295
    sign=low<<31
    rounding=lane*((1<<63)+(1<<31))
    G=[shrink((v*gain+rounding)>>32,n)-sign for v in gram]
    total=[0]*n
    offset=(32768*Q+Q//2)*low
    for i in range(steps+1):
        halved=[((v+offset)>>14)&(65535*low) for v in G]
        wide=[v-32768*low for v in halved]
        total=[v+h*STRENGTH[i] for v,h in zip(total,wide)]
        if i==steps:break
        correction=32768*sum(wide)
        G=[2*v+correction-sum(map(int.__mul__,memoryview(h.to_bytes(4*n,'little')).cast('I'),wide))
           for v,h in zip(G,halved)]
    U=[widen32(v+sign,n)-(lane<<31)for v in total]
    gain=(1<<(32+shift))//norm(U,n,lane)
    clip=saturate(n,32)
    if stride:return b''.join(clip(v*gain)[1::2]for v in U[::2])
    return b''.join(clip(v*gain)[i+1:]for i,v in enumerate(U[:-1]))


square = bytes(uchar(ratio(v*v,32)) for v in range(-128,128))
cross = bytes(uchar(ratio(a*b,32)) for b in range(-128,128) for a in range(-128,128))


def positions(n):
    all_y = [ratio(127*(2*i+1-n),n-1) for i in range(n)]
    cache = {}
    for v in all_y+[64-ratio(t*t,127) for t in all_y]:
        cache[v] = bytes(uchar(ratio(i*v,127)) for i in range(-128,128))
    return [tuple(cache[v] for v in (y,64-ratio(y*y,127),64-ratio(x*x,127),x))
            for y in all_y for x in all_y]


def layout(a,b,where):
    y,y2,x2,x = where
    return a.translate(y)+a.translate(y2)+a.translate(x2)+b.translate(x)


def mixed(a,b):
    row = bytearray(2*len(a))
    row[::2],row[1::2] = a,b
    return bytes(map(cross.__getitem__,memoryview(row).cast('H')))


def projector(weights):
    n=len(weights[0])
    lane=((1<<(32*n))-1)//4294967295
    high=lane<<31
    mask=high-lane
    wide=[sum(w<<(32*i)for i,w in enumerate(r))for r in weights]
    center=([0]*12+[128]*3)*(len(weights)//15)
    bias=high-sum(m*w for m,w in zip(center,wide))
    tables=[[v*i for i in range(256)]for v in wide]
    clip=[saturate(n,i,32)for i in range(25)]
    def project(patch):
        v=sum(map(list.__getitem__,tables,patch),bias)
        x=(v^((lane-((v&high)>>31))*4294967295))&mask
        s=x.to_bytes(n*4,'little')
        for j in (3,2,1,0):
            large=max(s[j::4])
            if large:break
        return denoise(clip[max(0,8*j+large.bit_length()-7)](v-high))
    return project


class Lens:
    def __init__(self,f):
        w,k,m,steps,stride,reserved,take,views,ops=f.read(9)
        self.pages=[(renderer(s),processor(s),points(s,n,w),positions(n),i)
                    for s,n,i in (f.read(3)for _ in range(views))]
        self.edits=[tuple(f.read(3))for i in range(ops)]
        self.k,self.m,self.agg=k,m,(steps,take,stride)
        self.project=projector([read_short(f,2*m)for _ in range(15*w*w)])

    def __call__(self,image):
        pages=revise(image,self.edits)
        even,odd=[],[]
        for render,see,pts,places,i in self.pages:
            for p,where in zip(regions(see(render(pages[i])),pts),places):
                h=self.project(p)
                a,b=h[:self.m],h[self.m:]
                even.append(a+denoise(h.translate(square))+layout(a[:self.k],b[:self.k],where))
                odd.append(b+denoise(mixed(a,b))+layout(b[:self.k],a[:self.k],where))
        return moment(even,*self.agg)+moment(odd,*self.agg)
def unsigned_columns(x, n):
    return memoryview(x.to_bytes(n*8,'little')).cast('Q')


def spread(column):
    low = repeated(len(column))
    digits = b''.join((x+128).to_bytes(8,'little') for x in column)
    return int.from_bytes(digits,'little')-128*low


def read_rule(f):
    size = int.from_bytes(f.read(4),'little')
    bits = f.read(1)[0]
    wide = []
    for _ in range(size):
        shift = f.read(1)[0]
        if bits==8:
            row = [v-128 for v in f.read(100)]
        else:
            row = [v-8 for pair in f.read(50) for v in (pair%16,pair>>4)]
        wide.append(spread(row)<<shift)
    bias = int.from_bytes(f.read(800),'little')
    def judge(x):
        values = bias+sum(map(int.__mul__,x,wide))
        return [v-2**63 for v in unsigned_columns(values,100)]
    return judge
