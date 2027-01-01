# Jacobi rotations. This uses only the colours/edges, without class labels.
def axes(moment):
    n = len(moment)
    a = [list(row) for row in moment]
    basis = [[float(i==j) for j in range(n)] for i in range(n)]
    for sweep in range(14):
        changed = False
        for i in range(n):
            for j in range(i):
                v = a[i][j]
                if abs(v)<.0001:
                    continue
                changed = True
                ratio = (a[i][i]-a[j][j])/(2*v)
                k = (1 if ratio>=0 else -1)/(abs(ratio)+(1+ratio*ratio)**.5)
                c = (1+k*k)**-.5
                s = c*k
                h,g = a[i],a[j]
                for l in range(n):
                    if l in (i,j):
                        continue
                    x,y = h[l],g[l]
                    h[l] = a[l][i] = c*x+s*y
                    g[l] = a[l][j] = c*y-s*x
                h[i] += k*v
                g[j] -= k*v
                h[j] = g[i] = 0.
                basis[i],basis[j] = map(list,zip(*((c*x+s*y,c*y-s*x) for x,y in zip(basis[i],basis[j]))))
        if not changed:
            break
    return sorted(((a[i][i],b) for i,b in enumerate(basis)), reverse=True)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))



def lens_program(blobs, w=4,k=8,m=32,steps=6,stride=0,kind=0,
                 views=((32,6,0),(48,7,0),(64,8,0)),shift=10,take=11,power=.9,program=()):
    nc = 15
    side = w*w*nc
    flip = [0,7,6,5,4,3,2,1,8,11,10,9]+list(range(12,nc))
    other = [(y*w+w-1-x)*nc+flip[c] for y in range(w)for x in range(w)for c in range(nc)]
    pairs = [(i,j)for i,j in enumerate(other) if i<j]
    assert len(pairs)*2==side
    weight = ([8]*12+[2]*3+[1]*(nc-15))*(w*w)
    mean = ([0]*12+[128]*3+[0]*(nc-15))*(w*w)
    seen = []
    jobs = [(renderer(s),processor(s),points(s,5,w),source)
            for s,_,source in views[::max(1,len(views)//3)]]
    for image in blobs:
        images = revise(image,program)
        for render,look,grid,source in jobs:
            seen.extend(regions(look(render(images[source])),grid))
    c = list(zip(*seen))
    both = []
    var = []
    length = len(c[0])
    for sign in (1,-1):
        observed = [[weight[i]*((a-mean[i])+sign*(b-mean[j]))for a,b in zip(c[i],c[j])]
                    for i,j in pairs]
        # Pack the observations to compute the channel moments.
        width = len(observed)
        one = repeated(width)
        inputs = [packed16(b''.join((x+32768).to_bytes(2,'little')for x in col))-32768*one
                  for col in zip(*observed)]
        raw = product(observed,inputs,0)
        bias = one<<63
        cov = [[(t-(1<<63))/length for t in memoryview((r+bias).to_bytes(width*8,'little')).cast('Q')]for r in raw]
        eig = axes(cov)[:m]
        largest = max(eig[0][0],1)
        for value,axis in eig:
            v = [0.]*side
            if value>largest*1e-6:
                for (i,j),a in zip(pairs,axis):
                    v[i]=weight[i]*a*value**(-power/2)
                    v[j]=sign*v[i]
                var.append(value**(1-power))
            both.append(v)
    # Set a shared fixed-point scale based on the typical contour strength.
    if not var:
        bank=bytes(4*m*side)
    else:
        basis_gain=32760/max(abs(x)for a in both for x in a)
        bank=write_short(round(x*basis_gain)for col in zip(*both)for x in col)
    return bytes([w,k,m,steps,stride,shift,take,len(views),len(program)])+bytes(
        v for look in views for v in look)+bytes(v for inst in program for v in inst)+bank
def shuffled(n,epochs):
    rng = 62587
    ids = list(range(n))
    for _ in range(epochs):
        for i in range(n-1,0,-1):
            rng = (1664525*rng+1013904223)&4294967295
            j = rng%(i+1)
            ids[i],ids[j] = ids[j],ids[i]
        yield ids


def centered(examples):
    n,size = len(examples),len(examples[0])
    mean = [ratio(256*sum(col),n)for col in zip(*examples)]
    length = int(16*size**.5+.5)
    # Sense of each vote does not depend on how bright the image is.
    normalized = []
    for row in examples:
        z = [v*256-m for v,m in zip(row,mean)]
        norm = int(sum(a*a for a in z)**.5+.5) or 1
        v = bytes(uchar(ratio(a*length,norm))^128 for a in z)
        normalized.append(memoryview(v).cast('b'))
    return mean,length*length,normalized


def transfers(examples,labels,epochs,batch,margin):
    n,size = len(labels),len(examples[0])
    mean,length2,features = centered(examples)
    margin *= length2
    bias = repeated(100)<<63
    marks = [1<<(64*c)for c in range(100)]
    W,A = [0]*size,[0]*size
    for ids in shuffled(n,epochs):
        for j in range(0,n,batch):
            rows,changes = [],[]
            # Everyone in this round answers before anyone changes votes.
            for i in ids[j:j+batch]:
                x,y = features[i],labels[i]
                v = bias+sum(map(int.__mul__,x,W))-margin*marks[y]
                scores = list(unsigned_columns(v,100))
                best = max(scores)
                if scores[y]<best:
                    rows.append(x)
                    changes.append(marks[y]-marks[scores.index(best)])
            if rows:
                W = [v+sum(map(int.__mul__,row,changes))for v,row in zip(W,zip(*rows))]
            A = list(map(int.__add__,A,W))
    return mean,[[v-2**63 for v in unsigned_columns(bias+w,100)]for w in A]


def emit(f,mean,votes,bits=8):
    f.write(len(mean).to_bytes(4,'little')+bytes([bits]))
    limit = (1<<(bits-1))-1
    bias = [0]*100
    base = max(0,max(abs(x)for row in votes for x in row).bit_length()-15)
    for m,column in zip(mean,votes):
        largest = max(map(abs,column))
        step = max(base,largest.bit_length()-bits+1,0)
        row = [min(limit,max(-limit,ratio(x,1<<step))) for x in column]
        if bits==8:
            code = bytes(v+128 for v in row)
        else:
            code = bytes((a+8)+16*(b+8) for a,b in zip(row[::2],row[1::2]))
        f.write(bytes([step-base])+code)
        for i,x in enumerate(row):
            bias[i] -= m*(x<<(step-base))
    f.write(b''.join((ratio(v,256)+2**63).to_bytes(8,'little')for v in bias))
def images(path,n):
    with open(path,"rb") as f:
        for i in range(n):
            yield f.read(3072)
