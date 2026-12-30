"""Puncture one qubit and promote sparse checks on its complementary side."""
from probe import *
def choose(base,other,n,d,budget):
    small = sorted(low(base,other,n,d))
    if not small:
        return [],[]
    long = sorted(logicals(other,base,n,d))
    # Candidate Z checks. Same coverage patterns on small logicals cost one.
    patterns={}
    for v in long:
        mask=sum(((w&v).bit_count()&1)<<i for i,w in enumerate(small))
        if mask:patterns[mask]=v
    # A single Z check suffices to detect a given X logical, or promote
    # any surviving linearly independent X logicals to checks.
    bx=basis(base)
    reduced_small=[reduced(bx,v) for v in small]
    def finish(uncovered,left):
        extra=[]
        b={}
        for i,v in enumerate(reduced_small):
            if uncovered>>i&1:
                red=reduced(b,v)
                if red:
                    if len(extra)>=left:return
                    b[red.bit_length()]=red
                    extra.append(small[i])
        return extra
    masks=sorted(patterns,key=lambda x:-x.bit_count())
    def search(uncovered,left,start):
        if not uncovered:return [],[]
        if not left:return
        x=finish(uncovered,left)
        if x is not None:return x,[]
        for j in range(start,len(masks)):
            m=masks[j]
            if not m&uncovered:continue
            got=search(uncovered&~m,left-1,j+1)
            if got:
                return got[0],got[1]+[patterns[m]]
    return search((1<<len(small))-1,budget,0)

def run(slug,target):
    a=json.loads((U/(slug+'.json')).read_text());n=a['n']-1;d=a['distance']['d']
    for side in ['X','Z']:
        for i in range(n+1):
            x,z=initial(a,side,i)
            k=n-len(basis(x))-len(basis(z))
            if low(z,x,n,d):continue
            for goal in range(k,target-1,-1):
                result=choose(x,z,n,d,k-goal)
                if result:
                    xx,zz=result
                    print('FOUND',n,goal,d,side,i,k,xx,zz,flush=True)
                    x.extend([j for j in range(n) if w>>j&1] for w in xx)
                    z.extend([j for j in range(n) if w>>j&1] for w in zz)
                    out={'X':x,'Z':z} if side=='X' else {'X':z,'Z':x}
                    Path(f'promote-{n}-{goal}-{d}-{side}{i}.json').write_text(json.dumps(out))
                    break
            if i%10==0:print('checked',slug,side,i,flush=True)
if __name__=='__main__':
 import sys
 run(sys.argv[1],int(sys.argv[2]))
