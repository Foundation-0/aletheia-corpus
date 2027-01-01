"""Audit the partition of all E7 regular rows, not the contents of each run."""
from collections import defaultdict
def runs():
    for s in open('head.in'):
        if s.strip():
            k,*args=s.split()
            yield int(k),args
    for s in open('queue.in'):
        if s.strip():
            yield 5,s.split()

def filecode(k,args):return ('q' if k<=3 else 's' if k==4 else 't')+'_'.join(args)
def validate():
    table=list(runs())
    assert len(table)==len(set(filecode(k,args) for k,args in table))
    jobs=defaultdict(list)
    for k,words in table:
        a=list(map(int,words))
        n,m,rem,lo,hi,start,end=a[:7]
        assert k in range(1,6) and len(a) in {1:[7],2:[9],3:[10],4:[10],5:[10,11]}[k]
        if k==1:lower,upper=1,15000
        else:lower,upper=a[7:9]
        jj=list(map(int,words[10])) if len(a)>10 else list(range(1,8))
        jobs[n].append((m,rem,lo,hi,start,end,lower,upper,jj))
    counts=[0]*8
    piv=0
    for line in open('A7r'):
        if line[0]=='R':
            piv+=1
        elif line[0]=='F':
            n=int(line[2])+1
            counts[n]+=1
            pos=counts[n]
            # The mapping rank 20-piv is positive. The lower ray table
            # has at most 9223 rows before removing any duplicates.
            assert 2<=piv<20
            for size in [1,89,90,9223]:
                checked=[]
                for m,r,lo,hi,first,last,a,b,jj in jobs[n]:
                    assert a in (1,90) and b in (90,15000)
                    if (pos-1)%m==r and lo<=piv<=hi and first<=pos<last and a<=size<b:
                        checked.extend(j for j in jj if not (pos==1 and n in [1,7] and j==n))
                expected=[j for j in range(1,8) if not (pos==1 and n in [1,7] and j==n)]
                assert sorted(checked)==expected,(n,pos,piv,size,checked)
            piv=0
    assert counts==[0,642,3446,8553,31852,17764,3742,183]
    print('verified partition',counts[1:],sum(counts),'jobs',len(table))

if __name__=='__main__':validate()
