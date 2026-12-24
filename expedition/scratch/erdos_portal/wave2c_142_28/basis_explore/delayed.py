from sys import argv
def search(s,b):
    h=0
    answers=[]
    nodes=0
    def trial(n,a,p,q,r,cutoff):
        nonlocal h, answers,nodes
        nodes+=1
        bit = 1<<n
        if bit>=cutoff:
            if n-1>=h:
                if n-1>h:
                    answers=[]
                    h=n-1
                answers.append(a)
            return
        if n<s or bit&p:
            trial(n+1,a,p,q,r,cutoff)
        elif n-1>=h:
            if n-1>h:
                answers=[]
                h=n-1
            answers.append(a)
        shift=a<<n
        add=shift | 1<<(2*n)
        count=add if b%2==0 else shift
        overflow=(count & (p if b==2 else r if b==3 else q) & (-1<<s))
        if overflow:
            cutoff=min(cutoff, overflow&-overflow)
        if cutoff>(1<<h) and cutoff>bit:
            trial(n+1,a|bit,p|add,q|(count & (r if b%2 else p)),r|shift,cutoff)
    trial(1,1,1,0,0,1<<500)
    print(s,b,h,len(answers),nodes,[ [i for i in range(h+1) if a>>i&1] for a in answers[:2]],flush=True)
for b in map(int,argv[1:]):
    for s in range(18): search(s,b)
