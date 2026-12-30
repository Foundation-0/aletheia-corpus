import sys,numpy as np,json,zlib,base64
c,h,g,jv,jh,l,raw,out=sys.argv[1:]; c=int(c);h=int(h);n=c*h;full=(1<<n)-1
z=np.fromfile(raw,'<i8'); perms=[]
for a in range(2):
    for b in range(2):
        for t in range(h):
            p=[0]*n
            for x in range(c):
                for y in range(h): p[x*h+y]=(c-1-x if a else x)*h+((-y if b else y)+t)%h
            perms.append(p)
ptr=0;res=[]
for k in range(n//2+1):
    cfg=[s for s in range(1<<n) if bin(s).count('1')==k];pos={s:i for i,s in enumerate(cfg)};D=len(cfg)
    A=[]
    for p in perms: A.append([pos[sum(1<<p[i] for i in range(n) if s>>i&1)] for s in cfg])
    if 2*k==n: A+=[[pos[full^cfg[i]] for i in q] for q in A]
    A=np.array(A);W=np.zeros((D,D),np.int64);have=np.zeros(D,bool);reps=[]
    for a in range(D):
        if not have[a]:
            reps.append(a);row=z[ptr:ptr+D];ptr+=D
            for q in A: W[q[a],q]=row; have[q[a]]=True
    T=sum(W[np.ix_(np.argsort(q),np.argsort(q))] for q in A);T=(T+T.T)//(2*len(A));res.append(T[reps].ravel())
assert ptr==len(z); W=np.concatenate(res)
json.dump(dict(model='spin_cone',c=c,h=h,g=g,Jv=jv,Jh=jh,l=l,scale=2**26,W=base64.b64encode(zlib.compress(W.astype('<i8').tobytes(),9)).decode()),open(out,'w')); print(out,len(W))
