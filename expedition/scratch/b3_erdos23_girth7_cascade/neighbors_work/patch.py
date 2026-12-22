s=open('lift.py').read()
s=s.replace("for d,F,x,zi in zip(D,DF,X,Zi):S[:H,:H]+=(x@d@zi).reshape(H,-1)@F.T",
"""for d,F,x,zi in zip(D,DF,X,Zi):
            n=len(x);U=(d.reshape(H*n,n)@zi).reshape(H,n,n).transpose(1,0,2).reshape(n,H*n);U=(x@U).reshape(n,H,n).transpose(1,0,2).reshape(H,n*n);S[:H,:H]+=U@F.T""")
open('lift.py','w').write(s)
