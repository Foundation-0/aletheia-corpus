import gzip,json,sys
S=sys.argv[1]
def sh(o,d=0,k=''):
    p='  '*d+k
    if isinstance(o,dict):
        print(p,'{%d}'%len(o))
        for a,b in list(o.items())[:40]: sh(b,d+1,a+':')
    elif isinstance(o,list):
        print(p,'[%d]'%len(o), end=' ')
        if all(isinstance(t,int) for t in o): print(str(o[:14])[:300])
        else:
            print(); 
            for t in o[:2]: sh(t,d+1,'-')
    else: print(p,type(o).__name__,str(o)[:200])
for n in sys.argv[2:]:
    print('=====',n); sh(json.load(gzip.open(S+'/cert_'+n+'.json.gz')))
