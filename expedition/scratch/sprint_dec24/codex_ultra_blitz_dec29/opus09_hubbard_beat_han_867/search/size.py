import sys,numpy as np,pickle
from collections import Counter
for t in sys.argv[1:]:
    pre='search/tmp/'+t;e=np.fromfile(pre+'.ent',dtype=np.dtype([('b','i4'),('i','i4'),('j','i4'),('c','i4'),('v0','f8'),('v1','f8')]))
    d=pickle.load(open(pre+'.pk','rb'));n=len(d['mid']);cnt=np.bincount(e['c'],minlength=d['ncl'])
    print(t,'entries',len(e),'classes',d['ncl'],'gram entries',sum(i[3]*(i[3]+1)//2 for i in d['info']),'monomials',n,'coef values',Counter(np.abs(e['v0']).round(6)).most_common(6),'max |coef|',abs(e['v0']).max(),'classes hit once',(cnt==1).sum())
    print('  ',d['info'])
