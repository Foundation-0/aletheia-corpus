from jobs import *
from o3a import W
if __name__=='__main__':
    go([(n,14.,{'S_um':float(S)},W[n],2,400,3) for S in (100,200,300,500,600,700,800,1000,1200) for n in ('hybm','cas3')]+
       [('hyb',14.,{'S_um':float(S)},W['hyb'],2,400,3) for S in (600,800,1000,1200)],4,110)
