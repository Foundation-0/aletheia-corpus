from jobs import *
if __name__=='__main__':
    go([(n,c,{'S_um':400.},[],2,400,0) for c in (6.,10.,14.) for n in ('hyb','cas2','cas3','hyb2')]+[(n,c,{'S_um':400.},[],1,200,0) for c in (6.,10.) for n in ('ro','bat')],8,75)
