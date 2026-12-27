exec(open('h2.py').read().split("for (n,pos,f,mw)")[0])
for lam in (1,2,4,5):
    print(lam,'sp14',round(941/256*(1+2*lam),3),'n12iso w4',bound(12,None,lam,(3,4,5),True,4),flush=True)
    print('  4of11',4+8*lam, 'n10 adj5 w10,w5',bound(10,5,lam,(4,6,8),True,10),bound(10,5,lam,(4,6,8),True,4),flush=True)
