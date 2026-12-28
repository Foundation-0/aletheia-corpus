exec(open('lp.py').read())
H=np.load('H.npy')
for x in [1,3,10,12,107]:
 a=np.where(r==4)[0]
 print(x,Counter((rank(np.vstack([M[x],M[y]])),rank(np.hstack([M[x],M[y]])),int(r[x^y])) for y in a))
print('parity')
for d in range(4,7):
 R=np.maximum(r,d);R[0]=0
 print(Counter((R[H,None]+(R[H,None]-D[H])%2).sum(1).max(0)))
