from evo import *
for tag,ks in (('0_.6_100_192_1e-9_.1',('1.25','1.5','2')),):
  Q,a,Ec=[float(x) for x in tag.split('_')[:3]]; n=int(tag.split('_')[3])
  for k in ks:
    z=np.load('late_%s_%s.npz'%(tag,k)); I=Interior(n,a,Q,Ec); I.setmap(z['Th']); Y=z['Y']; d=float(z['d'])
    h,hs,mo,ms,R3=I.constraints(d,Y); De=I.D['EE']
    print(k,'argmax ham',np.argmax(abs(h)/hs))
    idx=list(range(0,24,2))+list(range(24,n,14))
    for i in idx: print('%3d th=%.4f v=%.3f L=%.3f m=%.3f | th*v\'=%.3g vn/K=%.4f Ln/K=%.4f Z=%.4g b=%.3g h/hs=%.1e'%(i,I.Th[i],Y[0][i],Y[1][i],Y[2][i],I.Th[i]*(De@Y[0])[i],Y[6][i]/I.clock(d)[1],Y[7][i]/I.clock(d)[1],Y[5][i],Y[10][i],(h/hs)[i]))
    for j,kk in enumerate(FIELDS):
        co=abs(I.B.I[PAR[kk]]@Y[j]); 
        if co.max()>0: print(kk,' '.join('%.0e'%(co[i:i+24].max()/co.max()) for i in range(0,n,24)))
