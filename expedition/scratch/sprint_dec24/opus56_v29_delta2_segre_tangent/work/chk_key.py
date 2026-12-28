import random
for trial in range(200):
    T={(i,j,k):random.randint(-9,9) for i in range(2) for j in range(2) for k in range(2)}
    s,t=random.randint(-9,9),random.randint(-9,9)
    m00=s*T[0,0,0]+t*T[1,0,0]; m01=s*T[0,0,1]+t*T[1,0,1]; m10=s*T[0,1,0]+t*T[1,1,0]; m11=s*T[0,1,1]+t*T[1,1,1]
    q=m00*m11-m01*m10
    al=m00*T[1,0,0]; be=m00*(m00*T[1,0,1])-al*m01; ga=m00*(m00*T[1,1,0])-al*m10
    de=m00*m00*(m00*T[1,1,1])-al*m10*m01-be*m10-ga*m01
    k=m00*m00
    v2=lambda x,y:(x,y)
    g=v2(-t,s); y=v2(m00,m10); z=v2(m00,m01); e1=v2(0,1); e0=v2(1,0)
    A=[k*e0[i]+al*g[i] for i in range(2)]
    for i in range(2):
     for j in range(2):
      for kk in range(2):
        lhs=k*m00*s*T[i,j,kk]
        rhs=(A[i]*y[j]*z[kk]+g[i]*(be*e1[kk])*y[j]+g[i]*(ga*e1[j])*z[kk])+(q*(k*(e0[i]*e1[j]*e1[kk]))+de*(g[i]*e1[j]*e1[kk]))
        if lhs!=rhs: print('MISMATCH',i,j,kk,lhs,rhs); raise SystemExit
print('ok')
