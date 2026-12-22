from fit import *
for x1,kk in [(.32,.34),(.32,.35),(.33,.345),(.34,.345)]:
    print(x1,kk);test(kk/2/(x1-2/7),x1,1)
# feasible region of (kappa) for given x,F as function
for x in [.2857142858,.29,.295,.3,.305,.31,.32,.34]:
    s=sqrt(2*x*x-x/2); g=(x-s)**2
    print(x,'gamma',g)
    for F in [g+1e-9,g+.0003,g+.0007,g+.001,g+.0015,g+.002,g+.003]:
        ks=[k/200 for k in range(0,120) if lamrange(x,F,k/200)]
        print('   F-g %.4f'%(F-g), (min(ks),max(ks),lamrange(x,F,min(ks))) if ks else None)
