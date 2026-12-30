s=open('kn.py').read()
s=s.replace("return np.sum(fY*I.Ts)*h,np.sum((G-4*phi*fY)*I.Ts)*h/4,np.sum((abs(G)+4*abs(phi*fY))*I.Ts)*h/4","S=lambda x:(I.B.I['OE']@(x*I.Ts))@(1/k)\n        return S(fY),S(G-4*phi*fY)/4,np.sum((abs(G)+4*abs(phi*fY))*I.Ts)*h/4").replace("h=I.B.s[0]*2; M","h=I.B.s[0]*2; M")
open('kn.py','w').write(s)
