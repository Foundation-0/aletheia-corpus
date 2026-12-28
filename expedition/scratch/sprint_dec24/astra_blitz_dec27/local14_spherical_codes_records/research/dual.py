exec(open('lp.py').read().split('for n in (16')[0])
for k in [1,2,3,4,5,6,8,12,16]:
 ix=[1,2,3,4,6,7]
 a=solve([[*U(X[i])[:6],1/F(2-X[i])**k] for i in ix])
 print(k,[sh(v) for v in a])
