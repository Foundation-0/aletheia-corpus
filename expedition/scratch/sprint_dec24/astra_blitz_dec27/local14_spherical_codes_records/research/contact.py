exec(open('lp.py').read().split('for n in (16')[0])
for k in [1]:
 ix=[1,2,3,4,6,7]
 a=solve([[*U(X[i])[:6],int(i==7)] for i in ix])
 print([sh(v) for v in a],[(n,sh(n*(n*a[0]-sum(v*(j+1) for j,v in enumerate(a)))/2)) for n in [32,64]])
