from sixplant import *
for i,line in enumerate(open('planted6')):
 a=list(map(int,line.strip().split(':')[1].split()))
 js,K,out=list(planted(i//2,37))[[0,3,0,1,0,1][i]]
 z=[185*j+37*l+sum(b*c for b,c in zip(out[j],a))%37 for j in js for l in range(5)]
 print('candidate',i)
 test(6,185,i//2,a,z)
