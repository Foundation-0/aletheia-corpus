import sys,torch as t,torchvision as V
F=t.nn.functional
C=t.cat
N=F.normalize
D=(V.datasets.CIFAR100(sys.argv[1],b,download=b) for b in (1,0))
x,y,q,z=(t.tensor(a).cuda() for d in D for a in [d.data,d.targets])
n=len(y)
x=C([x,q]).movedim(3,1)/255-.5
m=x.mean(1,True)
Y=F.one_hot(y,100)-.01
A=t.nn.AvgPool2d(8,2,3)

def K(k,p,r):
 k-=k[:n].mean(0)
 k=k@k[:n].T
 k*=n/(1+k.trace())
 k*=(1+k)**p
 k.diagonal().add_(r)
 u=k[:n].T.inverse()
 return C([-u,k[n:]@u]).fill_diagonal_(0)

def H(v):
 p=v[:n,:,14:18,14:18]
 w=p.flatten(1).pinverse(.014).T.view_as(p)[:4096]
 def f(a):
  return (A(A((N(F.conv2d(a,w)-1/n)-.02).relu()**3))**.3).flatten(1)[:,::2]
 w=N(K(C([f(a)+f(a.flip(3)) for a in v.split(96)]),1,.05))
 return N(w*(.024+abs(w)-.5*w)@Y)

h=0
B={k:H(eval(k)) for k in 'x m+.5 x*m x*x x-m x/(m+.6)'.split()}
for _ in range(9):
 k=max(B,key=lambda w:int((h+B[w])[:n].argmax(1).eq(y).sum())-len(w))
 print(f'h+=H({k})')
 h+=B[k]
s=K(h,7,64)[n:]@Y
print(int(s.argmax(1).eq(z).sum()),len(z))
