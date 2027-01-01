import sys,torch as t,torchvision as V
F=t.nn.functional
C=t.cat
N=F.normalize
D=(V.datasets.CIFAR100(sys.argv[1],b,download=b) for b in(1,0))
x,y,q,z=(t.tensor(a).cuda() for d in D for a in[d.data,d.targets])
n=len(y)
x=C([x,q]).movedim(3,1)-128.
p=x[:n,:,14:18,14:18]
w=p.flatten(1).pinverse(.014).T.view_as(p)[:6144]
A=t.nn.AvgPool2d(7,3,3)
def f(a):return A(A((N(F.conv2d(a,w)-1/n)-0.016).relu()**3)).flatten(1)**.3
h=C([f(a)+f(a.flip(3)) for a in x.split(96)])
h-=h[:n].mean(0)
k=h@h[:n].T
k*=2+k
k.diagonal().add_(.2)
w=N(k[n:]@k[:n].inverse())
s=w*(.024+abs(w)-.5*w)@(F.one_hot(y)+0.)
print(int(s.argmax(1).eq(z).sum()),len(z))
