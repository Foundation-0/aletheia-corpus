import sys,torch as t,torchvision as V
F=t.nn.functional
C=t.cat
D=(V.datasets.CIFAR100(sys.argv[1],b,download=b) for b in(1,0))
x,y,q,z=(t.tensor(a).cuda() for d in D for a in[d.data,d.targets])
n=len(y)
x=C([x,q]).movedim(3,1)-128.
w=x[:n,:,14:19,14:19].flatten(1).pinverse(.02).T[:4096].view(-1,3,5,5)
def f(a):return F.max_pool2d(F.normalize(F.conv2d(a,w)),18,5,8).flatten(1)
h=C([f(a)+f(a.flip(3)) for a in x.split(128)])
k=(-.008*t.cdist(h,h[:n])**2).exp_().fill_diagonal_(1.003)
s=k[n:]@t.linalg.solve(k[:n],F.one_hot(y)+0.)
print(int(s.argmax(1).eq(z).sum()),len(z))
