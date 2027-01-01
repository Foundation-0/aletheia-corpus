import torch as t,torchvision.datasets as D
L=t.flatten
F=t.nn.functional
x,y,q,z=(t.tensor(v).to(0)for i in(1,0)if(d:=D.CIFAR100('.',i,download=i))for v in[d.data,d.targets])
n=len(y)
x=t.cat([x,q]).movedim(3,1)-128.
w=L(p:=x[:n,:,14:19,14:19],1).pinverse(.02).T.view_as(p)[:4096]
f=lambda v:L(t.max_pool2d(F.normalize(t.conv2d(v,w)),18,5,8),1)
x=t.cat([f(v)+f(v.flip(3))for v in x.split(128)])
x=t.exp(-.008*t.cdist(x,x[:n])**2).fill_diagonal_(1.003)
s=x[n:]@t.linalg.solve(x[:n],F.one_hot(y)+0.)
print(len(z[z==s.argmax(1)]))
