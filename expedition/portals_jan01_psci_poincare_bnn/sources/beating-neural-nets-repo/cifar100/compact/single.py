import torch as t,torchvision.datasets as D
L=t.flatten
F=t.nn.functional
N=F.normalize
x,y,q,z=(t.tensor(v).to(0)for i in(1,0)if(d:=D.CIFAR100('.',i,download=i))for v in[d.data,d.targets])
n=len(y)
x=t.cat([x,q]).movedim(3,1)-128.
w=L(p:=x[:n,:,14:18,14:18],1).pinverse(.014).T.view_as(p)[:6144]
A=t.nn.AvgPool2d(7,3,3)
f=lambda v:L(A(A(t.relu(N(t.conv2d(v,w)-1/n)-.016)**3)),1)**.3
x=t.cat([f(v)+f(v.flip(3))for v in x.split(96)])
x-=x[:n].mean(0)
x=x@x[:n].T
x*=2+x
x.diagonal()[:]+=.2
w=N(x[n:]@x[:n].inverse())
s=w*(.024+abs(w)-w/2)@(F.one_hot(y)+0.)
print(len(z[z==s.argmax(1)]))
