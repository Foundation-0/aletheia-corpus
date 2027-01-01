import torch as t,torchvision.datasets as D
L=t.flatten
F=t.nn.functional
N=F.normalize
x,y,q,z=(t.tensor(v).to(0)for i in(1,0)if(d:=D.CIFAR100('.',i,download=i))for v in[d.data,d.targets])
n=len(y)
x=t.cat([x,q]).movedim(3,1)/255-.5
a=s=0
for x in x,x.mean(1,True)+.5,x*x:w=L(p:=x[:n,:,14:18,14:18],1).pinverse(.014).T.view_as(p)[:4096];f=lambda v:L(t.max_pool2d(N(t.conv2d(v,w)),18,5,8),1);x=t.cat([f(v)+f(v.flip(3))for v in x.split(96)]);x-=x[:n].mean(0);N(x,out=x);x@=x[:n].T;x+=1;x*=x;x.diagonal()[:]+=.05;w=N(t.linalg.solve(*x.split(n),left=False));a,s=s,a+s+t.round(127*N(w*(.024+abs(w)-w/2)@(F.one_hot(y)-.01)))
print(len(z[z==s.argmax(1)]))
