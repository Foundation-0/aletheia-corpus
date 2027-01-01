import torch as t,torchvision.datasets as D
F=t.nn.functional
C=t.cat
N=F.normalize
x,y,q,z=(t.tensor(v).to(0)for i in(1,0)if(d:=D.CIFAR100('.',i,download=i))for v in[d.data,d.targets])
n=len(y)
x=C([x,q]).movedim(3,1)/255-.5
m=x.mean(1,True)
Y=F.one_hot(y)-.01
A=t.nn.AvgPool2d(8,2,3)
def K(x,p,r):x-=x[:n].mean(0);x@=x[:n].T;d=x.diagonal();x*=n/(1+d.sum());x*=(1+x)**p;d+=r;u=x[:n].T.inverse();x[n:]@=u;x[:n]=-u;d*=0;return x
l=[]
for x in x,m+.5,x/(m+.6),x-m,x*m:p=x[:n,:,14:18,14:18];w=p.flatten(1).pinverse(.014).T.view_as(p)[:4096];f=lambda v:A(A(t.relu(N(t.conv2d(v,w)-1/n)-.02)**3)).flatten(1)[:,::2]**.3;w=N(K(C([f(v)+f(v.flip(3))for v in x.split(96)]),1,.05));l+=N(w*(.024+abs(w)-w/2)@Y),
a,b,c,d,e=l
s=K(a+b+c+d+b+e+a+b+c,7,64)[n:]@Y
print(len(z[z==s.argmax(1)]))
