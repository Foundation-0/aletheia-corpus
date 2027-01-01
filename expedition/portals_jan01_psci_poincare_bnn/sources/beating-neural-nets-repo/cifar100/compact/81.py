import torch as t,torchvision.datasets as D
F=t.nn.functional
C=t.cat
N=lambda x,d=-1:F.normalize(x,2,d,.02,x)
J=t.float
B=lambda x,m=None:t.bmm(x,x[:,:m].mT,out_dtype=J)
W=lambda x,k,s=2:x.unfold(1,k,s).unfold(2,k,s).flatten(-2)
x,y,q,z=(t.tensor(v).to(0)for i in[1,0]if(d:=D.CIFAR100('.',i,download=i))for v in[d.data,d.targets])
n=len(y)
Y=F.one_hot(y)-.01
x=C([x,q]).movedim(3,1).half()/255-.5
def G(s,a=0):v=t.linspace(-1,1,s,device=0);return t.view_as_real(1j**a*(v+1j*v[:,None])).half()
q=G(6).view(-1,2).float()
q@=q.T
f=t.exp(5j*q[:,:18]-1.5*q.diag()[:,None]).view(J)
f=N(f-f.mean(0),0).half()
def E(b,s,a=0):l=len(b);g=G(s,a+.05*(s%7-3)).expand(l,s,s,2);p=W(F.grid_sample(b,g,'bicubic','reflection',False).movedim(1,3),6);d=abs((p@f).view(t.chalf)).amax(3);return W(W(C([p.mean(-1)/4,d],3),3).mean(-1),4,1).view(l,-1,336)
def L(b,a):
 g=u=0
 for s in 32,46,64,90,126:m=(s-18)//4;h=N(E(b,s,a)@A);q=G(m).view(-1,1,2);q=h[:,:,:24,None]*C([q,.5-q*q],2);g+=B(C([h,N(h*h),q.flatten(2)],2).mT)/m
 N(g,(1,2))
 for _ in range(8):u,g=1.25*(u+g),3*g-B(g.half())
 return N((u+g)[:,::2,1::2].flatten(1).half())
h=[]
for x in x,3*x-2*x.mean(1,True),.45*t.log(x+.6),x-F.avg_pool2d(x,3,1,1):p=E(x[:n][:512],64).view(-1,336).float();d,v=t.linalg.eigh(-p.T@p);A=(v/(1e-6-d-.04*d.mean())**.5)[:,:224].half();h+=[C([sum(L(v,a)for v in[b,b.flip(3)]for a in[0,-.25,.25])for b in x.split(192)])]
h=C(h,1)
V=lambda x:N((t.relu(N(x)-2/n**.5)**2@(Y+.05))**.5)
for p,r in(2,.12),(9,1536):
 h-=h[:n].mean(0);h=(1+B(N(h).half()[None],n)[0])**p-1;h.diagonal()[:]+=r;u=h[:n].T.inverse()
 if p>2:break
 u=C([-u,h[n:]@u]).fill_diagonal_(0);h=N(u@Y)+2.2*(V(u)-V(h.fill_diagonal_(0)))
s=h[n:]@(u@Y)
print(len(z[z==s.argmax(1)]))
