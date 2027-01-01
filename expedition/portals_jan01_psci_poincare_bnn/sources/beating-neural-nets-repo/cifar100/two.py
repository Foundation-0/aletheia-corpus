import sys,torch as t,torchvision as tv
F=t.nn.functional

def N(x,d=-1): return F.normalize(x,2,d,.02,x)
def dot(x,n=None): return t.bmm(x,x[:,:n].mT,out_dtype=t.float)
def win(x,k,s=2): return x.unfold(1,k,s).unfold(2,k,s).flatten(-2)

data=[tv.datasets.CIFAR100(sys.argv[1],i,download=i) for i in (1,0)]
x,y,z,test=(t.tensor(v).cuda() for d in data for v in (d.data,d.targets))
n=len(y)
Y=F.one_hot(y,100)-.01
z=t.cat([x,z]).movedim(3,1).half()/255-.5

def grid(s,a=0):
  v=t.linspace(-1,1,s,device='cuda')
  return t.view_as_real(1j**a*(v+1j*v[:,None])).half()

q=grid(6).view(-1,2).float()
f=(5j*(q@q[:18].T)-1.5*(q*q).sum(1,True)).exp().view(t.float)
f=N(f-f.mean(0),0).half()

def eye(b,s,a=0):
  g=grid(s,a+.05*(s%7-3)).expand(len(b),s,s,2)
  p=win(F.grid_sample(b,g,'bicubic','reflection',False).movedim(1,3),6)
  r=p@f
  d=r[...,::2].hypot(r[...,1::2]).amax(3)
  h=win(t.cat([p.mean(-1)/4,d],3),3).mean(-1)
  return win(h,4,1).flatten(1,2).flatten(2)

def look(b,a):
  g=u=0
  for s in 32,46,64,90,126:
    m=(s-18)//4
    h=N(eye(b,s,a)@A)
    q=grid(m).view(-1,1,2)
    xy=h[:,:,:24,None]*t.cat([q,.5-q*q],2)
    g+=dot(t.cat([h,N(h*h),xy.flatten(2)],2).mT)/m
  g=N(g,(1,2))
  for _ in range(8): u,g=1.25*(u+g),3*g-dot(g.half())
  return N((u+g)[:,::2,1::2].flatten(1).half())

def vote(u): return N(((N(u)-2/n**.5).relu_()**2@(Y+.05))**.5)

h=[]
for x in z,3*z-2*z.mean(1,True),.45*(z+.6).log(),z-F.avg_pool2d(z,3,1,1):
  p=eye(x[:n][:512],64).flatten(0,1).float()
  d,v=t.linalg.eigh(-p.T@p)
  A=(v/(1e-6-d-.04*d.mean())**.5)[:,:224].half()
  h.append(t.cat([sum(look(v,a) for v in (b,b.flip(3)) for a in (0,-.25,.25))
    for b in x.split(192)]))

h=t.cat(h,1)
for p,r in (2,.12),(9,1536):
  h=N(h.sub_(h[:n].mean(0))).half()
  h=(1+dot(h[None],n)[0])**p-1
  h.diagonal().add_(r)
  u=h[:n].T.inverse()
  if p>2: break
  u=t.cat([-u,h[n:]@u]).fill_diagonal_(0)
  h=N(u@Y)+2.2*(vote(u)-vote(h.fill_diagonal_(0)))
s=h[n:]@(u@Y)
print(f'{(s.argmax(1)==test).sum()/len(test):.2%}')
