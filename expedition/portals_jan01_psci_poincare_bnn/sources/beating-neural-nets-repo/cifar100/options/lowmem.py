import sys,torch as t,torchvision as tv
F,cat,fp,D=t.nn.functional,t.cat,t.float,t.linalg

def N(x,d=-1): return F.normalize(x,2,d,.02,x)
def dot(x): return t.bmm(x,x.mT,out_dtype=fp)
def win(x,k,s=2): return x.unfold(1,k,s).unfold(2,k,s).flatten(-2)

def load(b):
  d=tv.datasets.CIFAR100(sys.argv[1],b,download=b)
  return t.as_tensor(d.data),t.tensor(d.targets).cuda()

x,y=load(1)
z,test=load(0)
n=len(y)
Y=F.one_hot(y,100)-.01
end=n+len(z)
pad=x[:1].repeat(-end%128,1,1,1)
z=cat([x,z,pad]).cuda().movedim(3,1).half().div_(255).sub_(.5)

def grid(s,a=0):
  v=t.linspace(-1,1,s,device='cuda')
  return t.view_as_real(1j**a*(v+1j*v[:,None])).half()

q=grid(6).view(-1,2).float()
f=(5j*(q@q[:18].T)-1.5*(q*q).sum(1,True)).exp().view(fp)
f=N(f-f.mean(0),0).half()

def eye(b,s,a=0):
  g=grid(s,a+(s%7-3)/20).expand(len(b),s,s,2)
  p=win(F.grid_sample(b,g,'bicubic','reflection',False).movedim(1,3),6)
  r=p@f
  d=r[...,::2].hypot(r[...,1::2]).amax(3)
  h=win(cat([p.mean(-1)/4,d],3),3).mean(-1)
  return win(h,4,1).flatten(1,2).flatten(2)

def look(b,a):
  g=u=0
  for s in 32,46,64,90,126:
    m=(s-18)//4
    h=N(eye(b,s,a)@A)
    q=grid(m).view(-1,1,2)
    xy=h[:,:,:24,None]*cat([q,.5-q*q],2)
    g+=dot(cat([h,N(h*h),xy.flatten(2)],2).mT)/m
  g=N(g,(1,2))
  for _ in range(8): u,g=1.25*(u+g),3*g-dot(g.half())
  return N((u+g)[:,::2,1::2].flatten(1).half())

B=768
k=t.zeros(len(z),n,dtype=t.half)
d2=z.new_zeros(len(z),dtype=fp)

def tiles():
  for i,row in enumerate(k.split(B)): yield i*B,row,row.cuda().float()

def add(h,sign=1):
  for i,row,v in tiles():
    row.copy_(t.addmm(v,h[i:i+B],h[:n].T,out_dtype=fp,alpha=sign).half())

def sweep(i,band):
  t.cuda.empty_cache()
  v=band.cuda().float()
  L=D.cholesky(v[i:i+v.size(1)])
  v.diagonal(-i).sub_(1)
  D.solve_triangular(L,v.T,upper=False,out=v.T)
  del L
  v=v.half()
  add(v,-1)
  band.diagonal(-i).sub_(2)

def vote(v): return 2.2*N(((N(v)-2/n**.5).relu()**2@(Y+.05))**.5)

def color(z):
  return (z,3*z-2*z.mean(1,True),.45*(z+.6).log(),z-F.avg_pool2d(z,3,1,1))[c]

h=z.new_empty(len(z),36992)
for c in range(4):
  p=eye(color(z[:n][:512]),64).flatten(0,1).float()
  d,v=D.eigh(-p.T@p)
  A=(v/(1e-6-d-.04*d.mean())**.5)[:,:224].half()
  L=None
  for b,row in zip(z.split(128),h.split(128)):
    b=color(b)
    v=sum(look(v,a) for v in (b,b.flip(3)) for a in (0,-.25,.25))
    if L is None: L,H=v[:n].var(0,False).argsort().chunk(2)
    row[:]=v[:,L]+v[:,H.flip(0)]
  h-=h[:n].mean(0)
  d2+=h.norm(dim=1,dtype=fp)**2
  add(h)
del row,v,h,z
d=d2.sqrt().clamp_min(.02)
for p,r in (2,.12),(9,1536):
  a=[]
  for i,row,v in tiles():
    if p==2: v.div_(d[i:i+B,None]).div_(d[:n])
    v.add_(1).pow_(p).sub_(1).diagonal(i).add_(r)
    row.copy_((v/(2**p-1+r)).half())
    v.diagonal(i).zero_()
    if p==2: a.append(vote(v))
  del v
  for i in range(0,n,12544): sweep(i,k[:,i:i+12544])
  if p>2: break
  k.diagonal().zero_()
  h=cat([N(v@Y)+vote(v) for i,row,v in tiles()])-cat(a)
  k.zero_()
  add(N(h-h[:n].mean(0)).half())
s=k[n:end].cuda().float()@Y
print(f'{(s.argmax(1)==test).float().mean():.2%}')
