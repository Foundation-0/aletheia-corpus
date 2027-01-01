import sys,torch as t,torchvision as tv
F=t.nn.functional
P=t.matrix_power

def N(x,d=-1): return F.normalize(x,2,d,.02)
def G(x,n=None): return t.bmm(x,x[:,:n].mT,out_dtype=t.float)
def win(x,k,s=2): return x.unfold(1,k,s).unfold(2,k,s).flatten(-2)

data=[tv.datasets.CIFAR100(sys.argv[1],i,download=i) for i in (1,0)]
x,y,z,test=(t.as_tensor(v).cuda() for d in data for v in (d.data,d.targets))
n=len(y)
Y=F.one_hot(y,100)-.01
z=t.cat([x,z]).movedim(3,1).half()/255-.5

def grid(s,a=0):
  v=t.linspace(-1,1,s,device=y.device)
  return t.view_as_real(1j**a*(v+1j*v[:,None])).half()

q=grid(6).view(-1,2).float()
f=(5j*(q@q[:18].T)-1.5*(q*q).sum(1,True)).exp().view(t.float)
f=N(f-f.mean(0),0).half()

def eye(b,s):
  g=grid(s,.1*(s%10-5)).expand(len(b),s,s,2)
  p=win(F.grid_sample(b,g,'bicubic','reflection',False).movedim(1,3),6)
  d=(p@f).view(t.chalf).abs().amax(-2)
  h=win(t.cat([p.mean(-1)/4,d],3),3).mean(-1)
  return win(h,4,1).flatten(1,2).flatten(2)

def look(b):
  g=0
  for s in 43,46,48,64,106,123:
    h=N(t.cat([eye(b,s),eye(b.flip(3),s)],1)@A)
    m=(s-18)//4
    q=grid(m).view(-1,1,2).repeat(2,1,1)
    xy=h[:,:,:24,None]*t.cat([q,.5-q*q],2)
    g+=G(t.cat([h,N(h*h),xy.flatten(2)],2).mT)/m**.5
  g=N(g,(1,2))-P(g[0],0)
  u=P(g.half(),64)
  return N((1.5*g-u-.5*P(u,32))[:,::2,1::2].flatten(1).half())

def vote(u): return N(((N(u)-2/n**.5).relu_()**2@(Y+.05)).sqrt_())

h=[]
for x in 3*z-2*z.mean(1,True),(z+.6).log(),z-F.avg_pool2d(z,3,1,1):
  d,v=t.linalg.eigh(-G(eye(x[:n][:512],64).mT).sum(0))
  A=(v/(1e-6-d-.04*d.mean()).sqrt())[:,:208].half()
  h.append(t.cat([look(b) for b in x.split(192)]))

h=t.cat(h,1)
for p,r in (2,.12),(9,1536):
  h=N(h.sub_(h[:n].mean(0))).half()
  h=(1+G(h[None],n)[0])**p-1
  h.diagonal().add_(r)
  u=P(h[:n].T,-1)
  if p>2: break
  u=t.cat([-u,h[n:]@u]).fill_diagonal_(0)
  h=N(u@Y)+2.2*(vote(u)-vote(h.fill_diagonal_(0)))
s=h[n:]@(u@Y)
print(f'{(s.argmax(1)==test).sum()/len(test):.2%}')
