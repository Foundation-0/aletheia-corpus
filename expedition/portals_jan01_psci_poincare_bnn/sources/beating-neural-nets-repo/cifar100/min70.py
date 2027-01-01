import sys,torch as t,torchvision as tv
F=t.nn.functional
N=F.normalize

data=[tv.datasets.CIFAR100(sys.argv[1],i,download=i) for i in (1,0)]
x,y,z,test=(t.tensor(v).cuda() for d in data for v in (d.data,d.targets))
n=len(y)
x=t.cat([x,z]).movedim(3,1)/255-.5
m=x.mean(1,True)
Y=F.one_hot(y,100)-.01

def see(v):
  p=v[:n,:,14:18,14:18]
  w=p.flatten(1).pinverse(.014).T.view_as(p)[:4096]
  def scan(a): return F.max_pool2d(N(F.conv2d(a,w)),18,5,8).flatten(1)
  h=t.cat([scan(a)+scan(a.flip(3)) for a in v.split(96)])
  h=N(h-h[:n].mean(0))
  k=(1+h@h[:n].T)**2
  k.diagonal().add_(.05)
  w=N(t.linalg.solve(k[:n],k[n:],left=False))
  return (N(w*(.024+abs(w)-.5*w)@Y)*127).round()

s=sum(map(see,[x,x,m+.5,x*x]))
print(f'{(s.argmax(1)==test).sum()/len(test):.2%}')
