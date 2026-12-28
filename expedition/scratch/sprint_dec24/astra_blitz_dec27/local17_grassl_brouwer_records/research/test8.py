import sys
orig=[int(x,16) for x in open("sources/a56.10.8.2849H").read().split()[1:]]
xlist=[x for x in orig if all(((x>>i)&127).bit_count()==1 for i in range(0,56,7))]
assert len(xlist)==2401
def perm(x):return sum(((x>>i)&1)<<(i%8*7+i//8) for i in range(56))|((x>>56)<<56)
for z in open(sys.argv[1]):
 x=int(z,16); e=x>>56;x&=(1<<56)-1
 for h in range(56):
  xlist.append(perm(x|(e<<56)))
  x=(x//2)|((x&1)<<55)
  r=int(sys.argv[2])
  if r:e=((e*2)&((1<<r)-1))|(e>>(r-1))
print("$BASE=16")
for x in xlist:print("%x"%x)
