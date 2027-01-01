I=int.from_bytes(open('m','rb').read())
Q=open('query.x','rb')
O=open('pred','wb')
while p:=Q.read(3072):
 p+=bytes(448)
 def d(i,j):return sum(abs(a-b)for a,b in zip(p[i:i+448],p[j:]))
 H=[]
 w=I
 while w:
  a,b,c=[w>>k&4095 for k in (100,112,124)]
  v=64*(d(a,b)-d(c,b))//(d(a,c)+500)+64-(w>>136&127)
  H.append((max(-12,min(12,4*v//(w>>143&63))),w))
  w>>=149
 O.write(bytes([max(range(100),key=lambda c:sum(v for v,w in H if w>>c&1))]))
