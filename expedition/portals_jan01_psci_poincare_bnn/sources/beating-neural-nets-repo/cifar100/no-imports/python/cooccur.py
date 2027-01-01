I=int.from_bytes
C=int.bit_count
M=I((bytes(16)+b'\xff'*16)*32)
T=bytes((1<<((v+16)//32))-1 for v in range(256))
H=bytes(2**C(v)-1 for v in range(256))
f=open('m','rb').read
B=I(b''.join(bytes([64,c])for c in f(100)[::-1]))
def y(v):return int(bin(v)[2:],16)
def read(n,k=-1):return list(zip(*[iter(f(k))]*n))
D=read(4,I(f(1))*4)
W=[(a,b,u,v,y(y(I(w))))for a,b,u,v,*w in read(17)]
Q=open('query.x','rb')
O=open('pred','wb')
while p:=Q.read(3072):
 x=I(b''.join(r+r[::-1]for i in range(3040,-1,-32)if(r:=p[i:i+32])).translate(T))
 L=[]
 def z(i):return x>>8*i&M
 for i in (136,904,514,526,390,650,520,522):
  L.extend((0,M//17,M,z(i),z(i+2048),z(i+4096),z(i+2048)))
  L.extend(z(i+1918+j%5+j//5*64)for j in range(25))
 def c(t):return I(t.to_bytes(1024).translate(H))
 P=[[(M,M,0,0)]]
 for a,b,d,e in D:
  m,n=L[a]^L[b],L[d]^L[e]
  g=c(m&~n)
  h=c(n&~m)
  P.append([(i^j,i,C(i)-C(j),C(i^j))for i,j in ((g,h),(g,0),(h,0),(c(m^n),c(M^m^n)))])
 s=B
 for a,b,u,v,w in W:
  m,g,i,j=P[a][u//64]
  n,h,k,l=P[b][v//64]
  r=C(m&n)
  t=(32*(r-2*C(m&n&(g^h)))//(64+r)-32*i*k//(j*l+262144))//(1+(b>0))
  s+=max(-12,min(12,4*(t+32-u%64)//(v%64)))*w
 O.write(bytes([max(range(100),key=lambda k:s>>16*k&65535)]))

