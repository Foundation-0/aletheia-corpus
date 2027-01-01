I=int.from_bytes
C=int.bit_count
M=I((bytes(16)+b'\xff'*16)*32)
T=bytes((1<<((v+16)//32))-1 for v in range(256))
F=open('m','rb')
B=I(b''.join(bytes([64,c])for c in F.read(100)[::-1]))
def y(v):return int(bin(v)[2:],16)
W=[(*s[:6],y(y(I(s[6:]))))for s in zip(*[iter(F.read())]*19)]
Q=open('query.x','rb')
O=open('pred','wb')
while p:=Q.read(3072):
 x=I(b''.join(r+r[::-1]for i in range(3040,-1,-32)if(r:=p[i:i+32])).translate(T))
 L=[]
 def z(i):return x>>8*i&M
 for i in (136,904,514,526,390,650,520,522):
  L.extend((0,M//17,M,z(i),z(i+2048),z(i+4096),z(i+2048)))
  L.extend(z(i+1918+j%5+j//5*64)for j in range(25))
 s=B
 for a,b,c,d,u,v,w in W:
  m,n=L[a]^L[b],L[c]^L[d]
  t=32*(C(m)-C(n))//(64+C(m^n))
  s+=max(-12,min(12,4*(t+32-u)//v))*w
 O.write(bytes([max(range(100),key=lambda k:s>>16*k&65535)]))
